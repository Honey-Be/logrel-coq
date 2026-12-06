(** * Stage J8: η-long normal forms of J

    Every well-typed term of J has an η-long normal form, computed by a type-directed
    relation that follows the typed algorithmic conversion of the fork: at a Π type a term is
    normalised by η-expansion, at a Σ type through its projections, at [Prf P] every proof has
    the same normal form [nProof] (definitional proof irrelevance), and elsewhere the term is
    reduced to a weak-head normal form whose subterms are normalised.  Normal forms are
    written in an annotation-free syntax [nf]: like algorithmic conversion, they forget the
    type annotations of [λ], [refl], weak pairs, [nil], [cons], and the annotations of the
    eliminators of [Id] and [List] that the scrutinee's type fixes.

    Main results:
    - [nf_tm_total], [nf_ty_total]: every well-typed term (type) has a normal form;
    - [nf_tm_det], [nf_ty_det]: it is unique;
    - [nf_tm_conv_iff], [nf_ty_conv_iff]: two terms of the same type are convertible iff
      their normal forms are equal (and likewise for types);
    - [nf_fuel]: an executable normaliser, sound and complete for the relation. *)
From Stdlib Require Import Lia.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition
  SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationDefinition.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties.

Import DeclarativeTypingProperties AlgorithmicTypedConvData BundledTypingData.

(** ** Normal forms *)

Inductive nf : Set :=
  (** types and codes of types *)
  | nU | nNat | nEmpty | nProp
  | nProd (g : grade) (A B : nf) | nSig (g : grade) (A B : nf) | nSigW (g : grade) (A B : nf)
  | nId (A x y : nf) | nList (A : nf) | nPrf (P : nf) | nPall (A B : nf)
  (** introduction forms; [nLam] and [nPair] are the η-long forms at Π and Σ *)
  | nZero | nSucc (t : nf) | nLam (t : nf) | nPair (a b : nf) | nRefl | nPairW (a b : nf)
  | nNil | nCons (hd tl : nf)
  (** every proof *)
  | nProof
  (** neutrals *)
  | nRel (n : nat) | nApp (g : grade) (m t : nf)
  | nNatElim (gp gq : grade) (P hz hs m : nf) | nEmptyElim (P m : nf)
  | nFst (g : grade) (m : nf) | nSnd (g : grade) (m : nf)
  | nIdElim (P hr m : nf) | nProdRec (r g : grade) (C m u : nf)
  | nListElim (gp gq gr : grade) (P hn hc m : nf) | nPAbsurd (A : nf).

(** ** The normalisation relation *)

(** [NfTy Γ A v]: the type [A] has normal form [v]; [NfNe Γ T m v]: the neutral [m] has
    normal form [v] and inferred type [T]; [NfTm Γ A t v]: the term [t] at type [A] has
    normal form [v].  The [Red] variants take weak-head normal inputs. *)
Inductive NfTy : context -> term -> nf -> Type :=
  | nfTy {Γ A A' v} : [A ⤳* A'] -> NfTyRed Γ A' v -> NfTy Γ A v
with NfTyRed : context -> term -> nf -> Type :=
  | nfTyPi {Γ gr A B a b} : NfTy Γ A a -> NfTy (Γ,,A) B b -> NfTyRed Γ (tProd gr A B) (nProd gr a b)
  | nfTyU {Γ} : NfTyRed Γ U nU
  | nfTyNat {Γ} : NfTyRed Γ tNat nNat
  | nfTyEmpty {Γ} : NfTyRed Γ tEmpty nEmpty
  | nfTySig {Γ gr A B a b} : NfTy Γ A a -> NfTy (Γ,,A) B b -> NfTyRed Γ (tSig gr A B) (nSig gr a b)
  | nfTyId {Γ A x y a vx vy} : NfTy Γ A a -> NfTm Γ A x vx -> NfTm Γ A y vy ->
      NfTyRed Γ (tId A x y) (nId a vx vy)
  | nfTySigW {Γ gr A B a b} : NfTy Γ A a -> NfTy (Γ,,A) B b -> NfTyRed Γ (tSigW gr A B) (nSigW gr a b)
  | nfTyList {Γ A a} : NfTy Γ A a -> NfTyRed Γ (tList A) (nList a)
  | nfTyNeu {Γ M T v} : whne M -> NfNe Γ T M v -> NfTyRed Γ M v
  | nfTyProp {Γ} : NfTyRed Γ tProp nProp
  | nfTyPrf {Γ P v} : NfTm Γ tProp P v -> NfTyRed Γ (tPrf P) (nPrf v)
with NfNe : context -> term -> term -> nf -> Type :=
  | nfNeVar {Γ n decl} : in_ctx Γ n decl -> NfNe Γ decl (tRel n) (nRel n)
  | nfNeApp {Γ gr m t A B vm vt} : NfNeRed Γ (tProd gr A B) m vm -> NfTm Γ A t vt ->
      NfNe Γ B[t..] (tApp gr m t) (nApp gr vm vt)
  | nfNeNatElim {Γ gp gq n P hz hs vn vP vz vs} : NfNeRed Γ tNat n vn -> NfTy (Γ,,tNat) P vP ->
      NfTm Γ P[tZero..] hz vz -> NfTm Γ (elimSuccHypTy gp gq P) hs vs ->
      NfNe Γ P[n..] (tNatElim gp gq P hz hs n) (nNatElim gp gq vP vz vs vn)
  | nfNeEmptyElim {Γ P e vP ve} : NfNeRed Γ tEmpty e ve -> NfTy (Γ,,tEmpty) P vP ->
      NfNe Γ P[e..] (tEmptyElim P e) (nEmptyElim vP ve)
  | nfNeFst {Γ gr m A B vm} : NfNeRed Γ (tSig gr A B) m vm -> NfNe Γ A (tFst gr m) (nFst gr vm)
  | nfNeSnd {Γ gr m A B vm} : NfNeRed Γ (tSig gr A B) m vm ->
      NfNe Γ B[(tFst gr m)..] (tSnd gr m) (nSnd gr vm)
  | nfNeIdElim {Γ A A'' x x'' P hr y y'' e ve vP vr} : NfNeRed Γ (tId A'' x'' y'') e ve ->
      NfTy (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P vP -> NfTm Γ P[tRefl A x .: x..] hr vr ->
      NfNe Γ P[e .: y..] (tIdElim A x P hr y e) (nIdElim vP vr ve)
  | nfNeProdRec {Γ r gr A B C n u vn vC vu} : NfNeRed Γ (tSigW gr A B) n vn ->
      NfTy (Γ,, tSigW gr A B) C vC -> NfTm (Γ,, A,, B) (prodRecMotive gr A B C) u vu ->
      NfNe Γ C[n..] (tProdRec r gr C n u) (nProdRec r gr vC vn vu)
  | nfNeListElim {Γ gp gq gr A A'' P hn hc n vn vP vhn vhc} : NfNeRed Γ (tList A'') n vn ->
      NfTy (Γ,, tList A) P vP -> NfTm Γ P[(tNil A)..] hn vhn -> NfTm Γ (elimConsHypTy gp gq gr A P) hc vhc ->
      NfNe Γ P[n..] (tListElim gp gq gr A P hn hc n) (nListElim gp gq gr vP vhn vhc vn)
  | nfNePAbsurd {Γ A e vA} : NfTy Γ A vA -> NfNe Γ A (tPAbsurd A e) (nPAbsurd vA)
with NfNeRed : context -> term -> term -> nf -> Type :=
  | nfNeRed {Γ m A A' v} : NfNe Γ A m v -> [A ⤳* A'] -> whnf A' -> NfNeRed Γ A' m v
with NfTm : context -> term -> term -> nf -> Type :=
  | nfTm {Γ t t' A A' v} : [A ⤳* A'] -> [t ⤳* t'] -> NfTmRed Γ A' t' v -> NfTm Γ A t v
with NfTmRed : context -> term -> term -> nf -> Type :=
  | nfTmPi {Γ gr A B a b} : NfTm Γ U A a -> NfTm (Γ,,A) U B b ->
      NfTmRed Γ U (tProd gr A B) (nProd gr a b)
  | nfTmNat {Γ} : NfTmRed Γ U tNat nNat
  | nfTmZero {Γ} : NfTmRed Γ tNat tZero nZero
  | nfTmSucc {Γ t v} : NfTm Γ tNat t v -> NfTmRed Γ tNat (tSucc t) (nSucc v)
  | nfTmEmpty {Γ} : NfTmRed Γ U tEmpty nEmpty
  | nfTmFun {Γ gr f A B v} : whnf f -> NfTm (Γ,,A) B (eta_expand gr f) v ->
      NfTmRed Γ (tProd gr A B) f (nLam v)
  | nfTmSig {Γ gr A B a b} : NfTm Γ U A a -> NfTm (Γ,,A) U B b ->
      NfTmRed Γ U (tSig gr A B) (nSig gr a b)
  | nfTmPair {Γ gr p A B va vb} : whnf p -> NfTm Γ A (tFst gr p) va ->
      NfTm Γ B[(tFst gr p)..] (tSnd gr p) vb -> NfTmRed Γ (tSig gr A B) p (nPair va vb)
  | nfTmId {Γ A x y a vx vy} : NfTm Γ U A a -> NfTm Γ A x vx -> NfTm Γ A y vy ->
      NfTmRed Γ U (tId A x y) (nId a vx vy)
  | nfTmRefl {Γ A A' x x' y} : NfTmRed Γ (tId A' x' y) (tRefl A x) nRefl
  | nfTmSigW {Γ gr A B a b} : NfTm Γ U A a -> NfTm (Γ,,A) U B b ->
      NfTmRed Γ U (tSigW gr A B) (nSigW gr a b)
  | nfTmPairW {Γ gr A B A' B' a b va vb} : NfTm Γ A a va -> NfTm Γ B[a..] b vb ->
      NfTmRed Γ (tSigW gr A B) (tPairW gr A' B' a b) (nPairW va vb)
  | nfTmList {Γ A a} : NfTm Γ U A a -> NfTmRed Γ U (tList A) (nList a)
  | nfTmNil {Γ A A'} : NfTmRed Γ (tList A) (tNil A') nNil
  | nfTmCons {Γ A A' hd tl vh vt} : NfTm Γ A hd vh -> NfTm Γ (tList A) tl vt ->
      NfTmRed Γ (tList A) (tCons A' hd tl) (nCons vh vt)
  | nfTmNeu {Γ m T P v} : NfNe Γ T m v -> isPosType P -> NfTmRed Γ P m v
  | nfTmPrfTy {Γ P v} : NfTm Γ tProp P v -> NfTmRed Γ U (tPrf P) (nPrf v)
  | nfTmPall {Γ A B a b} : NfTy Γ A a -> NfTm (Γ,,A) tProp B b -> NfTmRed Γ tProp (tPall A B) (nPall a b)
  | nfTmPrf {Γ P t T v} : whnf t -> (whne t -> NfNe Γ T t v) -> NfTmRed Γ (tPrf P) t nProof.

Scheme
  Minimality for NfTy Sort Type with
  Minimality for NfTyRed Sort Type with
  Minimality for NfNe Sort Type with
  Minimality for NfNeRed Sort Type with
  Minimality for NfTm Sort Type with
  Minimality for NfTmRed Sort Type.

Combined Scheme NfInd from NfTy_rect_nodep, NfTyRed_rect_nodep, NfNe_rect_nodep,
  NfNeRed_rect_nodep, NfTm_rect_nodep, NfTmRed_rect_nodep.


Definition NfIndConcl (PTy PTyRed : context -> term -> nf -> Type)
  (PNe PNeRed PTm PTmRed : context -> term -> term -> nf -> Type) : Type :=
  Datatypes.prod (forall Γ A v, NfTy Γ A v -> PTy Γ A v) (Datatypes.prod (forall Γ A v, NfTyRed Γ A v -> PTyRed Γ A v)
  (Datatypes.prod (forall Γ T m v, NfNe Γ T m v -> PNe Γ T m v) (Datatypes.prod (forall Γ T m v, NfNeRed Γ T m v -> PNeRed Γ T m v)
  (Datatypes.prod (forall Γ A t v, NfTm Γ A t v -> PTm Γ A t v) (forall Γ A t v, NfTmRed Γ A t v -> PTmRed Γ A t v))))).

(** ** Weak-head shape *)

Lemma nf_wh : NfIndConcl (fun _ _ _ => unit) (fun _ A _ => isType A)
  (fun _ _ m _ => whne m) (fun _ T m _ => whne m × whnf T)
  (fun _ _ _ _ => unit) (fun _ A t _ => isType A × whnf t).
Proof.
  apply NfInd.
  all: intros; prod_splitter; prod_hyp_splitter.
  all: try solve [now constructor | eauto using isPosType_isType | econstructor; eauto].
Qed.

Lemma nf_ne_whne {Γ T m v} : NfNe Γ T m v -> whne m.
Proof. destruct nf_wh as (_&_&h&_); apply h. Qed.

Lemma nf_ner_wh {Γ T m v} : NfNeRed Γ T m v -> whne m × whnf T.
Proof. destruct nf_wh as (_&_&_&h&_); apply h. Qed.

Lemma nf_tyr_wh {Γ A v} : NfTyRed Γ A v -> isType A.
Proof. destruct nf_wh as (_&h&_); apply h. Qed.

Lemma nf_tmr_wh {Γ A t v} : NfTmRed Γ A t v -> isType A × whnf t.
Proof. destruct nf_wh as (_&_&_&_&_&h); apply h. Qed.

(** ** A normal form derivation is an algorithmic self-conversion *)

Lemma nf_self : NfIndConcl
  (fun Γ A _ => [Γ |-[al] A ≅ A]) (fun Γ A _ => [Γ |-[al] A ≅h A])
  (fun Γ T m _ => [Γ |-[al] m ~ m ▹ T]) (fun Γ T m _ => [Γ |-[al] m ~h m ▹ T])
  (fun Γ A t _ => [Γ |-[al] t ≅ t : A]) (fun Γ A t _ => [Γ |-[al] t ≅h t : A]).
Proof.
  apply NfInd.
  all: intros.
  all: solve [econstructor; eauto].
Qed.

(** ** The left side of an algorithmic conversion has a normal form *)

Lemma algo_nf_l : AlgoConvInductionConcl
  (fun Γ A _ => ∑ v, NfTy Γ A v) (fun Γ A _ => ∑ v, NfTyRed Γ A v)
  (fun Γ T m _ => ∑ v, NfNe Γ T m v) (fun Γ T m _ => ∑ v, NfNeRed Γ T m v)
  (fun Γ A t _ => ∑ v, NfTm Γ A t v) (fun Γ A t _ => ∑ v, NfTmRed Γ A t v).
Proof.
  apply AlgoConvInduction.
  all: intros; prod_hyp_splitter.
  all: try solve [eexists; econstructor; eauto].
  - intros. (* proof irrelevance *)
    match goal with h : whnf ?t, ih : whne ?t -> ∑ _, NfNe _ _ ?t _ |- ∑ _, NfTmRed _ (tPrf _) ?t _ =>
      eapply whnf_can_whne in h as hc; destruct hc as [hc|hn];
      [exists nProof; eapply (nfTmPrf (T := U) (v := nU)); tea; intros hn; exfalso; now eapply can_whne_exclusive
      |destruct (ih hn) as [v hv]; exists nProof; eapply (nfTmPrf (v := v)); tea; intros; exact hv] end.
Qed.

(** ** Determinism *)

Ltac nf_refute :=
  match goal with
  | h : NfNe _ _ ?t _ |- _ => let w := fresh "w" in pose proof (nf_ne_whne h) as w; solve [inversion w]
  | h : whne _ |- _ => solve [inversion h]
  | h : isPosType _ |- _ => solve [inversion h; subst; match goal with w : whne _ |- _ => inversion w end]
  end.

Ltac nf_red_det :=
  repeat match goal with
  | r1 : [?A ⤳* ?A1], r2 : [?A ⤳* ?A2], h1 : NfTyRed _ ?A1 _, h2 : NfTyRed _ ?A2 _ |- _ =>
      assert (A1 = A2) by (eapply whred_det; tea; eapply isType_whnf, nf_tyr_wh; eassumption);
      subst A2; clear r2
  | r1 : [?A ⤳* ?A1], r2 : [?A ⤳* ?A2], h1 : NfTmRed _ ?A1 _ _, h2 : NfTmRed _ ?A2 _ _ |- _ =>
      assert (A1 = A2) by (eapply whred_det; tea; eapply isType_whnf, (fun h => fst (nf_tmr_wh h)); eassumption);
      subst A2; clear r2
  | r1 : [?t ⤳* ?t1], r2 : [?t ⤳* ?t2], h1 : NfTmRed _ _ ?t1 _, h2 : NfTmRed _ _ ?t2 _ |- _ =>
      assert (t1 = t2) by (eapply whred_det; tea; eapply (fun h => snd (nf_tmr_wh h)); eassumption);
      subst t2; clear r2
  end.

Ltac nf_use_ih :=
  repeat match goal with
  | ih : forall w, NfTy ?Γ ?A w -> _ = w, h : NfTy ?Γ ?A _ |- _ => apply ih in h; subst
  | ih : forall w, NfTyRed ?Γ ?A w -> _ = w, h : NfTyRed ?Γ ?A _ |- _ => apply ih in h; subst
  | ih : forall w, NfTm ?Γ ?A ?t w -> _ = w, h : NfTm ?Γ ?A ?t _ |- _ => apply ih in h; subst
  | ih : forall w, NfTmRed ?Γ ?A ?t w -> _ = w, h : NfTmRed ?Γ ?A ?t _ |- _ => apply ih in h; subst
  | ih : forall T' w, NfNe ?Γ T' ?m w -> _, h : NfNe ?Γ _ ?m _ |- _ =>
      apply ih in h as [? ?]; subst
  | ih : forall T' w, NfNeRed ?Γ T' ?m w -> _, h : NfNeRed ?Γ _ ?m _ |- _ =>
      apply ih in h as [? ?]; subst
  | e : tProd _ _ _ = tProd _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tSig _ _ _ = tSig _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tSigW _ _ _ = tSigW _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tId _ _ _ = tId _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tList _ = tList _ |- _ => injection e; clear e; intros; subst
  end.

Lemma nf_det : NfIndConcl
  (fun Γ A v => forall w, NfTy Γ A w -> v = w)
  (fun Γ A v => forall w, NfTyRed Γ A w -> v = w)
  (fun Γ T m v => forall T' w, NfNe Γ T' m w -> T = T' × v = w)
  (fun Γ T m v => forall T' w, NfNeRed Γ T' m w -> T = T' × v = w)
  (fun Γ A t v => forall w, NfTm Γ A t w -> v = w)
  (fun Γ A t v => forall w, NfTmRed Γ A t w -> v = w).
Proof.
  apply NfInd.
  all: intros; match goal with h : _ |- _ => inversion h; subst end.
  all: try nf_refute.
  all: nf_red_det.
  all: nf_use_ih.
  all: try solve [easy | split; reflexivity | f_equal; eauto].
  all: split; [|reflexivity].
  - eapply in_ctx_inj; eassumption.
  - eapply whred_det; eassumption.
Qed.

Corollary nf_ty_det {Γ A v w} : NfTy Γ A v -> NfTy Γ A w -> v = w.
Proof. intros h1 h2; destruct nf_det as (H&_); exact (H _ _ _ h1 _ h2). Qed.

Corollary nf_tyr_det {Γ A v w} : NfTyRed Γ A v -> NfTyRed Γ A w -> v = w.
Proof. intros h1 h2; destruct nf_det as (_&H&_); exact (H _ _ _ h1 _ h2). Qed.

Corollary nf_ne_det {Γ T T' m v w} : NfNe Γ T m v -> NfNe Γ T' m w -> T = T' × v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&H&_); exact (H _ _ _ _ h1 _ _ h2). Qed.

Corollary nf_ner_det {Γ T T' m v w} : NfNeRed Γ T m v -> NfNeRed Γ T' m w -> T = T' × v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&_&H&_); exact (H _ _ _ _ h1 _ _ h2). Qed.

Corollary nf_tm_det {Γ A t v w} : NfTm Γ A t v -> NfTm Γ A t w -> v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&_&_&H&_); exact (H _ _ _ _ h1 _ h2). Qed.

Corollary nf_tmr_det {Γ A t v w} : NfTmRed Γ A t v -> NfTmRed Γ A t w -> v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&_&_&_&H); exact (H _ _ _ _ h1 _ h2). Qed.

Lemma nf_ne_self {Γ T m v} : NfNe Γ T m v -> [Γ |-[al] m ~ m ▹ T].
Proof. intros h; destruct nf_self as (_&_&H&_); exact (H _ _ _ _ h). Qed.

(** Normal forms of the left side of an algorithmic conversion, one judgment at a time. *)

Lemma algo_nf_ty {Γ A B} : [Γ |-[al] A ≅ B] -> ∑ v, NfTy Γ A v.
Proof. intros h; destruct algo_nf_l as (H&_); exact (H _ _ _ h). Qed.

Lemma algo_nf_tyr {Γ A B} : [Γ |-[al] A ≅h B] -> ∑ v, NfTyRed Γ A v.
Proof. intros h; destruct algo_nf_l as (_&H&_); exact (H _ _ _ h). Qed.

Lemma algo_nf_ne {Γ T m n} : [Γ |-[al] m ~ n ▹ T] -> ∑ v, NfNe Γ T m v.
Proof. intros h; destruct algo_nf_l as (_&_&H&_); exact (H _ _ _ _ h). Qed.

Lemma algo_nf_ner {Γ T m n} : [Γ |-[al] m ~h n ▹ T] -> ∑ v, NfNeRed Γ T m v.
Proof. intros h; destruct algo_nf_l as (_&_&_&H&_); exact (H _ _ _ _ h). Qed.

Lemma algo_nf_tm {Γ A t u} : [Γ |-[al] t ≅ u : A] -> ∑ v, NfTm Γ A t v.
Proof. intros h; destruct algo_nf_l as (_&_&_&_&H&_); exact (H _ _ _ _ h). Qed.

Lemma algo_nf_tmr {Γ A t u} : [Γ |-[al] t ≅h u : A] -> ∑ v, NfTmRed Γ A t v.
Proof. intros h; destruct algo_nf_l as (_&_&_&_&_&H); exact (H _ _ _ _ h). Qed.

(** The normal form of a neutral is a neutral normal form. *)

Definition ne_nf (v : nf) : Prop :=
  match v with
  | nRel _ | nApp _ _ _ | nNatElim _ _ _ _ _ _ | nEmptyElim _ _ | nFst _ _ | nSnd _ _
  | nIdElim _ _ _ | nProdRec _ _ _ _ _ | nListElim _ _ _ _ _ _ _ | nPAbsurd _ => True
  | _ => False
  end.

Lemma nf_ne_out {Γ T m v} : NfNe Γ T m v -> ne_nf v.
Proof. intros h; destruct h; exact I. Qed.

Ltac ne_out_refute :=
  match goal with
  | o : ne_nf _ |- _ => solve [cbn in o; destruct o]
  | h : NfNe _ _ _ _ |- _ => let o := fresh "o" in pose proof (nf_ne_out h) as o; solve [cbn in o; destruct o]
  end.

(** Inversions of the reduction steps. *)

Lemma nfTy_inv {Γ A v} : NfTy Γ A v -> ∑ A', [A ⤳* A'] × NfTyRed Γ A' v.
Proof. intros h; destruct h; eexists; split; eassumption. Qed.

Lemma nfNeRed_inv {Γ T m v} : NfNeRed Γ T m v -> ∑ T0, [× NfNe Γ T0 m v, [T0 ⤳* T] & whnf T].
Proof. intros h; destruct h; eexists; split; eassumption. Qed.

Lemma nfTm_inv {Γ A t v} : NfTm Γ A t v -> ∑ A' t', [× [A ⤳* A'], [t ⤳* t'] & NfTmRed Γ A' t' v].
Proof. intros h; destruct h; do 2 eexists; split; eassumption. Qed.

(** Inversions of normal form derivations with a given normal form. *)

Ltac nf_inv_tac :=
  let h := fresh "h" in
  intros h; inversion h; subst; try ne_out_refute; try nf_refute;
  repeat match goal with
  | |- sigT _ => eexists
  | |- prod _ _ => split
  | |- and3 _ _ _ => split
  | |- and4 _ _ _ _ => split
  | |- and5 _ _ _ _ _ => split
  | |- and6 _ _ _ _ _ _ => split
  end;
  first [reflexivity | eassumption].

Section NfInv.
  Context {Γ : context}.

  Lemma tyr_pi_inv {C g a b} : NfTyRed Γ C (nProd g a b) ->
    ∑ A2 B2, [× C = tProd g A2 B2, NfTy Γ A2 a & NfTy (Γ,, A2) B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tyr_sig_inv {C g a b} : NfTyRed Γ C (nSig g a b) ->
    ∑ A2 B2, [× C = tSig g A2 B2, NfTy Γ A2 a & NfTy (Γ,, A2) B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tyr_sigW_inv {C g a b} : NfTyRed Γ C (nSigW g a b) ->
    ∑ A2 B2, [× C = tSigW g A2 B2, NfTy Γ A2 a & NfTy (Γ,, A2) B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tyr_id_inv {C a vx vy} : NfTyRed Γ C (nId a vx vy) ->
    ∑ A2 x2 y2, [× C = tId A2 x2 y2, NfTy Γ A2 a, NfTm Γ A2 x2 vx & NfTm Γ A2 y2 vy].
  Proof. nf_inv_tac. Qed.
  Lemma tyr_list_inv {C a} : NfTyRed Γ C (nList a) -> ∑ A2, C = tList A2 × NfTy Γ A2 a.
  Proof. nf_inv_tac. Qed.
  Lemma tyr_prf_inv {C vp} : NfTyRed Γ C (nPrf vp) -> ∑ Q, C = tPrf Q × NfTm Γ tProp Q vp.
  Proof. nf_inv_tac. Qed.
  Lemma tyr_U_inv {C} : NfTyRed Γ C nU -> C = U.
  Proof. nf_inv_tac. Qed.
  Lemma tyr_nat_inv {C} : NfTyRed Γ C nNat -> C = tNat.
  Proof. nf_inv_tac. Qed.
  Lemma tyr_empty_inv {C} : NfTyRed Γ C nEmpty -> C = tEmpty.
  Proof. nf_inv_tac. Qed.
  Lemma tyr_prop_inv {C} : NfTyRed Γ C nProp -> C = tProp.
  Proof. nf_inv_tac. Qed.
  Lemma tyr_ne_inv {C v} : ne_nf v -> NfTyRed Γ C v -> whne C × ∑ T, NfNe Γ T C v.
  Proof. intros o; nf_inv_tac. Qed.

  Lemma ne_rel_inv {T u k} : NfNe Γ T u (nRel k) -> u = tRel k × in_ctx Γ k T.
  Proof. nf_inv_tac. Qed.
  Lemma ne_app_inv {T u g vm vt} : NfNe Γ T u (nApp g vm vt) ->
    ∑ n2 u2 A2 B2, [× u = tApp g n2 u2, T = B2[u2..], NfNeRed Γ (tProd g A2 B2) n2 vm & NfTm Γ A2 u2 vt].
  Proof. nf_inv_tac. Qed.
  Lemma ne_natElim_inv {T u gp gq vP vz vs vn} : NfNe Γ T u (nNatElim gp gq vP vz vs vn) ->
    ∑ P2 hz2 hs2 n2, [× u = tNatElim gp gq P2 hz2 hs2 n2, T = P2[n2..], NfNeRed Γ tNat n2 vn,
      NfTy (Γ,, tNat) P2 vP, NfTm Γ P2[tZero..] hz2 vz & NfTm Γ (elimSuccHypTy gp gq P2) hs2 vs].
  Proof. nf_inv_tac. Qed.
  Lemma ne_emptyElim_inv {T u vP ve} : NfNe Γ T u (nEmptyElim vP ve) ->
    ∑ P2 e2, [× u = tEmptyElim P2 e2, T = P2[e2..], NfNeRed Γ tEmpty e2 ve & NfTy (Γ,, tEmpty) P2 vP].
  Proof. nf_inv_tac. Qed.
  Lemma ne_fst_inv {T u g vm} : NfNe Γ T u (nFst g vm) ->
    ∑ n2 A2 B2, [× u = tFst g n2, T = A2 & NfNeRed Γ (tSig g A2 B2) n2 vm].
  Proof. nf_inv_tac. Qed.
  Lemma ne_snd_inv {T u g vm} : NfNe Γ T u (nSnd g vm) ->
    ∑ n2 A2 B2, [× u = tSnd g n2, T = B2[(tFst g n2)..] & NfNeRed Γ (tSig g A2 B2) n2 vm].
  Proof. nf_inv_tac. Qed.
  Lemma ne_idElim_inv {T u vP vr ve} : NfNe Γ T u (nIdElim vP vr ve) ->
    ∑ A2 x2 P2 hr2 y2 e2 A3 x3 y3, [× u = tIdElim A2 x2 P2 hr2 y2 e2, T = P2[e2 .: y2..],
      NfNeRed Γ (tId A3 x3 y3) e2 ve,
      NfTy (Γ,, A2,, tId A2⟨@wk1 Γ A2⟩ x2⟨@wk1 Γ A2⟩ (tRel 0)) P2 vP
      & NfTm Γ P2[tRefl A2 x2 .: x2..] hr2 vr].
  Proof. nf_inv_tac. Qed.
  Lemma ne_prodRec_inv {T u r g vC vn vu} : NfNe Γ T u (nProdRec r g vC vn vu) ->
    ∑ C2 n2 u2 A2 B2, [× u = tProdRec r g C2 n2 u2, T = C2[n2..], NfNeRed Γ (tSigW g A2 B2) n2 vn,
      NfTy (Γ,, tSigW g A2 B2) C2 vC & NfTm (Γ,, A2,, B2) (prodRecMotive g A2 B2 C2) u2 vu].
  Proof. nf_inv_tac. Qed.
  Lemma ne_listElim_inv {T u gp gq gr vP vhn vhc vn} : NfNe Γ T u (nListElim gp gq gr vP vhn vhc vn) ->
    ∑ A2 P2 hn2 hc2 n2 A3, [× u = tListElim gp gq gr A2 P2 hn2 hc2 n2, T = P2[n2..],
      NfNeRed Γ (tList A3) n2 vn, NfTy (Γ,, tList A2) P2 vP, NfTm Γ P2[(tNil A2)..] hn2 vhn
      & NfTm Γ (elimConsHypTy gp gq gr A2 P2) hc2 vhc].
  Proof. nf_inv_tac. Qed.
  Lemma ne_pAbsurd_inv {T u vA} : NfNe Γ T u (nPAbsurd vA) ->
    ∑ A2 e2, [× u = tPAbsurd A2 e2, T = A2 & NfTy Γ A2 vA].
  Proof. nf_inv_tac. Qed.

  Lemma tmr_pi_inv {u g a b} : NfTmRed Γ U u (nProd g a b) ->
    ∑ A2 B2, [× u = tProd g A2 B2, NfTm Γ U A2 a & NfTm (Γ,, A2) U B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_sig_inv {u g a b} : NfTmRed Γ U u (nSig g a b) ->
    ∑ A2 B2, [× u = tSig g A2 B2, NfTm Γ U A2 a & NfTm (Γ,, A2) U B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_sigW_inv {u g a b} : NfTmRed Γ U u (nSigW g a b) ->
    ∑ A2 B2, [× u = tSigW g A2 B2, NfTm Γ U A2 a & NfTm (Γ,, A2) U B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_nat_inv {u} : NfTmRed Γ U u nNat -> u = tNat.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_empty_inv {u} : NfTmRed Γ U u nEmpty -> u = tEmpty.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_zero_inv {u} : NfTmRed Γ tNat u nZero -> u = tZero.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_succ_inv {u w} : NfTmRed Γ tNat u (nSucc w) -> ∑ u1, u = tSucc u1 × NfTm Γ tNat u1 w.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_lam_inv {u g A B w} : NfTmRed Γ (tProd g A B) u (nLam w) ->
    whnf u × NfTm (Γ,, A) B (eta_expand g u) w.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_pair_inv {u g A B va vb} : NfTmRed Γ (tSig g A B) u (nPair va vb) ->
    [× whnf u, NfTm Γ A (tFst g u) va & NfTm Γ B[(tFst g u)..] (tSnd g u) vb].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_id_inv {u a vx vy} : NfTmRed Γ U u (nId a vx vy) ->
    ∑ A2 x2 y2, [× u = tId A2 x2 y2, NfTm Γ U A2 a, NfTm Γ A2 x2 vx & NfTm Γ A2 y2 vy].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_refl_inv {u A x y} : NfTmRed Γ (tId A x y) u nRefl -> ∑ A2 x2, u = tRefl A2 x2.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_pairW_inv {u g A B va vb} : NfTmRed Γ (tSigW g A B) u (nPairW va vb) ->
    ∑ A2 B2 a2 b2, [× u = tPairW g A2 B2 a2 b2, NfTm Γ A a2 va & NfTm Γ B[a2..] b2 vb].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_list_inv {u a} : NfTmRed Γ U u (nList a) -> ∑ A2, u = tList A2 × NfTm Γ U A2 a.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_nil_inv {u A} : NfTmRed Γ (tList A) u nNil -> ∑ A2, u = tNil A2.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_cons_inv {u A vh vt} : NfTmRed Γ (tList A) u (nCons vh vt) ->
    ∑ A2 h2 t2, [× u = tCons A2 h2 t2, NfTm Γ A h2 vh & NfTm Γ (tList A) t2 vt].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_prfTy_inv {u vp} : NfTmRed Γ U u (nPrf vp) -> ∑ Q, u = tPrf Q × NfTm Γ tProp Q vp.
  Proof. nf_inv_tac. Qed.
  Lemma tmr_pall_inv {u a b} : NfTmRed Γ tProp u (nPall a b) ->
    ∑ A2 B2, [× u = tPall A2 B2, NfTy Γ A2 a & NfTm (Γ,, A2) tProp B2 b].
  Proof. nf_inv_tac. Qed.
  Lemma tmr_ne_inv {P u v} : ne_nf v -> NfTmRed Γ P u v -> ∑ T, NfNe Γ T u v.
  Proof. intros o; nf_inv_tac. Qed.
  Lemma tmr_prf_inv {P u v} : NfTmRed Γ (tPrf P) u v ->
    whnf u × ∑ T w, (whne u -> NfNe Γ T u w).
  Proof. nf_inv_tac. Qed.
End NfInv.

(** ** Convertible terms have the same normal form *)

(** By induction on a bundled algorithmic conversion of [t] and [u]: [t] in [Γ] at [A] and
    [u] in any convertible context [Γ'] at any convertible type [A'] get the same normal form.
    This follows the proof of [bundled_conv_conv] (stability of algorithmic conversion). *)
Section NfConv.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := forall Γ', [|-[de] Γ' ≅ Γ] ->
    ∑ v, NfTy Γ A v × NfTy Γ' B v.
  Let PTyRedEq (Γ : context) (A B : term) := forall Γ', [|-[de] Γ' ≅ Γ] ->
    ∑ v, NfTyRed Γ A v × NfTyRed Γ' B v.
  Let PNeEq (Γ : context) (A t u : term) := forall Γ', [|-[de] Γ' ≅ Γ] ->
    ∑ v A', [× NfNe Γ A t v, NfNe Γ' A' u v & [Γ' |-[de] A' ≅ A]].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Γ', [|-[de] Γ' ≅ Γ] ->
    ∑ v A', [× NfNeRed Γ A t v, NfNeRed Γ' A' u v, isType A' & [Γ' |-[de] A' ≅ A]].
  Let PTmEq (Γ : context) (A t u : term) := forall Γ' A', [|-[de] Γ' ≅ Γ] -> [Γ' |-[de] A ≅ A'] ->
    ∑ v, NfTm Γ A t v × NfTm Γ' A' u v.
  Let PTmRedEq (Γ : context) (A t u : term) := forall Γ' A', [|-[de] Γ' ≅ Γ] -> isType A' ->
    [Γ' |-[de] A ≅ A'] -> ∑ v, NfTmRed Γ A t v × NfTmRed Γ' A' u v.

  Theorem bundled_conv_nf :
    BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction ; cbn in *.
    (* types *)
    - intros * ?? _ [IH _] _ Γ' HΓ.
      destruct (IH Γ' HΓ) as [v [h1 h2]].
      exists v; split; econstructor; eassumption.
    - intros * _ [IHA hA] _ [IHB _] _ Γ' HΓ.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. symmetry; now eapply stability. }
      destruct (IHB _ HΓ') as [b [hb hb']].
      exists (nProd gr a b); split; now econstructor.
    - intros; exists nU; split; constructor.
    - intros; exists nNat; split; constructor.
    - intros; exists nEmpty; split; constructor.
    - intros * _ [IHA hA] _ [IHB _] _ Γ' HΓ.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. symmetry; now eapply stability. }
      destruct (IHB _ HΓ') as [b [hb hb']].
      exists (nSig gr a b); split; now econstructor.
    - intros * _ [IHA hA] _ [IHx _] _ [IHy _] _ Γ' HΓ.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      assert [Γ' |-[de] A ≅ A'] by now eapply stability.
      destruct (IHx Γ' A' HΓ) as [vx [hx hx']]; tea.
      destruct (IHy Γ' A' HΓ) as [vy [hy hy']]; tea.
      exists (nId a vx vy); split; now econstructor.
    - intros * _ [IHA hA] _ [IHB _] _ Γ' HΓ.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. symmetry; now eapply stability. }
      destruct (IHB _ HΓ') as [b [hb hb']].
      exists (nSigW gr a b); split; now econstructor.
    - intros * _ [IHA _] _ Γ' HΓ.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      exists (nList a); split; now econstructor.
    - intros * wM wN _ [IH _] _ Γ' HΓ.
      destruct (IH Γ' HΓ) as [v [T' [h1 h2 _]]].
      exists v; split; econstructor; eassumption.
    - intros; exists nProp; split; constructor.
    - intros * _ [IHP _] _ Γ' HΓ.
      destruct (IHP Γ' tProp HΓ) as [v [h1 h2]].
      1: eapply TypeRefl, wfTypeProp; now eapply boundary_ctx_conv_l.
      exists (nPrf v); split; now econstructor.
    (* neutrals *)
    - intros * hin _ Γ' HΓ.
      eapply in_ctx_conv_r in hin as hin'; [|exact HΓ].
      destruct hin' as [decl' [hin' hd]].
      exists (nRel n), decl'; split; now econstructor.
    - intros * _ [IHm hmn] _ [IHt htu] _ Γ' HΓ.
      destruct (IHm Γ' HΓ) as [vm [T' [hm hm' isT eT]]].
      eapply conv_prod_r in eT as (A0 & B0 & [-> eA eB]); tea.
      destruct (IHt Γ' A0 HΓ eA) as [vt [ht ht']].
      exists (nApp gr vm vt), B0[u..]; split.
      1-2: now econstructor.
      eapply typing_subst1; tea.
      symmetry; now eapply stability.
    - intros * _ [IHn hn] _ [IHP hP] _ [IHz _] _ [IHs _] _ Γ' HΓ.
      destruct (IHn Γ' HΓ) as [vn [T' [h1 h1' isT eT]]].
      eapply conv_nat_r in eT as ->; tea.
      assert [|-[de] Γ',, tNat ≅ Γ,, tNat] as HΓN.
      { eapply conv_ccons; tea. eapply TypeRefl; econstructor. now eapply boundary_ctx_conv_l. }
      destruct (IHP _ HΓN) as [vP [h2 h2']].
      assert [|-[de] Γ] by boundary.
      assert [Γ |-[de] P[tZero..] ≅ P'[tZero..]].
      { eapply typing_subst1; tea. eapply TermRefl; now econstructor. }
      destruct (IHz Γ' P'[tZero..] HΓ) as [vz [h3 h3']]; [now eapply stability|].
      assert [Γ |-[de] elimSuccHypTy gp gq P ≅ elimSuccHypTy gp gq P'].
      { eapply elimSuccHypTy_conv; tea. boundary. }
      destruct (IHs Γ' (elimSuccHypTy gp gq P') HΓ) as [vs [h4 h4']]; [now eapply stability|].
      exists (nNatElim gp gq vP vz vs vn), P'[n'..]; split.
      1-2: now econstructor.
      symmetry; eapply stability; [|exact HΓ].
      eapply typing_subst1; tea.
      now eapply conv_neu_sound.
    - intros * _ [IHe he] _ [IHP hP] _ Γ' HΓ.
      destruct (IHe Γ' HΓ) as [ve [T' [h1 h1' isT eT]]].
      eapply conv_empty_r in eT as ->; tea.
      assert [|-[de] Γ',, tEmpty ≅ Γ,, tEmpty] as HΓN.
      { eapply conv_ccons; tea. eapply TypeRefl; econstructor. now eapply boundary_ctx_conv_l. }
      destruct (IHP _ HΓN) as [vP [h2 h2']].
      exists (nEmptyElim vP ve), P'[e'..]; split.
      1-2: now econstructor.
      symmetry; eapply stability; [|exact HΓ].
      eapply typing_subst1; tea.
      now eapply conv_neu_sound.
    - intros * _ [IHm hmn] _ Γ' HΓ.
      destruct (IHm Γ' HΓ) as [vm [T' [h1 h1' isT eT]]].
      eapply conv_sig_r in eT as (A0 & B0 & [-> eA eB]); tea.
      exists (nFst gr vm), A0; split; [now econstructor|now econstructor|tea].
    - intros * _ [IHm hmn] _ Γ' HΓ.
      destruct (IHm Γ' HΓ) as [vm [T' [h1 h1' isT eT]]].
      eapply conv_sig_r in eT as (A0 & B0 & [-> eA eB]); tea.
      exists (nSnd gr vm), B0[(tFst gr n)..]; split; [now econstructor|now econstructor|].
      eapply typing_subst1; tea.
      eapply (TermConv (A := A)); [|now eapply TypeSym].
      eapply TermSym; eapply stability; [|exact HΓ].
      eapply TermFstCong. now eapply conv_neu_sound.
    - intros * _ [IHe he] _ [IHP hP] _ [IHr _] [hm hn] Γ' HΓ.
      pose proof (conv_neu_typing_unique _ _ _ _ he) as [hee hte hte'].
      assert [Γ |-[de] tId A'' x'' y''] as hT by boundary.
      destruct (idElimConv (T := tId A'' x'' y'') (A'' := A'') (x'' := x'') (y'' := y'') hm hn hte hte') as
        (AT&xT&yT&[eqT eA eAT eA'' ex exT ex'' ey eyT ey'']).
      1: now eapply TypeRefl.
      1: constructor.
      destruct (IHe Γ' HΓ) as [ve [T' [h1 h1' isT eT]]].
      eapply conv_id_r in eT as [? [? [? [-> ]]]]; tea.
      assert [|-[de] Γ ≅ Γ'] as HΓs by now symmetry.
      assert [|-[de] Γ',, A',, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) ≅
        Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)] as HΓP.
      { eapply idElimMotiveCtxConv; tea. }
      destruct (IHP _ HΓP) as [vP [h2 h2']].
      assert [|-[de] Γ] by boundary.
      assert [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]] as hPr.
      { eapply typing_subst2; tea.
        match goal with |- [_ |-[de] _ ≅ _ : ?T] => replace T with (tId A x x) by (now bsimpl) end.
        now eapply TermReflCong. }
      destruct (IHr Γ' P'[tRefl A' x' .: x'..] HΓ) as [vr [h3 h3']]; [now eapply stability|].
      exists (nIdElim vP vr ve), P'[e' .: y'..]; split.
      1-2: now econstructor.
      eapply TypeSym; eapply stability; [|exact HΓ].
      eapply typing_subst2; tea.
      match goal with |- [_ |-[de] _ ≅ _ : ?T] => replace T with (tId A x y) by (now bsimpl) end.
      eapply TermConv; [exact hee|].
      eapply TypeSym, TypeIdCong; [exact eA''| exact ex''| exact ey''].
    - intros * _ [IHn hnn] _ [IHC hC] _ [IHu hu] [hm hn] Γ' HΓ.
      assert [Γ,, tSigW gr A B |-[de] C] by boundary.
      assert [Γ |-[de] tSigW gr A B] as [HA HB]%sigW_ty_inv by boundary.
      destruct (IHn Γ' HΓ) as [vn [T' [h1 h1' isT eT]]].
      pose proof eT as (A0 & B0 & [-> eA eB])%conv_sigW_r; tea.
      assert [|-[de] Γ',, tSigW gr A0 B0 ≅ Γ,, tSigW gr A B] as HΓC by (eapply conv_ccons; tea).
      destruct (IHC _ HΓC) as [vC [h2 h2']].
      assert [|-[de] Γ',, A0,, B0 ≅ Γ,, A,, B] as HΓu by (eapply conv_ccons; [eapply conv_ccons|]; tea).
      assert [Γ' |-[de] A] by (eapply stability; tea).
      assert [|-[de] Γ',, A ≅ Γ,, A] by (eapply conv_ccons; tea; now eapply TypeRefl).
      assert [Γ',, A |-[de] B] by (eapply stability; tea).
      assert [Γ',, A0,, B0 |-[de] prodRecMotive gr A B C ≅ prodRecMotive gr A0 B0 C'] as hmot.
      { eapply TypeSym, (prodRecMotive_conv_annot (A := A0) (B := B0) (A' := A) (B' := B) (C := C') (C' := C)); tea.
        1-2: boundary.
        eapply TypeSym; eapply stability; tea. }
      destruct (IHu _ _ HΓu hmot) as [vu [h3 h3']].
      exists (nProdRec r gr vC vn vu), C'[n'..]; split.
      1-2: now econstructor.
      eapply TypeSym; eapply stability; [|exact HΓ].
      eapply typing_subst1; tea.
      now eapply conv_neu_sound.
    - intros * _ [IHn hnn] _ [IHP hP] _ [IHhn _] _ [IHhc _] [hm hm'] Γ' HΓ.
      destruct (listElim_neu_annot (gp := gp) (gq := gq) (gr := gr) Γ A A' A'' P P' hn hn' hc hc' n n' hnn
        ltac:(split; eassumption)) as [eA'' eAA' hA hPw hP'w hhn hhn' hhc hhc'].
      destruct (IHn Γ' HΓ) as [vn [T' [h1 h1' isT eT]]].
      eapply conv_list_r in eT as [A0 [-> eA0]]; tea.
      assert [Γ' |-[de] tList A' ≅ tList A].
      { eapply stability; [|exact HΓ]. eapply TypeListCong. now eapply TypeSym. }
      assert [|-[de] Γ',, tList A' ≅ Γ,, tList A] as HΓP by (eapply conv_ccons; tea).
      destruct (IHP _ HΓP) as [vP [h2 h2']].
      assert [|-[de] Γ] by boundary.
      assert [Γ |-[de] P[(tNil A)..] ≅ P'[(tNil A')..]].
      { eapply typing_subst1; tea. eapply TermNilCong; tea. now eapply TypeRefl. }
      destruct (IHhn Γ' P'[(tNil A')..] HΓ) as [vhn [h3 h3']]; [now eapply stability|].
      assert [Γ |-[de] elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' P'] by (eapply elimConsHypTy_conv; tea).
      destruct (IHhc Γ' (elimConsHypTy gp gq gr A' P') HΓ) as [vhc [h4 h4']]; [now eapply stability|].
      exists (nListElim gp gq gr vP vhn vhc vn), P'[n'..]; split.
      1-2: now econstructor.
      eapply TypeSym; eapply stability; [|exact HΓ].
      eapply typing_subst1; tea.
      eapply TermConv; [now eapply conv_neu_sound|now eapply TypeListCong].
    - intros * _ [IHA hA] _ Γ' HΓ.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      exists (nPAbsurd a), A'; split; [now econstructor|now econstructor|].
      eapply TypeSym; now eapply stability.
    - intros * _ [IHm _] rA wA [hm hn] Γ' HΓ.
      destruct (IHm Γ' HΓ) as [v [A'' [h1 h2 eA]]].
      assert [Γ' |-[de] A' ≅ A''] as HconvA'.
      { eapply conv_red_l; [|exact rA]. now eapply TypeSym. }
      assert (isType A') as iA'.
      { eapply type_isType; tea. now boundary. }
      destruct (red_ty_complete_l _ _ _ iA' HconvA') as [T'' [rT isT]].
      exists v, T''; split.
      + econstructor; tea.
      + econstructor; tea; [now eapply redty_red|now eapply isType_whnf].
      + exact isT.
      + eapply TypeSym, TypeTrans; [exact HconvA'|now eapply RedConvTyC].
    - intros * rA rt ru hal [IH _] _ Γ' A'' HΓ hA.
      pose proof hal as [_ _ iA']%algo_conv_wh.
      assert [Γ' |-[de] A' ≅ A''] as HconvA' by now eapply conv_red_l.
      destruct (red_ty_complete_l _ _ _ iA' HconvA') as [T'' [rT isT]].
      destruct (IH Γ' T'' HΓ isT) as [v [h1 h2]].
      1: eapply TypeTrans; [exact HconvA'|now eapply RedConvTyC].
      exists v; split; econstructor; tea.
      now eapply redty_red.
    (* terms at weak-head normal types *)
    - intros * _ [IHA hA] _ [IHB _] _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      assert [|-[de] Γ'] by now eapply boundary_ctx_conv_l.
      destruct (IHA Γ' U HΓ) as [a [ha ha']]; [eapply TypeRefl; now econstructor|].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. eapply TypeSym, convUniv; now eapply stability. }
      destruct (IHB _ U HΓ') as [b [hb hb']].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nProd gr a b); split; now econstructor.
    - intros * _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      exists nNat; split; constructor.
    - intros * _ Γ' T HΓ iT hT.
      eapply conv_nat_l in hT as ->; tea.
      exists nZero; split; constructor.
    - intros * _ [IH _] _ Γ' T HΓ iT hT.
      eapply conv_nat_l in hT as ->; tea.
      destruct (IH Γ' tNat HΓ) as [v [h1 h2]].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nSucc v); split; now econstructor.
    - intros * _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      exists nEmpty; split; constructor.
    - intros * wf wg _ [IH _] _ Γ' T HΓ iT hT.
      eapply conv_prod_l in hT as (A0 & B0 & [-> eA eB]); tea.
      assert [|-[de] Γ',, A0 ≅ Γ,, A] as HΓ' by (eapply conv_ccons; tea).
      destruct (IH _ B0 HΓ' eB) as [v [h1 h2]].
      exists (nLam v); split; now econstructor.
    - intros * _ [IHA hA] _ [IHB _] _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      assert [|-[de] Γ'] by now eapply boundary_ctx_conv_l.
      destruct (IHA Γ' U HΓ) as [a [ha ha']]; [eapply TypeRefl; now econstructor|].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. eapply TypeSym, convUniv; now eapply stability. }
      destruct (IHB _ U HΓ') as [b [hb hb']].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nSig gr a b); split; now econstructor.
    - intros * wp wq _ [IHf hf] _ [IHs _] _ Γ' T HΓ iT hT.
      eapply conv_sig_l in hT as (A0 & B0 & [-> eA eB]); tea.
      destruct (IHf Γ' A0 HΓ eA) as [va [h1 h1']].
      assert [Γ' |-[de] B[(tFst gr p)..] ≅ B0[(tFst gr q)..]] as hB.
      { eapply typing_subst1; [|exact eB]. eapply stability; [exact hf|exact HΓ]. }
      destruct (IHs Γ' _ HΓ hB) as [vb [h2 h2']].
      exists (nPair va vb); split; now econstructor.
    - intros * _ [IHA hA] _ [IHx _] _ [IHy _] _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      assert [|-[de] Γ'] by now eapply boundary_ctx_conv_l.
      destruct (IHA Γ' U HΓ) as [a [ha ha']]; [eapply TypeRefl; now econstructor|].
      assert [Γ' |-[de] A ≅ A'] by (eapply convUniv; now eapply stability).
      destruct (IHx Γ' A' HΓ) as [vx [hx hx']]; tea.
      destruct (IHy Γ' A' HΓ) as [vy [hy hy']]; tea.
      exists (nId a vx vy); split; now econstructor.
    - intros * _ Γ' T HΓ iT hT.
      eapply conv_id_l in hT as [? [? [? [-> ]]]]; tea.
      exists nRefl; split; constructor.
    - intros * _ [IHA hA] _ [IHB _] _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      assert [|-[de] Γ'] by now eapply boundary_ctx_conv_l.
      destruct (IHA Γ' U HΓ) as [a [ha ha']]; [eapply TypeRefl; now econstructor|].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. eapply TypeSym, convUniv; now eapply stability. }
      destruct (IHB _ U HΓ') as [b [hb hb']].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nSigW gr a b); split; now econstructor.
    - intros * _ [IHa ha] _ [IHb _] _ Γ' T HΓ iT hT.
      eapply conv_sigW_l in hT as (A0 & B0 & [-> eA eB]); tea.
      destruct (IHa Γ' A0 HΓ eA) as [va [h1 h1']].
      assert [Γ' |-[de] B[a..] ≅ B0[a'..]] as hB.
      { eapply typing_subst1; [|exact eB]. eapply stability; [exact ha|exact HΓ]. }
      destruct (IHb Γ' _ HΓ hB) as [vb [h2 h2']].
      exists (nPairW va vb); split; now econstructor.
    - intros * _ [IHA _] _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      destruct (IHA Γ' U HΓ) as [a [ha ha']].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nList a); split; now econstructor.
    - intros * _ Γ' T HΓ iT hT.
      eapply conv_list_l in hT as [A0 [-> _]]; tea.
      exists nNil; split; constructor.
    - intros * _ [IHh _] _ [IHt _] _ Γ' T HΓ iT hT.
      pose proof hT as [A0 [-> eA]]%conv_list_l; tea.
      destruct (IHh Γ' A0 HΓ eA) as [vh [h1 h1']].
      destruct (IHt Γ' (tList A0) HΓ hT) as [vt [h2 h2']].
      exists (nCons vh vt); split; now econstructor.
    - intros * _ [IH _] hP _ Γ' T' HΓ iT hT.
      destruct (IH Γ' HΓ) as [v [T0 [h1 h2 _]]].
      exists v; split; [now econstructor|].
      econstructor; [exact h2|].
      unshelve eapply ty_conv_inj in hT.
      1: now gen_typing.
      1: assumption.
      destruct hP, iT.
      all: cbn in hT; try now exfalso.
      all: now constructor.
    - intros * _ [IH _] _ Γ' T HΓ iT hT.
      eapply conv_univ_l in hT as ->; tea.
      destruct (IH Γ' tProp HΓ) as [v [h1 h2]].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nPrf v); split; now econstructor.
    - intros * _ [IHA hA] _ [IHB _] _ Γ' T HΓ iT hT.
      eapply conv_prop_l in hT as ->; tea.
      destruct (IHA Γ' HΓ) as [a [ha ha']].
      assert [|-[de] Γ',, A' ≅ Γ,, A] as HΓ'.
      { eapply conv_ccons; tea. eapply TypeSym; now eapply stability. }
      destruct (IHB _ tProp HΓ') as [b [hb hb']].
      1: eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l.
      exists (nPall a b); split; now econstructor.
    - intros * wt wu _ IHt _ IHu _ Γ' T' HΓ iT hT.
      eapply conv_prf_l in hT as [P' [-> _]]; tea.
      exists nProof; split.
      + eapply whnf_can_whne in wt as hc; destruct hc as [hc|hn].
        * eapply (nfTmPrf (T := U) (v := nU)); tea.
          intros hn; exfalso; now eapply can_whne_exclusive.
        * destruct (fst (IHt hn) Γ' HΓ) as [v [? [h1 _ _]]].
          eapply (nfTmPrf (v := v)); tea.
          intros; exact h1.
      + eapply whnf_can_whne in wu as hc; destruct hc as [hc|hn].
        * eapply (nfTmPrf (T := U) (v := nU)); tea.
          intros hn; exfalso; now eapply can_whne_exclusive.
        * destruct (fst (IHu hn) Γ' HΓ) as [v [U' [_ h2 _]]].
          eapply (nfTmPrf (T := U') (v := v)); tea.
          intros; exact h2.
  Qed.
End NfConv.

(** ** Normal forms are stable under conversion of the context and of the type *)

Section NfStab.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
    `{!ConvImplies de bn}.

  Lemma nf_ty_ctx {Γ Γ' A v} : [Γ' |-[de] A] -> [|-[de] Γ' ≅ Γ] -> NfTy Γ A v -> NfTy Γ' A v.
  Proof.
    intros hA HΓ h.
    assert [|-[de] Γ ≅ Γ'] as HΓ' by now symmetry.
    assert [Γ |-[de] A] as hA0 by (eapply stability; [exact hA|exact HΓ']).
    assert [Γ |-[bn] A ≅ A] as hb by (eapply ty_conv_compl; now eapply TypeRefl).
    destruct bundled_conv_nf as [Hty _].
    destruct (Hty _ _ _ hb Γ' HΓ) as [w [h1 h2]].
    now rewrite (nf_ty_det h h1).
  Qed.

  Lemma nf_tm_ctx {Γ Γ' A A' t v} : [Γ' |-[de] t : A'] -> [|-[de] Γ' ≅ Γ] -> [Γ' |-[de] A ≅ A'] ->
    NfTm Γ A t v -> NfTm Γ' A' t v.
  Proof.
    intros ht HΓ hA h.
    assert [|-[de] Γ ≅ Γ'] as HΓ' by now symmetry.
    assert [Γ' |-[de] t : A] as ht' by (econstructor; [exact ht|now eapply TypeSym]).
    assert [Γ |-[de] t : A] as ht0 by (eapply stability; [exact ht'|exact HΓ']).
    assert [Γ |-[bn] t ≅ t : A] as hb by (eapply tm_conv_compl; now eapply TermRefl).
    destruct bundled_conv_nf as (_&_&_&_&Htm&_).
    destruct (Htm _ _ _ _ hb Γ' A' HΓ hA) as [w [h1 h2]].
    now rewrite (nf_tm_det h h1).
  Qed.

  Lemma nf_tm_ty {Γ A A' t v} : [Γ |-[de] t : A'] -> [Γ |-[de] A ≅ A'] -> NfTm Γ A t v -> NfTm Γ A' t v.
  Proof.
    intros ht hA h; eapply nf_tm_ctx; tea.
    eapply ctx_refl; boundary.
  Qed.

End NfStab.

(** ** Terms with the same normal form are convertible *)

(** By induction on a bundled algorithmic self-conversion of [t]: any well-typed [u] (at the
    same type, in the same context) with the normal form of [t] is algorithmically convertible
    to [t].  The normal form of [u] is inverted with the lemmas of [NfInv]; the typing of the
    subterms of [u] comes from the [_prem] lemmas of the bundled induction, and the normal
    forms of the subterms of [u] are moved to the context and types of [t] by [NfStab]. *)
Section ConvNf.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
    `{!ConvImplies de bn}.

  Lemma al_sound_ty {Γ A B} : [Γ |-[al] A ≅ B] -> [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[de] A ≅ B].
  Proof. intros h hA hB; now eapply algo_conv_sound_ty. Qed.

  Lemma al_sound_tm {Γ A t u} : [Γ |-[al] t ≅ u : A] -> [Γ |-[de] t : A] -> [Γ |-[de] u : A] ->
    [Γ |-[de] t ≅ u : A].
  Proof. intros h ht hu; destruct algo_conv_sound as (_&_&_&_&H&_); exact (H _ _ _ _ h ht hu). Qed.

  Lemma al_sound_ne {Γ T m n} : [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ m ->
    well_typed (ta := de) Γ n -> [Γ |-[de] m ~ n : T].
  Proof. intros h hm hn; destruct algo_conv_sound as (_&_&H&_); exact (H _ _ _ _ h hm hn). Qed.

  Lemma al_sound_ner {Γ T m n} : [Γ |-[al] m ~h n ▹ T] -> well_typed (ta := de) Γ m ->
    well_typed (ta := de) Γ n -> [Γ |-[de] m ~ n : T].
  Proof. intros h hm hn; destruct algo_conv_sound as (_&_&_&H&_); exact (H _ _ _ _ h hm hn). Qed.

  Lemma nf_ner_typed {Γ T n v} : well_typed (ta := de) Γ n -> NfNeRed Γ T n v -> [Γ |-[de] n : T].
  Proof.
    intros w h; destruct nf_self as (_&_&_&H&_).
    eapply boundary_neu_conv_l, (al_sound_ner (H _ _ _ _ h) w w).
  Qed.

  Lemma al_ne_ty {Γ T T' m n} : [Γ |-[de] m ~ n : T] -> [Γ |-[de] n : T'] -> [Γ |-[de] T ≅ T'].
  Proof. intros h hn; destruct (conv_neu_typing_unique _ _ _ _ h) as [_ _ H]; now apply H. Qed.

  Tactic Notation "pin" constr(h) uconstr(c) :=
    first
    [ pose proof (nf_ty_det h c) as ->
    | pose proof (nf_tyr_det h c) as ->
    | pose proof (nf_tm_det h c) as ->
    | pose proof (nf_tmr_det h c) as ->
    | destruct (nf_ne_det h c) as [_ ->]
    | destruct (nf_ner_det h c) as [_ ->] ].

  Let PTyEq (Γ : context) (A A' : term) := forall B v, [Γ |-[de] B] ->
    NfTy Γ A v -> NfTy Γ B v -> [Γ |-[al] A ≅ B].
  Let PTyRedEq (Γ : context) (A A' : term) := forall B v, [Γ |-[de] B] ->
    NfTyRed Γ A v -> NfTyRed Γ B v -> [Γ |-[al] A ≅h B].
  Let PNeEq (Γ : context) (T m m' : term) := forall n T' v, well_typed (ta := de) Γ n ->
    NfNe Γ T m v -> NfNe Γ T' n v -> [Γ |-[al] m ~ n ▹ T].
  Let PNeRedEq (Γ : context) (T m m' : term) := forall n T' v, well_typed (ta := de) Γ n ->
    NfNeRed Γ T m v -> NfNeRed Γ T' n v -> [Γ |-[al] m ~h n ▹ T].
  Let PTmEq (Γ : context) (A t t' : term) := forall u v, [Γ |-[de] u : A] ->
    NfTm Γ A t v -> NfTm Γ A u v -> [Γ |-[al] t ≅ u : A].
  Let PTmRedEq (Γ : context) (A t t' : term) := forall u v, [Γ |-[de] u : A] ->
    NfTmRed Γ A t v -> NfTmRed Γ A u v -> [Γ |-[al] t ≅h u : A].

  Theorem bundled_nf_conv :
    BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction ; cbn in *.
    (* types *)
    - intros * rA rB cal [IH _] [hA hB] o v ho h1 h2.
      destruct (algo_nf_tyr cal) as [w hw].
      pin h1 (nfTy rA hw).
      destruct (nfTy_inv h2) as [o' [ro ho']].
      destruct (typeConvRed_prem2 _ _ _ _ _ rA ro (hA, ho)) as [hA' ho'w].
      econstructor; [exact rA|exact ro|].
      eapply IH; tea.
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ty cA) as [a ha]; destruct (algo_nf_ty cB) as [b hb].
      pin h1 (nfTyPi ha hb).
      destruct (tyr_pi_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (typePiCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_ty eAal hA0 hA2w) as eA.
      destruct (typePiCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_ty_ctx; [exact hB2w| |exact hB2].
      eapply conv_ccons; [now eapply ctx_refl|exact eA].
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTyU Γ); rewrite (tyr_U_inv h2); constructor.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTyNat Γ); rewrite (tyr_nat_inv h2); constructor.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTyEmpty Γ); rewrite (tyr_empty_inv h2); constructor.
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ty cA) as [a ha]; destruct (algo_nf_ty cB) as [b hb].
      pin h1 (nfTySig ha hb).
      destruct (tyr_sig_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (typeSigCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_ty eAal hA0 hA2w) as eA.
      destruct (typeSigCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_ty_ctx; [exact hB2w| |exact hB2].
      eapply conv_ccons; [now eapply ctx_refl|exact eA].
    - intros * cA [IHA _] cx [IHx _] cy [IHy _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ty cA) as [a ha]; destruct (algo_nf_tm cx) as [vx hvx];
        destruct (algo_nf_tm cy) as [vy hvy].
      pin h1 (nfTyId ha hvx hvy).
      destruct (tyr_id_inv h2) as (A2&x2&y2&[-> hA2 hx2 hy2]).
      destruct (typeIdCongAlg_prem0 _ _ _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_ty eAal hA0 hA2w) as eA.
      destruct (typeIdCongAlg_prem1 _ _ _ _ _ _ _ eA (hl, ho)) as [hx0 hx2w].
      assert (NfTm Γ A x2 vx) as hx2'
        by (eapply nf_tm_ty; [exact hx2w|now eapply TypeSym|exact hx2]).
      pose proof (IHx _ _ hx2w hvx hx2') as exal.
      pose proof (al_sound_tm exal hx0 hx2w) as ex.
      destruct (typeIdCongAlg_prem2 _ _ _ _ _ _ _ eA ex (hl, ho)) as [hy0 hy2w].
      assert (NfTm Γ A y2 vy) as hy2'
        by (eapply nf_tm_ty; [exact hy2w|now eapply TypeSym|exact hy2]).
      econstructor; [exact eAal|exact exal|].
      eapply IHy; tea.
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ty cA) as [a ha]; destruct (algo_nf_ty cB) as [b hb].
      pin h1 (nfTySigW ha hb).
      destruct (tyr_sigW_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (typeSigWCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_ty eAal hA0 hA2w) as eA.
      destruct (typeSigWCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_ty_ctx; [exact hB2w| |exact hB2].
      eapply conv_ccons; [now eapply ctx_refl|exact eA].
    - intros * cA [IHA _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ty cA) as [a ha].
      pin h1 (nfTyList ha).
      destruct (tyr_list_inv h2) as (A2&[-> hA2]).
      destruct (typeListCongAlg_prem0 _ _ _ (hl, ho)) as [_ hA2w].
      econstructor; eapply IHA; tea.
    - intros * wM wN cMN [IH _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ne cMN) as [w hw].
      pin h1 (nfTyNeu wM hw).
      destruct (tyr_ne_inv (nf_ne_out hw) h2) as [wo [To hTo]].
      destruct (typeNeuConvAlg_prem2 _ _ _ wM wo (hl, ho)) as [_ wto].
      econstructor; [exact wM|exact wo|].
      eapply IH; tea.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTyProp Γ); rewrite (tyr_prop_inv h2); constructor.
    - intros * cP [IHP _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cP) as [p hp].
      pin h1 (nfTyPrf hp).
      destruct (tyr_prf_inv h2) as (Q&[-> hQ]).
      destruct (typePrfCongAlg_prem0 _ _ _ (hl, ho)) as [_ hQw].
      econstructor; eapply IHP; tea.
    (* neutrals *)
    - intros * hin [wl wr] o To v wo h1 h2.
      pin h1 (nfNeVar hin).
      destruct (ne_rel_inv h2) as [-> _].
      now constructor.
    - intros * cmn [IHm _] ctu [IHt _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner cmn) as [vm hvm]; destruct (algo_nf_tm ctu) as [vt hvt].
      pin h1 (nfNeApp hvm hvt).
      destruct (ne_app_inv h2) as (m2&t2&A2&B2&[-> -> hm2 ht2]).
      destruct (neuAppCongAlg_prem0 _ _ _ _ _ (wl, wo)) as [wm wm2].
      pose proof (IHm _ _ _ wm2 hvm hm2) as emal.
      pose proof (al_sound_ner emal wm wm2) as em.
      destruct (neuAppCongAlg_prem1 _ _ _ _ _ _ _ em (wl, wo)) as [ht0 ht2w].
      pose proof (al_ne_ty em (nf_ner_typed wm2 hm2)) as [eA _]%prod_ty_inj.
      econstructor; [exact emal|].
      eapply IHt; [exact ht2w|exact hvt|].
      eapply nf_tm_ty; [exact ht2w|exact eA|exact ht2].
    - intros * cn [IHn _] cP [IHP _] cz [IHz _] cs [IHs _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner cn) as [vn hvn]; destruct (algo_nf_ty cP) as [vP hvP];
        destruct (algo_nf_tm cz) as [vz hvz]; destruct (algo_nf_tm cs) as [vs hvs].
      pin h1 (nfNeNatElim hvn hvP hvz hvs).
      destruct (ne_natElim_inv h2) as (P2&hz2&hs2&n2&[-> -> hn2 hP2 hz2' hs2']).
      destruct (neuNatElimCong_prem0 _ _ _ _ _ _ _ _ _ (wl, wo)) as [wn wn2].
      pose proof (IHn _ _ _ wn2 hvn hn2) as enal.
      pose proof (al_sound_ner enal wn wn2) as en.
      destruct (neuNatElimCong_prem1 _ _ _ _ _ _ _ _ _ en (wl, wo)) as [hP0 hP2w].
      pose proof (IHP _ _ hP2w hvP hP2) as ePal.
      pose proof (al_sound_ty ePal hP0 hP2w) as eP.
      destruct (neuNatElimCong_prem2 _ _ _ _ _ _ _ _ _ en eP (wl, wo)) as [hz0 hz2w].
      assert [|-[de] Γ] by boundary.
      assert (NfTm Γ P[tZero..] hz2 vz) as hz2''.
      { eapply nf_tm_ty; [exact hz2w| |exact hz2'].
        eapply typing_subst1; [eapply TermRefl; now econstructor|now eapply TypeSym]. }
      pose proof (IHz _ _ hz2w hvz hz2'') as ezal.
      pose proof (al_sound_tm ezal hz0 hz2w) as ez.
      destruct (neuNatElimCong_prem3 _ _ _ _ _ _ _ _ _ en eP ez (wl, wo)) as [hs0 hs2w].
      assert (NfTm Γ (elimSuccHypTy gp gq P) hs2 vs) as hs2''.
      { eapply nf_tm_ty; [exact hs2w| |exact hs2'].
        eapply elimSuccHypTy_conv; [assumption|exact hP2w|now eapply TypeSym]. }
      econstructor; [exact enal|exact ePal|exact ezal|].
      eapply IHs; tea.
    - intros * ce [IHe _] cP [IHP _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner ce) as [ve hve]; destruct (algo_nf_ty cP) as [vP hvP].
      pin h1 (nfNeEmptyElim hve hvP).
      destruct (ne_emptyElim_inv h2) as (P2&e2&[-> -> he2 hP2]).
      destruct (neuEmptyElimCong_prem0 _ _ _ _ _ (wl, wo)) as [we we2].
      pose proof (IHe _ _ _ we2 hve he2) as eeal.
      pose proof (al_sound_ner eeal we we2) as ee.
      destruct (neuEmptyElimCong_prem1 _ _ _ _ _ ee (wl, wo)) as [hP0 hP2w].
      econstructor; [exact eeal|].
      eapply IHP; tea.
    - intros * cmn [IHm _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner cmn) as [vm hvm].
      pin h1 (nfNeFst hvm).
      destruct (ne_fst_inv h2) as (m2&A2&B2&[-> -> hm2]).
      destruct (neuFstCongAlg_prem0 _ _ _ (wl, wo)) as [wm wm2].
      econstructor; eapply IHm; tea.
    - intros * cmn [IHm _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner cmn) as [vm hvm].
      pin h1 (nfNeSnd hvm).
      destruct (ne_snd_inv h2) as (m2&A2&B2&[-> -> hm2]).
      destruct (neuSndCongAlg_prem0 _ _ _ (wl, wo)) as [wm wm2].
      econstructor; eapply IHm; tea.
    - intros * ce [IHe _] cP [IHP _] cr [IHr _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner ce) as [ve hve]; destruct (algo_nf_ty cP) as [vP hvP];
        destruct (algo_nf_tm cr) as [vr hvr].
      pin h1 (nfNeIdElim hve hvP hvr).
      destruct (ne_idElim_inv h2) as (A2&x2&P2&hr2&y2&e2&A3&x3&y3&[-> -> he2 hP2 hr2']).
      destruct (neuIdElimCong_prem0 _ _ _ _ _ _ _ _ _ _ _ _ _ (wl, wo)) as [we we2].
      pose proof (IHe _ _ _ we2 hve he2) as eeal.
      pose proof (al_sound_ner eeal we we2) as ee.
      destruct (neuIdElimCong_prem1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ee (wl, wo)) as [hP0 hP2w].
      pose proof (conv_neu_typing_unique _ _ _ _ ee) as [_ hte hte'].
      assert [Γ |-[de] tId A'' x'' y''] as hT by boundary.
      destruct (idElimConv (T := tId A'' x'' y'') (A'' := A'') (x'' := x'') (y'' := y'') wl wo hte hte') as
        (AT&xT&yT&[eqT eA eAT eA'' ex exT ex'' ey eyT ey'']).
      1: now eapply TypeRefl.
      1: constructor.
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ≅
        Γ,, A2,, tId A2⟨@wk1 Γ A2⟩ x2⟨@wk1 Γ A2⟩ (tRel 0)] as HΓP.
      { eapply idElimMotiveCtxConv; [now eapply ctx_refl|now eapply TypeSym|].
        eapply TermConv; [now eapply TermSym|exact eA]. }
      pose proof (IHP _ _ hP2w hvP (nf_ty_ctx hP2w HΓP hP2)) as ePal.
      pose proof (al_sound_ty ePal hP0 hP2w) as eP.
      destruct (neuIdElimCong_prem2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ee eP (wl, wo)) as [hr0 hr2w].
      assert (NfTm Γ P[tRefl A x .: x..] hr2 vr) as hr2''.
      { eapply nf_tm_ty; [exact hr2w| |exact hr2'].
        eapply TypeSym, typing_subst2; tea.
        match goal with |- [_ |-[de] _ ≅ _ : ?T] => replace T with (tId A x x) by (now bsimpl) end.
        now eapply TermReflCong. }
      econstructor; [exact eeal|exact ePal|].
      eapply IHr; tea.
    - intros * cn [IHn _] cC [IHC _] cu [IHu _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner cn) as [vn hvn]; destruct (algo_nf_ty cC) as [vC hvC];
        destruct (algo_nf_tm cu) as [vu hvu].
      pin h1 (nfNeProdRec hvn hvC hvu).
      destruct (ne_prodRec_inv h2) as (C2&n2&u2&A2&B2&[-> -> hn2 hC2 hu2]).
      destruct (neuProdRecCong_prem0 _ _ _ _ _ _ _ (wl, wo)) as [wn wn2].
      pose proof (IHn _ _ _ wn2 hvn hn2) as enal.
      pose proof (al_sound_ner enal wn wn2) as en.
      destruct (neuProdRecCong_prem1 _ _ _ _ _ _ _ _ _ en (wl, wo)) as [hC0 hC2w].
      pose proof (al_ne_ty en (nf_ner_typed wn2 hn2)) as eS.
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, tSigW gr A B ≅ Γ,, tSigW gr A2 B2] as HΓC
        by (eapply conv_ccons; [now eapply ctx_refl|exact eS]).
      pose proof (IHC _ _ hC2w hvC (nf_ty_ctx hC2w HΓC hC2)) as eCal.
      pose proof (al_sound_ty eCal hC0 hC2w) as eC.
      destruct (neuProdRecCong_prem2 _ _ _ _ _ _ _ _ _ en eC (wl, wo)) as [hu0 hu2w].
      pose proof eS as [eA eB]%sigW_ty_inj.
      assert [Γ |-[de] tSigW gr A B] as [hA hB]%sigW_ty_inv by boundary.
      assert [Γ |-[de] tSigW gr A2 B2] as [hA2 hB2]%sigW_ty_inv by boundary.
      assert [|-[de] Γ,, A,, B ≅ Γ,, A2,, B2] as HΓu
        by (eapply conv_ccons; [eapply conv_ccons; [now eapply ctx_refl|exact eA]|exact eB]).
      assert [Γ,, A,, B |-[de] prodRecMotive gr A2 B2 C2 ≅ prodRecMotive gr A B C] as hmot.
      { eapply TypeSym, prodRecMotive_conv_annot; tea. }
      econstructor; [exact enal|exact eCal|].
      eapply IHu; [exact hu2w|exact hvu|].
      eapply nf_tm_ctx; [exact hu2w|exact HΓu|exact hmot|exact hu2].
    - intros * cn [IHn _] cP [IHP _] chn [IHhn _] chc [IHhc _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ner cn) as [vn hvn]; destruct (algo_nf_ty cP) as [vP hvP];
        destruct (algo_nf_tm chn) as [vhn hvhn]; destruct (algo_nf_tm chc) as [vhc hvhc].
      pin h1 (nfNeListElim hvn hvP hvhn hvhc).
      destruct (ne_listElim_inv h2) as (A2&P2&hn2&hc2&n2&A3&[-> -> hn2' hP2 hhn2 hhc2]).
      destruct (neuListElimCong_prem0 _ _ _ _ _ _ _ _ _ _ _ (wl, wo)) as [wn wn2].
      pose proof (IHn _ _ _ wn2 hvn hn2') as enal.
      pose proof (al_sound_ner enal wn wn2) as en.
      destruct (listElim_neu_annot _ _ _ _ _ _ _ _ _ _ _ _ en (wl, wo))
        as [eA'' eAA2 hA hPw hP2w' hhnw hhn2w hhcw hhc2w].
      destruct (neuListElimCong_prem1 _ _ _ _ _ _ _ _ _ _ _ _ en (wl, wo)) as [hP0 hP2w].
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, tList A ≅ Γ,, tList A2] as HΓP.
      { eapply conv_ccons; [now eapply ctx_refl|]. now eapply TypeListCong. }
      pose proof (IHP _ _ hP2w hvP (nf_ty_ctx hP2w HΓP hP2)) as ePal.
      pose proof (al_sound_ty ePal hP0 hP2w) as eP.
      destruct (neuListElimCong_prem2 _ _ _ _ _ _ _ _ _ _ _ _ en eP (wl, wo)) as [hhn0 hhn2w0].
      assert (NfTm Γ P[(tNil A)..] hn2 vhn) as hhn2''.
      { eapply nf_tm_ty; [exact hhn2w0| |exact hhn2].
        eapply TypeSym, typing_subst1; [|exact eP].
        eapply TermNilCong; [exact hA|now eapply TypeRefl|exact eAA2]. }
      pose proof (IHhn _ _ hhn2w0 hvhn hhn2'') as ehnal.
      pose proof (al_sound_tm ehnal hhn0 hhn2w0) as ehn.
      destruct (neuListElimCong_prem3 _ _ _ _ _ _ _ _ _ _ _ _ en eP ehn (wl, wo)) as [hhc0 hhc2w0].
      assert (NfTm Γ (elimConsHypTy gp gq gr A P) hc2 vhc) as hhc2''.
      { eapply nf_tm_ty; [exact hhc2w0| |exact hhc2].
        eapply TypeSym, elimConsHypTy_conv; [exact hA|exact eAA2|exact hP0|exact eP]. }
      econstructor; [exact enal|exact ePal|exact ehnal|].
      eapply IHhc; tea.
    - intros * cA [IHA _] [wl wr] o To v wo h1 h2.
      destruct (algo_nf_ty cA) as [a ha].
      pin h1 (nfNePAbsurd (e := e) ha).
      destruct (ne_pAbsurd_inv h2) as (A2&e2&[-> -> hA2]).
      destruct (neuPAbsurdCongAlg_prem0 _ _ _ _ _ (wl, wo)) as [hA0 hA2w].
      econstructor; eapply IHA; tea.
    - intros * cm [IHm _] rA wA [wl wr] o To v wo h1 h2.
      destruct (nfNeRed_inv h1) as (T0&[h1' rT0 _]).
      destruct (algo_nf_ne cm) as [w hw].
      destruct (nf_ne_det h1' hw) as [-> ->].
      destruct (nfNeRed_inv h2) as (T1&[h2' _ _]).
      econstructor; [|exact rA|exact wA].
      eapply IHm; tea.
    - intros * rA rt ru cal [IH _] [ht hu] o v ho h1 h2.
      destruct (algo_nf_tmr cal) as [w hw].
      pin h1 (nfTm rA rt hw).
      destruct (nfTm_inv h2) as (A2&o'&[rA2 ro hro]).
      assert (A2 = A') as ->.
      { pose proof cal as [_ _ iA']%algo_conv_wh.
        eapply whred_det; [| |exact rA2|exact rA].
        - eapply isType_whnf, (fun h => fst (nf_tmr_wh h)); exact hro.
        - now eapply isType_whnf. }
      destruct (termConvRed_prem3 _ _ _ _ _ _ _ rA rt ro (ht, ho)) as [ht' ho'].
      econstructor; [exact rA|exact rt|exact ro|].
      eapply IH; tea.
    (* terms at weak-head normal types *)
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cA) as [a ha]; destruct (algo_nf_tm cB) as [b hb].
      pin h1 (nfTmPi ha hb).
      destruct (tmr_pi_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (termPiCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_tm eAal hA0 hA2w) as eA.
      destruct (termPiCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, A ≅ Γ,, A2] as HΓ
        by (eapply conv_ccons; [now eapply ctx_refl|now eapply convUniv]).
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_tm_ctx; [exact hB2w|exact HΓ| |exact hB2].
      eapply TypeRefl; econstructor; boundary.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTmNat Γ); rewrite (tmr_nat_inv h2); constructor.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTmZero Γ); rewrite (tmr_zero_inv h2); constructor.
    - intros * ct [IH _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm ct) as [w hw].
      pin h1 (nfTmSucc hw).
      destruct (tmr_succ_inv h2) as (o1&[-> ho1]).
      destruct (termSuccCongAlg_prem0 _ _ _ (hl, ho)) as [_ ho1w].
      econstructor; eapply IH; tea.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTmEmpty Γ); rewrite (tmr_empty_inv h2); constructor.
    - intros * wf wg cfg [IH _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cfg) as [w hw].
      pin h1 (nfTmFun wf hw).
      destruct (tmr_lam_inv h2) as [wo hwo].
      econstructor; [exact wf|exact wo|].
      eapply IH; [|exact hw|exact hwo].
      now eapply typing_eta'.
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cA) as [a ha]; destruct (algo_nf_tm cB) as [b hb].
      pin h1 (nfTmSig ha hb).
      destruct (tmr_sig_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (termSigCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_tm eAal hA0 hA2w) as eA.
      destruct (termSigCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, A ≅ Γ,, A2] as HΓ
        by (eapply conv_ccons; [now eapply ctx_refl|now eapply convUniv]).
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_tm_ctx; [exact hB2w|exact HΓ| |exact hB2].
      eapply TypeRefl; econstructor; boundary.
    - intros * wp wq cf [IHf _] cs [IHs _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cf) as [va hva]; destruct (algo_nf_tm cs) as [vb hvb].
      pin h1 (nfTmPair wp hva hvb).
      destruct (tmr_pair_inv h2) as [wo ho1 ho2].
      destruct (termPairConvAlg_prem2 _ _ _ _ _ wp wo (hl, ho)) as [hf0 hfo].
      pose proof (IHf _ _ hfo hva ho1) as efal.
      pose proof (al_sound_tm efal hf0 hfo) as ef.
      destruct (termPairConvAlg_prem3 _ _ _ _ _ wp wo ef (hl, ho)) as [hs0 hso].
      assert [Γ |-[de] tSig gr A B] as [hA hB]%sig_ty_inv by boundary.
      assert (NfTm Γ B[(tFst gr p)..] (tSnd gr o) vb) as ho2'.
      { eapply nf_tm_ty; [exact hso| |exact ho2].
        eapply typing_subst1; [now eapply TermSym|]. eapply TypeRefl; exact hB. }
      econstructor; [exact wp|exact wo|exact efal|].
      eapply IHs; tea.
    - intros * cA [IHA _] cx [IHx _] cy [IHy _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cA) as [a ha]; destruct (algo_nf_tm cx) as [vx hvx];
        destruct (algo_nf_tm cy) as [vy hvy].
      pin h1 (nfTmId ha hvx hvy).
      destruct (tmr_id_inv h2) as (A2&x2&y2&[-> hA2 hx2 hy2]).
      destruct (termIdCongAlg_prem0 _ _ _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_tm eAal hA0 hA2w) as eA.
      destruct (termIdCongAlg_prem1 _ _ _ _ _ _ _ eA (hl, ho)) as [hx0 hx2w].
      assert (NfTm Γ A x2 vx) as hx2'
        by (eapply nf_tm_ty; [exact hx2w|eapply TypeSym; now eapply convUniv|exact hx2]).
      pose proof (IHx _ _ hx2w hvx hx2') as exal.
      pose proof (al_sound_tm exal hx0 hx2w) as ex.
      destruct (termIdCongAlg_prem2 _ _ _ _ _ _ _ eA ex (hl, ho)) as [hy0 hy2w].
      assert (NfTm Γ A y2 vy) as hy2'
        by (eapply nf_tm_ty; [exact hy2w|eapply TypeSym; now eapply convUniv|exact hy2]).
      econstructor; [exact eAal|exact exal|].
      eapply IHy; tea.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTmRefl Γ A A'' x y y').
      destruct (tmr_refl_inv h2) as (A2&x2&->).
      constructor.
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cA) as [a ha]; destruct (algo_nf_tm cB) as [b hb].
      pin h1 (nfTmSigW ha hb).
      destruct (tmr_sigW_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (termSigWCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_tm eAal hA0 hA2w) as eA.
      destruct (termSigWCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, A ≅ Γ,, A2] as HΓ
        by (eapply conv_ccons; [now eapply ctx_refl|now eapply convUniv]).
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_tm_ctx; [exact hB2w|exact HΓ| |exact hB2].
      eapply TypeRefl; econstructor; boundary.
    - intros * ca [IHa _] cb [IHb _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm ca) as [va hva]; destruct (algo_nf_tm cb) as [vb hvb].
      pin h1 (nfTmPairW (A' := A') (B' := B') hva hvb).
      destruct (tmr_pairW_inv h2) as (A2&B2&a2&b2&[-> ha2 hb2]).
      destruct (termPairWCongAlg_prem0 _ _ _ _ _ _ _ _ _ _ _ (hl, ho)) as [ha0 ha2w].
      pose proof (IHa _ _ ha2w hva ha2) as eaal.
      pose proof (al_sound_tm eaal ha0 ha2w) as ea.
      destruct (termPairWCongAlg_prem1 _ _ _ _ _ _ _ _ _ _ _ ea (hl, ho)) as [hb0 hb2w].
      assert [Γ |-[de] tSigW gr A B] as [hA hB]%sigW_ty_inv by boundary.
      assert (NfTm Γ B[a..] b2 vb) as hb2'.
      { eapply nf_tm_ty; [exact hb2w| |exact hb2].
        eapply typing_subst1; [now eapply TermSym|]. eapply TypeRefl; exact hB. }
      econstructor; [exact eaal|].
      eapply IHb; tea.
    - intros * cA [IHA _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cA) as [a ha].
      pin h1 (nfTmList ha).
      destruct (tmr_list_inv h2) as (A2&[-> hA2]).
      destruct (termListCongAlg_prem0 _ _ _ (hl, ho)) as [_ hA2w].
      econstructor; eapply IHA; tea.
    - intros * _ o v ho h1 h2.
      pin h1 (@nfTmNil Γ A A').
      destruct (tmr_nil_inv h2) as [A2 ->].
      constructor.
    - intros * ch [IHh _] ct [IHt _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm ch) as [vh hvh]; destruct (algo_nf_tm ct) as [vt hvt].
      pin h1 (nfTmCons (A' := A') hvh hvt).
      destruct (tmr_cons_inv h2) as (A2&hd2&tl2&[-> hh2 ht2]).
      destruct (termConsCongAlg_prem0 _ _ _ _ _ _ _ _ (hl, ho)) as [hh0 hh2w].
      pose proof (IHh _ _ hh2w hvh hh2) as ehal.
      pose proof (al_sound_tm ehal hh0 hh2w) as eh.
      destruct (termConsCongAlg_prem1 _ _ _ _ _ _ _ _ eh (hl, ho)) as [_ ht2w].
      econstructor; [exact ehal|].
      eapply IHt; tea.
    - intros * cmn [IH _] pos [hl hr] o v ho h1 h2.
      destruct (algo_nf_ne cmn) as [w hw].
      pin h1 (nfTmNeu hw pos).
      destruct (tmr_ne_inv (nf_ne_out hw) h2) as [To hTo].
      econstructor; [|exact pos].
      eapply IH; [|exact hw|exact hTo].
      now eexists.
    - intros * cP [IH _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_tm cP) as [p hp].
      pin h1 (nfTmPrfTy hp).
      destruct (tmr_prfTy_inv h2) as (Q&[-> hQ]).
      destruct (termPrfCongAlg_prem0 _ _ _ (hl, ho)) as [_ hQw].
      econstructor; eapply IH; tea.
    - intros * cA [IHA _] cB [IHB _] [hl hr] o v ho h1 h2.
      destruct (algo_nf_ty cA) as [a ha]; destruct (algo_nf_tm cB) as [b hb].
      pin h1 (nfTmPall ha hb).
      destruct (tmr_pall_inv h2) as (A2&B2&[-> hA2 hB2]).
      destruct (termPallCongAlg_prem0 _ _ _ _ _ (hl, ho)) as [hA0 hA2w].
      pose proof (IHA _ _ hA2w ha hA2) as eAal.
      pose proof (al_sound_ty eAal hA0 hA2w) as eA.
      destruct (termPallCongAlg_prem1 _ _ _ _ _ eA (hl, ho)) as [_ hB2w].
      assert [|-[de] Γ] by boundary.
      assert [|-[de] Γ,, A ≅ Γ,, A2] as HΓ
        by (eapply conv_ccons; [now eapply ctx_refl|exact eA]).
      econstructor; [exact eAal|].
      eapply IHB; [exact hB2w|exact hb|].
      eapply nf_tm_ctx; [exact hB2w|exact HΓ| |exact hB2].
      eapply TypeRefl; econstructor; boundary.
    - intros * wt wu ft IHt fu IHu [hl hr] o v ho h1 h2.
      destruct (tmr_prf_inv h2) as [wo [To [w hw]]].
      eapply termPrfIrrAlg; [exact wt|exact wo|exact ft|].
      intros hne; exact (nf_ne_self (hw hne)).
  Qed.
End ConvNf.

(** ** Normal forms decide conversion *)

Section NfConvIff.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
    `{!ConvImplies de bn}.

  Lemma conv_nf_ty {Γ A B} : [Γ |-[de] A ≅ B] -> ∑ v, NfTy Γ A v × NfTy Γ B v.
  Proof.
    intros h.
    assert [|-[de] Γ] as hΓ by boundary.
    destruct bundled_conv_nf as [Hc _].
    eapply Hc; [now eapply ty_conv_compl|now eapply ctx_refl].
  Qed.

  Lemma conv_nf_tm {Γ A t u} : [Γ |-[de] t ≅ u : A] -> ∑ v, NfTm Γ A t v × NfTm Γ A u v.
  Proof.
    intros h.
    assert [|-[de] Γ] as hΓ by boundary.
    assert [Γ |-[de] A] as hA by boundary.
    destruct bundled_conv_nf as (_&_&_&_&Hc&_).
    eapply Hc; [now eapply tm_conv_compl|now eapply ctx_refl|now eapply TypeRefl].
  Qed.

  (** Every well-typed type and term has a normal form. *)
  Theorem nf_ty_total {Γ A} : [Γ |-[de] A] -> ∑ v, NfTy Γ A v.
  Proof. intros h; destruct (conv_nf_ty (TypeRefl h)) as [v [hv _]]; now exists v. Qed.

  Theorem nf_tm_total {Γ A t} : [Γ |-[de] t : A] -> ∑ v, NfTm Γ A t v.
  Proof. intros h; destruct (conv_nf_tm (TermRefl h)) as [v [hv _]]; now exists v. Qed.

  (** Same normal form implies convertibility. *)
  Lemma nf_conv_ty {Γ A B v} : [Γ |-[de] A] -> [Γ |-[de] B] -> NfTy Γ A v -> NfTy Γ B v ->
    [Γ |-[de] A ≅ B].
  Proof.
    intros hA hB h1 h2.
    destruct bundled_nf_conv as [Hc _].
    eapply al_sound_ty; [|exact hA|exact hB].
    eapply Hc; [now eapply ty_conv_compl, TypeRefl|exact hB|exact h1|exact h2].
  Qed.

  Lemma nf_conv_tm {Γ A t u v} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> NfTm Γ A t v ->
    NfTm Γ A u v -> [Γ |-[de] t ≅ u : A].
  Proof.
    intros ht hu h1 h2.
    destruct bundled_nf_conv as (_&_&_&_&Hc&_).
    eapply al_sound_tm; [|exact ht|exact hu].
    eapply Hc; [now eapply tm_conv_compl, TermRefl|exact hu|exact h1|exact h2].
  Qed.

  (** Two types (terms at the same type) are convertible iff their normal forms are equal. *)
  Theorem nf_ty_conv_iff {Γ A B v w} : [Γ |-[de] A] -> [Γ |-[de] B] -> NfTy Γ A v -> NfTy Γ B w ->
    ([Γ |-[de] A ≅ B] -> v = w) × (v = w -> [Γ |-[de] A ≅ B]).
  Proof.
    intros hA hB h1 h2; split.
    - intros e; destruct (conv_nf_ty e) as [u [h1' h2']].
      now rewrite (nf_ty_det h1 h1'), (nf_ty_det h2 h2').
    - intros ->; now eapply nf_conv_ty.
  Qed.

  Theorem nf_tm_conv_iff {Γ A t u v w} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] ->
    NfTm Γ A t v -> NfTm Γ A u w ->
    ([Γ |-[de] t ≅ u : A] -> v = w) × (v = w -> [Γ |-[de] t ≅ u : A]).
  Proof.
    intros ht hu h1 h2; split.
    - intros e; destruct (conv_nf_tm e) as [o [h1' h2']].
      now rewrite (nf_tm_det h1 h1'), (nf_tm_det h2 h2').
    - intros ->; now eapply nf_conv_tm.
  Qed.
End NfConvIff.

(** ** η-long shape *)

(** At a type that reduces to a Π type the normal form is a λ, at a Σ type a pair, and at a
    proposition the single proof [nProof]: normal forms are η-long. *)

Lemma nf_tm_whred {Γ A t v B} : NfTm Γ A t v -> [A ⤳* B] -> whnf B ->
  ∑ t', [t ⤳* t'] × NfTmRed Γ B t' v.
Proof.
  intros h r w; destruct (nfTm_inv h) as (A'&t'&[rA rt hr]).
  assert (A' = B) as -> by (eapply whred_det; tea; eapply isType_whnf, (fun h => fst (nf_tmr_wh h)); eassumption).
  now exists t'.
Qed.

Lemma nf_tm_pi_shape {Γ A t v g B C} : NfTm Γ A t v -> [A ⤳* tProd g B C] -> ∑ w, v = nLam w.
Proof.
  intros h r; destruct (nf_tm_whred h r ltac:(constructor)) as (t'&_&hr).
  inversion hr; subst; try nf_refute; now eexists.
Qed.

Lemma nf_tm_sig_shape {Γ A t v g B C} : NfTm Γ A t v -> [A ⤳* tSig g B C] ->
  ∑ va vb, v = nPair va vb.
Proof.
  intros h r; destruct (nf_tm_whred h r ltac:(constructor)) as (t'&_&hr).
  inversion hr; subst; try nf_refute; now do 2 eexists.
Qed.

Lemma nf_tm_prf_shape {Γ A t v P} : NfTm Γ A t v -> [A ⤳* tPrf P] -> v = nProof.
Proof.
  intros h r; destruct (nf_tm_whred h r ltac:(constructor)) as (t'&_&hr).
  inversion hr; subst; try nf_refute; reflexivity.
Qed.

(** ** An executable normaliser *)

(** [nf_fuel k Γ A t] computes the normal form of [t] at [A] with fuel [k].  It is sound
    ([nf_fuel_sound]) and complete ([nf_fuel_complete]) for the relation [NfTm], so by
    [nf_tm_total] it succeeds on every well-typed term for some fuel. *)

(** One step of weak-head reduction, and decidable weak-head normal forms. *)

Fixpoint wh_step (t : term) : option term :=
  match t with
  | tApp g f a =>
      match f with
      | tLambda _ _ b => Some b[a..]
      | _ => option_map (fun f' => tApp g f' a) (wh_step f)
      end
  | tNatElim gp gq P hz hs n =>
      match n with
      | tZero => Some hz
      | tSucc n' => Some (tApp gq (tApp gp hs n') (tNatElim gp gq P hz hs n'))
      | _ => option_map (tNatElim gp gq P hz hs) (wh_step n)
      end
  | tEmptyElim P e => option_map (tEmptyElim P) (wh_step e)
  | tFst g p =>
      match p with
      | tPair _ _ _ a _ => Some a
      | _ => option_map (tFst g) (wh_step p)
      end
  | tSnd g p =>
      match p with
      | tPair _ _ _ _ b => Some b
      | _ => option_map (tSnd g) (wh_step p)
      end
  | tIdElim A x P hr y e =>
      match e with
      | tRefl _ _ => Some hr
      | _ => option_map (tIdElim A x P hr y) (wh_step e)
      end
  | tProdRec r g C p u =>
      match p with
      | tPairW _ _ _ a b => Some u[b .: a..]
      | _ => option_map (fun p' => tProdRec r g C p' u) (wh_step p)
      end
  | tListElim gp gq gr A P hn hc l =>
      match l with
      | tNil _ => Some hn
      | tCons _ x xs => Some (tApp gr (tApp gq (tApp gp hc x) xs) (tListElim gp gq gr A P hn hc xs))
      | _ => option_map (tListElim gp gq gr A P hn hc) (wh_step l)
      end
  | _ => None
  end.

Lemma wh_step_complete {t u} : [t ⤳ u] -> wh_step t = Some u.
Proof.
  induction 1; try reflexivity.
  all: cbn; match goal with ih : wh_step ?t = Some _ |- _ =>
    destruct t; cbn -[wh_step]; try (rewrite ih; reflexivity); cbn in ih; discriminate end.
Qed.

Lemma wh_step_sound t : forall u, wh_step t = Some u -> [t ⤳ u].
Proof.
  induction t; intros u h; cbn in h; try discriminate.
  all: try match type of h with
    | (match ?x with _ => _ end) = _ => destruct x; cbn -[wh_step] in h
    end.
  all: repeat match goal with
    | h : option_map _ ?o = Some _ |- _ =>
        let E := fresh "E" in destruct o as [?|] eqn:E; cbn in h; [|discriminate h]
    | h : Some _ = Some _ |- _ => injection h as <-
    | h : None = Some _ |- _ => discriminate h
    end.
  all: try solve [now econstructor].
  all: econstructor; match goal with ih : forall u, wh_step ?t = Some u -> _, e : wh_step ?t = Some _ |- _ =>
    exact (ih _ e) end.
Qed.

Fixpoint whneb (t : term) : bool :=
  match t with
  | tRel _ | tPAbsurd _ _ => true
  | tApp _ n _ | tNatElim _ _ _ _ _ n | tEmptyElim _ n | tFst _ n | tSnd _ n
  | tIdElim _ _ _ _ _ n | tProdRec _ _ _ n _ | tListElim _ _ _ _ _ _ _ n => whneb n
  | _ => false
  end.

Definition whnfb (t : term) : bool :=
  match t with
  | tRel _ | tPAbsurd _ _ | tApp _ _ _ | tNatElim _ _ _ _ _ _ | tEmptyElim _ _ | tFst _ _
  | tSnd _ _ | tIdElim _ _ _ _ _ _ | tProdRec _ _ _ _ _ | tListElim _ _ _ _ _ _ _ _ => whneb t
  | _ => true
  end.

Lemma whneb_sound t : whneb t = true -> whne t.
Proof. induction t; cbn; intros h; try discriminate; constructor; auto. Qed.

Lemma whneb_complete {t} : whne t -> whneb t = true.
Proof. induction 1; cbn; auto. Qed.

Lemma whnfb_sound t : whnfb t = true -> whnf t.
Proof. destruct t; intros h; try solve [constructor]; constructor; now apply whneb_sound. Qed.

Lemma whnfb_complete {t} : whnf t -> whnfb t = true.
Proof.
  destruct 1 as [| | | | | | | | | | | | | | | | | | | | |n w]; try reflexivity.
  destruct w; cbn; try reflexivity; now apply whneb_complete.
Qed.

(** Weak-head evaluation with fuel. *)
Fixpoint whr (k : nat) (t : term) : option term :=
  match k with
  | 0 => None
  | S k =>
      if whnfb t then Some t else
      match wh_step t with
      | Some u => whr k u
      | None => None
      end
  end.

Lemma whr_sound k : forall t u, whr k t = Some u -> [t ⤳* u] × whnf u.
Proof.
  induction k; intros t u; cbn; [discriminate|].
  destruct (whnfb t) eqn:E.
  - intros [=<-]; split; [reflexivity|now apply whnfb_sound].
  - destruct (wh_step t) eqn:E'; [|discriminate].
    intros h; destruct (IHk _ _ h) as [r w]; split; [|exact w].
    econstructor; [now eapply wh_step_sound|exact r].
Qed.

Lemma whr_complete {t u} : [t ⤳* u] -> whnf u -> ∑ k, forall k', k <= k' -> whr k' t = Some u.
Proof.
  induction 1 as [t|t t' u s r IH]; intros w.
  - exists 1; intros [|k'] hk; [lia|cbn]; now rewrite (whnfb_complete w).
  - destruct (IH w) as [k hk]; exists (S k); intros [|k'] hk'; [lia|cbn].
    destruct (whnfb t) eqn:E.
    + exfalso; eapply whnf_nored; [now apply whnfb_sound|exact s].
    + rewrite (wh_step_complete s); apply hk; lia.
Qed.

(** Context lookup. *)
Fixpoint ctx_nth (Γ : context) (n : nat) : option term :=
  match Γ, n with
  | cons d _, 0 => Some d⟨↑⟩
  | cons _ Γ, S n => option_map (ren_term shift) (ctx_nth Γ n)
  | nil, _ => None
  end.

Lemma ctx_nth_sound Γ : forall n d, ctx_nth Γ n = Some d -> in_ctx Γ n d.
Proof.
  induction Γ as [|d0 Γ IH]; intros [|n] d; cbn; try discriminate.
  - intros [=<-]; constructor.
  - destruct (ctx_nth Γ n) eqn:E; cbn; [|discriminate].
    intros [=<-]; constructor; now apply IH.
Qed.

Lemma ctx_nth_complete {Γ n d} : in_ctx Γ n d -> ctx_nth Γ n = Some d.
Proof. induction 1; cbn; [reflexivity|now rewrite IHin_ctx]. Qed.

Local Notation "'olet' x ':=' c 'in' f" := (match c with Some x => f | None => None end)
  (at level 200, x pattern, c at level 100, f at level 200).

(** The normaliser, following the six relations. *)
Fixpoint nfr_ty (k : nat) (Γ : context) (A : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k => olet A' := whr k A in nfr_tyr k Γ A'
  end
with nfr_tyr (k : nat) (Γ : context) (A : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k =>
    match A with
    | tProd g A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_ty k (Γ,,A0) B0 in Some (nProd g a b)
    | tSort _ => Some nU
    | tNat => Some nNat
    | tEmpty => Some nEmpty
    | tSig g A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_ty k (Γ,,A0) B0 in Some (nSig g a b)
    | tId A0 x y =>
        olet a := nfr_ty k Γ A0 in olet vx := nfr_tm k Γ A0 x in olet vy := nfr_tm k Γ A0 y in
        Some (nId a vx vy)
    | tSigW g A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_ty k (Γ,,A0) B0 in Some (nSigW g a b)
    | tList A0 => olet a := nfr_ty k Γ A0 in Some (nList a)
    | tProp => Some nProp
    | tPrf P => olet v := nfr_tm k Γ tProp P in Some (nPrf v)
    | _ => olet (T, v) := nfr_ne k Γ A in Some v
    end
  end
with nfr_ne (k : nat) (Γ : context) (m : term) {struct k} : option (term × nf) :=
  match k with
  | 0 => None
  | S k =>
    match m with
    | tRel n => olet T := ctx_nth Γ n in Some (T, nRel n)
    | tApp g f t =>
        olet (T, vf) := nfr_ner k Γ f in
        match T with
        | tProd g' A0 B0 =>
            if grade_eq_dec g g' then olet vt := nfr_tm k Γ A0 t in Some (B0[t..], nApp g vf vt)
            else None
        | _ => None
        end
    | tNatElim gp gq P hz hs n =>
        olet (T, vn) := nfr_ner k Γ n in
        match T with
        | tNat =>
            olet vP := nfr_ty k (Γ,,tNat) P in olet vz := nfr_tm k Γ P[tZero..] hz in
            olet vs := nfr_tm k Γ (elimSuccHypTy gp gq P) hs in
            Some (P[n..], nNatElim gp gq vP vz vs vn)
        | _ => None
        end
    | tEmptyElim P e =>
        olet (T, ve) := nfr_ner k Γ e in
        match T with
        | tEmpty => olet vP := nfr_ty k (Γ,,tEmpty) P in Some (P[e..], nEmptyElim vP ve)
        | _ => None
        end
    | tFst g p =>
        olet (T, vp) := nfr_ner k Γ p in
        match T with
        | tSig g' A0 _ => if grade_eq_dec g g' then Some (A0, nFst g vp) else None
        | _ => None
        end
    | tSnd g p =>
        olet (T, vp) := nfr_ner k Γ p in
        match T with
        | tSig g' _ B0 => if grade_eq_dec g g' then Some (B0[(tFst g p)..], nSnd g vp) else None
        | _ => None
        end
    | tIdElim A0 x P hr y e =>
        olet (T, ve) := nfr_ner k Γ e in
        match T with
        | tId _ _ _ =>
            olet vP := nfr_ty k (Γ,, A0,, tId A0⟨@wk1 Γ A0⟩ x⟨@wk1 Γ A0⟩ (tRel 0)) P in
            olet vr := nfr_tm k Γ P[tRefl A0 x .: x..] hr in
            Some (P[e .: y..], nIdElim vP vr ve)
        | _ => None
        end
    | tProdRec r g C n u =>
        olet (T, vn) := nfr_ner k Γ n in
        match T with
        | tSigW g' A0 B0 =>
            if grade_eq_dec g g' then
              olet vC := nfr_ty k (Γ,, tSigW g A0 B0) C in
              olet vu := nfr_tm k (Γ,, A0,, B0) (prodRecMotive g A0 B0 C) u in
              Some (C[n..], nProdRec r g vC vn vu)
            else None
        | _ => None
        end
    | tListElim gp gq gr A0 P hn hc n =>
        olet (T, vn) := nfr_ner k Γ n in
        match T with
        | tList _ =>
            olet vP := nfr_ty k (Γ,, tList A0) P in olet vhn := nfr_tm k Γ P[(tNil A0)..] hn in
            olet vhc := nfr_tm k Γ (elimConsHypTy gp gq gr A0 P) hc in
            Some (P[n..], nListElim gp gq gr vP vhn vhc vn)
        | _ => None
        end
    | tPAbsurd A0 _ => olet vA := nfr_ty k Γ A0 in Some (A0, nPAbsurd vA)
    | _ => None
    end
  end
with nfr_ner (k : nat) (Γ : context) (m : term) {struct k} : option (term × nf) :=
  match k with
  | 0 => None
  | S k => olet (T, v) := nfr_ne k Γ m in olet T' := whr k T in Some (T', v)
  end
with nfr_tm (k : nat) (Γ : context) (A t : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k => olet A' := whr k A in olet t' := whr k t in nfr_tmr k Γ A' t'
  end
with nfr_tmr (k : nat) (Γ : context) (A t : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k =>
    let ne := olet (T, v) := nfr_ne k Γ t in Some v in
    match A with
    | tSort _ =>
        match t with
        | tProd g A0 B0 => olet a := nfr_tm k Γ U A0 in olet b := nfr_tm k (Γ,,A0) U B0 in Some (nProd g a b)
        | tNat => Some nNat
        | tEmpty => Some nEmpty
        | tSig g A0 B0 => olet a := nfr_tm k Γ U A0 in olet b := nfr_tm k (Γ,,A0) U B0 in Some (nSig g a b)
        | tId A0 x y =>
            olet a := nfr_tm k Γ U A0 in olet vx := nfr_tm k Γ A0 x in olet vy := nfr_tm k Γ A0 y in
            Some (nId a vx vy)
        | tSigW g A0 B0 => olet a := nfr_tm k Γ U A0 in olet b := nfr_tm k (Γ,,A0) U B0 in Some (nSigW g a b)
        | tList A0 => olet a := nfr_tm k Γ U A0 in Some (nList a)
        | tPrf P => olet v := nfr_tm k Γ tProp P in Some (nPrf v)
        | _ => ne
        end
    | tNat =>
        match t with
        | tZero => Some nZero
        | tSucc u => olet v := nfr_tm k Γ tNat u in Some (nSucc v)
        | _ => ne
        end
    | tEmpty => ne
    | tProd g A0 B0 => olet v := nfr_tm k (Γ,,A0) B0 (tApp g t⟨↑⟩ (tRel 0)) in Some (nLam v)
    | tSig g A0 B0 =>
        olet va := nfr_tm k Γ A0 (tFst g t) in olet vb := nfr_tm k Γ B0[(tFst g t)..] (tSnd g t) in
        Some (nPair va vb)
    | tId _ _ _ =>
        match t with
        | tRefl _ _ => Some nRefl
        | _ => ne
        end
    | tSigW g A0 B0 =>
        match t with
        | tPairW g' _ _ a b =>
            if grade_eq_dec g g' then
              olet va := nfr_tm k Γ A0 a in olet vb := nfr_tm k Γ B0[a..] b in Some (nPairW va vb)
            else None
        | _ => ne
        end
    | tList A0 =>
        match t with
        | tNil _ => Some nNil
        | tCons _ hd tl => olet vh := nfr_tm k Γ A0 hd in olet vt := nfr_tm k Γ (tList A0) tl in Some (nCons vh vt)
        | _ => ne
        end
    | tProp =>
        match t with
        | tPall A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_tm k (Γ,,A0) tProp B0 in Some (nPall a b)
        | _ => ne
        end
    | tPrf _ => if whneb t then olet (T, v) := nfr_ne k Γ t in Some nProof else Some nProof
    | _ => if whneb A then ne else None
    end
  end.

Definition nf_fuel := nfr_tm.
Definition nf_ty_fuel := nfr_ty.

(** *** Soundness of the normaliser *)

Ltac nfr_dest h :=
  repeat (cbv beta iota zeta in h; match type of h with
  | (match ?c with _ => _ end) = Some _ =>
      tryif is_var c then destruct c else (let E := fresh "E" in destruct c eqn:E);
      try discriminate h
  | Some _ = Some _ => injection h; clear h; intros; subst
  end).

Ltac nfr_close Hty Htyr Hne Hner Htm Htmr :=
  repeat match goal with
  | E : whr _ _ = Some _ |- _ => apply whr_sound in E as [? ?]
  | E : ctx_nth _ _ = Some _ |- _ => apply ctx_nth_sound in E
  | E : whneb _ = true |- _ => apply whneb_sound in E
  | E : nfr_ty _ _ _ = Some _ |- _ => apply Hty in E
  | E : nfr_tyr _ _ _ = Some _ |- _ => apply Htyr in E
  | E : nfr_ne _ _ _ = Some _ |- _ => apply Hne in E
  | E : nfr_ner _ _ _ = Some _ |- _ => apply Hner in E
  | E : nfr_tm _ _ _ _ = Some _ |- _ => apply Htm in E
  | E : nfr_tmr _ _ _ ?t = Some _, w : whnf ?t |- _ => apply (Htmr _ _ _ _ w) in E
  | s : sort |- _ => destruct s
  end; subst.

Ltac pos_tac := first [constructor; assumption | constructor].

Lemma nfr_sound k :
  (forall Γ A v, nfr_ty k Γ A = Some v -> NfTy Γ A v) ×
  (forall Γ A v, nfr_tyr k Γ A = Some v -> NfTyRed Γ A v) ×
  (forall Γ m T v, nfr_ne k Γ m = Some (T, v) -> NfNe Γ T m v) ×
  (forall Γ m T v, nfr_ner k Γ m = Some (T, v) -> NfNeRed Γ T m v) ×
  (forall Γ A t v, nfr_tm k Γ A t = Some v -> NfTm Γ A t v) ×
  (forall Γ A t v, whnf t -> nfr_tmr k Γ A t = Some v -> NfTmRed Γ A t v).
Proof.
  induction k as [|k (Hty&Htyr&Hne&Hner&Htm&Htmr)].
  1: repeat split; intros; discriminate.
  repeat split.
  - intros Γ A v h; cbn [nfr_ty] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    econstructor; eassumption.
  - intros Γ A v h; cbn [nfr_tyr] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    all: first [solve [econstructor; eassumption]
      | eapply nfTyNeu; [eapply nf_ne_whne; eassumption|eassumption]].
  - intros Γ m T v h; cbn [nfr_ne] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    all: econstructor; eassumption.
  - intros Γ m T v h; cbn [nfr_ner] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    econstructor; eassumption.
  - intros Γ A t v h; cbn [nfr_tm] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    econstructor; eassumption.
  - intros Γ A t v w h; cbn [nfr_tmr] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    all: first
      [ solve [eapply nfTmPrf; [exact w|intros; eassumption]]
      | solve [eapply (nfTmPrf (T := U) (v := nU)); [exact w|];
          intros hn; apply whneb_complete in hn; congruence]
      | solve [econstructor; eassumption]
      | solve [eapply nfTmNeu; [eassumption|pos_tac]] ].
Qed.

Theorem nf_fuel_sound {k Γ A t v} : nf_fuel k Γ A t = Some v -> NfTm Γ A t v.
Proof. apply nfr_sound. Qed.

Theorem nf_ty_fuel_sound {k Γ A v} : nf_ty_fuel k Γ A = Some v -> NfTy Γ A v.
Proof. apply nfr_sound. Qed.

(** *** Completeness of the normaliser *)

Definition Fueled (P : nat -> Type) : Type := ∑ k, forall k', k <= k' -> P k'.

Lemma fuel_and {P Q} : Fueled P -> Fueled Q -> Fueled (fun k => P k × Q k).
Proof.
  intros [kp hp] [kq hq]; exists (max kp kq); intros k' hk; split; [apply hp|apply hq]; lia.
Qed.

Lemma fuel_S {P R : nat -> Type} : Fueled P -> (forall k, P k -> R (S k)) -> Fueled R.
Proof. intros [kp hp] h; exists (S kp); intros [|k'] hk; [lia|]; apply h, hp; lia. Qed.

Lemma fuel_one {R : nat -> Type} : (forall k, R (S k)) -> Fueled R.
Proof. intros h; exists 1; intros [|k'] hk; [lia|]; apply h. Qed.

Ltac fuel_rw :=
  repeat (first
    [ match goal with h : ?x = Some _ |- context [?x] => rewrite h end
    | match goal with h : ?x = true |- context [?x] => rewrite h end
    | match goal with h : ?x = false |- context [?x] => rewrite h end
    | match goal with |- context [grade_eq_dec ?g ?g] =>
        destruct (grade_eq_dec g g); [|congruence] end
    | progress cbv beta iota zeta ]).

Ltac fuel_red :=
  repeat match goal with
  | r : [?A ⤳* ?A'], h : NfTyRed _ ?A' _ |- _ =>
      assert (Fueled (fun k => whr k A = Some A')) by exact (whr_complete r (isType_whnf _ (nf_tyr_wh h)));
      clear r
  | r : [?A ⤳* ?A'], h : NfTmRed _ ?A' _ _ |- _ =>
      assert (Fueled (fun k => whr k A = Some A'))
        by exact (whr_complete r (isType_whnf _ (fst (nf_tmr_wh h))));
      clear r
  | r : [?t ⤳* ?t'], h : NfTmRed _ _ ?t' _ |- _ =>
      assert (Fueled (fun k => whr k t = Some t')) by exact (whr_complete r (snd (nf_tmr_wh h)));
      clear r
  | r : [?t ⤳* ?t'], w : whnf ?t' |- _ =>
      assert (Fueled (fun k => whr k t = Some t')) by exact (whr_complete r w); clear r
  end.

Ltac fuel_solve fn :=
  fuel_red;
  repeat match goal with h1 : Fueled ?P, h2 : Fueled ?Q |- _ =>
    let h := fresh "hf" in pose proof (fuel_and h1 h2) as h; clear h1 h2 end;
  first
    [ match goal with h : Fueled _ |- _ =>
        eapply (fuel_S h); clear h; intros ?k ?hk; prod_hyp_splitter end
    | eapply fuel_one; intros ?k ];
  cbn [fn]; fuel_rw; try reflexivity.

Lemma nfr_complete : NfIndConcl
  (fun Γ A v => Fueled (fun k => nfr_ty k Γ A = Some v))
  (fun Γ A v => Fueled (fun k => nfr_tyr k Γ A = Some v))
  (fun Γ T m v => Fueled (fun k => nfr_ne k Γ m = Some (T, v)))
  (fun Γ T m v => Fueled (fun k => nfr_ner k Γ m = Some (T, v)))
  (fun Γ A t v => Fueled (fun k => nfr_tm k Γ A t = Some v))
  (fun Γ A t v => Fueled (fun k => nfr_tmr k Γ A t = Some v)).
Proof.
  apply NfInd.
  (* NfTy *)
  - intros; fuel_solve nfr_ty.
  (* NfTyRed *)
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  - intros Γ M T v w h IH.
    eapply (fuel_S IH); intros k hk; clear IH.
    destruct w; cbn [nfr_tyr]; fuel_rw; reflexivity.
  - intros; fuel_solve nfr_tyr.
  - intros; fuel_solve nfr_tyr.
  (* NfNe *)
  - intros ? ? ? hin; eapply fuel_one; intros k; cbn [nfr_ne]; now rewrite (ctx_nth_complete hin).
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  - intros; fuel_solve nfr_ne.
  (* NfNeRed *)
  - intros; fuel_solve nfr_ner.
  (* NfTm *)
  - intros; fuel_solve nfr_tm.
  (* NfTmRed *)
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - (* neutral at a positive type *)
    intros Γ m T P v h IH pos.
    pose proof (nf_ne_whne h) as wm.
    eapply (fuel_S IH); intros k hk; clear IH.
    destruct pos as [s| | | | | | |P wP].
    1-7: destruct wm; cbn [nfr_tmr]; fuel_rw; try destruct s; reflexivity.
    pose proof (whneb_complete wP) as bP.
    destruct wP; destruct wm; cbn [nfr_tmr]; fuel_rw; reflexivity.
  - intros; fuel_solve nfr_tmr.
  - intros; fuel_solve nfr_tmr.
  - (* proofs *)
    intros Γ P t T v w h IH.
    destruct (whneb t) eqn:E.
    + destruct (IH (whneb_sound _ E)) as [k0 hk0].
      eapply (fuel_S (P := fun k => nfr_ne k Γ t = Some (T, v)) (k0; hk0)); intros k hk.
      cbn [nfr_tmr]; fuel_rw; reflexivity.
    + eapply fuel_one; intros k; cbn [nfr_tmr]; fuel_rw; reflexivity.
Qed.

Theorem nf_fuel_complete {Γ A t v} : NfTm Γ A t v ->
  ∑ k, forall k', k <= k' -> nf_fuel k' Γ A t = Some v.
Proof. intros h; destruct nfr_complete as (_&_&_&_&H&_); exact (H _ _ _ _ h). Qed.

Theorem nf_ty_fuel_complete {Γ A v} : NfTy Γ A v ->
  ∑ k, forall k', k <= k' -> nf_ty_fuel k' Γ A = Some v.
Proof. intros h; destruct nfr_complete as [H _]; exact (H _ _ _ h). Qed.

(** *** The normaliser on well-typed input *)

Section NfFuelTyped.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
    `{!ConvImplies de bn}.

  (** On every well-typed term (type) the normaliser succeeds once the fuel is large enough. *)
  Theorem nf_fuel_total {Γ A t} : [Γ |-[de] t : A] ->
    ∑ k v, forall k', k <= k' -> nf_fuel k' Γ A t = Some v.
  Proof.
    intros h; destruct (nf_tm_total h) as [v hv]; destruct (nf_fuel_complete hv) as [k hk].
    now exists k, v.
  Qed.

  Theorem nf_ty_fuel_total {Γ A} : [Γ |-[de] A] ->
    ∑ k v, forall k', k <= k' -> nf_ty_fuel k' Γ A = Some v.
  Proof.
    intros h; destruct (nf_ty_total h) as [v hv]; destruct (nf_ty_fuel_complete hv) as [k hk].
    now exists k, v.
  Qed.

  (** Conversion of two well-typed terms is decided by comparing the normaliser's outputs. *)
  Theorem nf_fuel_decides_conv {Γ A t u} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] ->
    ∑ k v w, [× nf_fuel k Γ A t = Some v, nf_fuel k Γ A u = Some w &
      ([Γ |-[de] t ≅ u : A] -> v = w) × (v = w -> [Γ |-[de] t ≅ u : A])].
  Proof.
    intros ht hu.
    destruct (nf_fuel_total ht) as (k1&v&h1); destruct (nf_fuel_total hu) as (k2&w&h2).
    assert (e1 : nf_fuel (max k1 k2) Γ A t = Some v) by (apply h1; lia).
    assert (e2 : nf_fuel (max k1 k2) Γ A u = Some w) by (apply h2; lia).
    exists (max k1 k2), v, w; split; [exact e1|exact e2|].
    eapply nf_tm_conv_iff; [exact ht|exact hu|exact (nf_fuel_sound e1)|exact (nf_fuel_sound e2)].
  Qed.

  Theorem nf_ty_fuel_decides_conv {Γ A B} : [Γ |-[de] A] -> [Γ |-[de] B] ->
    ∑ k v w, [× nf_ty_fuel k Γ A = Some v, nf_ty_fuel k Γ B = Some w &
      ([Γ |-[de] A ≅ B] -> v = w) × (v = w -> [Γ |-[de] A ≅ B])].
  Proof.
    intros hA hB.
    destruct (nf_ty_fuel_total hA) as (k1&v&h1); destruct (nf_ty_fuel_total hB) as (k2&w&h2).
    assert (e1 : nf_ty_fuel (max k1 k2) Γ A = Some v) by (apply h1; lia).
    assert (e2 : nf_ty_fuel (max k1 k2) Γ B = Some w) by (apply h2; lia).
    exists (max k1 k2), v, w; split; [exact e1|exact e2|].
    eapply nf_ty_conv_iff; [exact hA|exact hB|exact (nf_ty_fuel_sound e1)|exact (nf_ty_fuel_sound e2)].
  Qed.
End NfFuelTyped.
