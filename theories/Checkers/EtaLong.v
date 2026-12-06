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
