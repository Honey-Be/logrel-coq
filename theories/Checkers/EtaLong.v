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
