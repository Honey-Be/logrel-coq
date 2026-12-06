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
