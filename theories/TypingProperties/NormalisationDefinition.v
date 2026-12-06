(** * LogRel.TypingProperties.NormalisationDefinition: definition and basic properties of deep, typed normalisation. *)
From Stdlib Require Import CRelationClasses ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.

Record normalising (t : term) := {
  norm_val : term;
  norm_red : [ t ⤳* norm_val ];
  norm_whnf : whnf norm_val;
}.

(** ** Deep normalisation, based on a type to incorporate η laws *)

(** Deeply normalising terms (at a given type) *)
Inductive dnorm_tm : context -> term -> term -> Type :=
| termDeepRed {Γ t t' A A'} :
  [A ⤳* A'] ->
  [t ⤳* t'] ->
  dnf_tm Γ A' t' ->
  dnorm_tm Γ A t
(** Deep normal forms (whnf, recursively containing normalising subterms) *)
with dnf_tm : context -> term -> term -> Type :=
| termDeepPi {Γ gr A B} :
    dnorm_tm Γ U A ->
    dnorm_tm (Γ,,A) U B ->
    dnf_tm Γ U (tProd gr A B)
| termDeepNat {Γ} :
    dnf_tm Γ U tNat
| termDeepZero {Γ} :
    dnf_tm Γ tNat tZero
| termDeepSucc {Γ t} :
    dnorm_tm Γ tNat t ->
    dnf_tm Γ tNat (tSucc t)
| termDeepEmpty {Γ} :
    dnf_tm Γ U tEmpty
| termDeepFun {Γ gr f A B} :
    whnf f ->
    dnorm_tm (Γ,,A) B (eta_expand gr f) ->
    dnf_tm Γ (tProd gr A B) f
| termDeepSig {Γ gr A B} :
    dnorm_tm Γ U A ->
    dnorm_tm (Γ,,A) U B ->
    dnf_tm Γ U (tSig gr A B)
| termDeepPair {Γ gr p A B} :
  whnf p ->
  dnorm_tm Γ A (tFst gr p) ->
  dnorm_tm Γ B[(tFst gr p)..] (tSnd gr p) ->
  dnf_tm Γ (tSig gr A B) p
| termDeepId {Γ A x y} :
  dnorm_tm Γ U A ->
  dnorm_tm Γ A x ->
  dnorm_tm Γ A y ->
  dnf_tm Γ U (tId A x y)
(** Stage OB: the annotations of a Forded [tRefl] are not normalised, nor is its proof. *)
| termDeepRefl {Γ A A' x x' y y' p} :
  dnf_tm Γ (tId A' x' y') (tRefl A x y p)
| termDeepSigW {Γ gr A B} :
    dnorm_tm Γ U A ->
    dnorm_tm (Γ,,A) U B ->
    dnf_tm Γ U (tSigW gr A B)
(** As for [tRefl], the annotations of a weak pair are not normalised: algorithmic
    conversion ignores them. *)
| termDeepPairW {Γ gr A B A' B' a b} :
  dnorm_tm Γ A a ->
  dnorm_tm Γ B[a..] b ->
  dnf_tm Γ (tSigW gr A B) (tPairW gr A' B' a b)
| termDeepList {Γ A} :
    dnorm_tm Γ U A ->
    dnf_tm Γ U (tList A)
(** As for weak pairs, the annotations of [nil] and [cons] are not normalised. *)
| termDeepNil {Γ A A'} :
  dnf_tm Γ (tList A) (tNil A')
| termDeepCons {Γ A A' hd tl} :
  dnorm_tm Γ A hd ->
  dnorm_tm Γ (tList A) tl ->
  dnf_tm Γ (tList A) (tCons A' hd tl)
| termDeepNeu {Γ m T P} :
  isPosType P ->
  dneu Γ T m ->
  dnf_tm Γ P m
| termDeepPrfTy {Γ P} :
  dnorm_tm Γ tProp P ->
  dnf_tm Γ U (tPrf P)
| termDeepPall {Γ A B} :
  dnorm_ty Γ A ->
  dnorm_tm (Γ,,A) tProp B ->
  dnf_tm Γ tProp (tPall A B)
(** Proofs are irrelevant: they are normalised to a weak-head normal form, and a neutral proof is
    a deep neutral (canonical proof heads [tPlam], [tPapp] are not normalised further). *)
| termDeepPrf {Γ P t T} :
  whnf t ->
  (whne t -> dneu Γ T t) ->
  dnf_tm Γ (tPrf P) t
(** Deep neutrals (wh neutrals, with recursively normalising/neutral subterms).
    Note that the type is "inferred". *)    
with dneu : context -> term -> term -> Type :=
| neuDeepVar {Γ n decl} :
  in_ctx Γ n decl ->
  dneu Γ decl (tRel n)
| neuDeepApp {Γ gr n t A B} :
  dneu_red Γ (tProd gr A B) n ->
  dnorm_tm Γ A t ->
  dneu Γ B[t..] (tApp gr n t)
| neuDeepNatElim {Γ gp gq n P hz hs} :
  dneu_red Γ tNat n ->
  dnorm_ty (Γ,,tNat) P ->
  dnorm_tm Γ P[tZero..] hz ->
  dnorm_tm Γ (elimSuccHypTy gp gq P) hs ->
  dneu Γ P[n..] (tNatElim gp gq P hz hs n)
| neuDeepEmptyElim {Γ P n} :
  dneu_red Γ tEmpty n ->
  dnorm_ty (Γ,,tEmpty) P ->
  dneu Γ P[n..] (tEmptyElim P n)
| neuDeepFst {Γ gr n A B} :
  dneu_red Γ (tSig gr A B) n ->
  dneu Γ A (tFst gr n)
| neuDeepSnd {Γ gr n A B} :
  dneu_red Γ (tSig gr A B) n ->
  dneu Γ B[(tFst gr n)..] (tSnd gr n)
| neuDeepIdElim {Γ A A' x x' P hr y y' n} :
  dneu_red Γ (tId A' x' y') n ->
  dnorm_ty (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  dnorm_tm Γ P[(reflAt A x) .: x..] hr ->
  dneu Γ P[n .: y..] (tIdElim A x P hr y n)
| neuDeepProdRec {Γ r gr A B C n u} :
  dneu_red Γ (tSigW gr A B) n ->
  dnorm_ty (Γ,, tSigW gr A B) C ->
  dnorm_tm (Γ,, A,, B) (prodRecMotive gr A B C) u ->
  dneu Γ C[n..] (tProdRec r gr C n u)
| neuDeepListElim {Γ gp gq gr A A'' P hn hc n} :
  dneu_red Γ (tList A'') n ->
  dnorm_ty (Γ,, tList A) P ->
  dnorm_tm Γ P[(tNil A)..] hn ->
  dnorm_tm Γ (elimConsHypTy gp gq gr A P) hc ->
  dneu Γ P[n..] (tListElim gp gq gr A P hn hc n)
| neuDeepPAbsurd {Γ A e} :
  dnorm_ty Γ A ->
  dneu Γ A (tPAbsurd A e)
(** Stage OB: stuck equalities, one form per kind of neutral (see [whne_tEq] and following). Like
    the other annotations, those of canonical forms inside them are not normalised. *)
| neuDeepEq {Γ A a b} :
  dneu_red Γ U A ->
  dnorm_tm Γ A a ->
  dnorm_tm Γ A b ->
  dneu Γ tProp (tEq A a b)
| neuDeepEqNatL {Γ a b} :
  dneu_red Γ tNat a ->
  dnorm_tm Γ tNat b ->
  dneu Γ tProp (tEq tNat a b)
| neuDeepEqNatZeroR {Γ b} :
  dneu_red Γ tNat b ->
  dneu Γ tProp (tEq tNat tZero b)
| neuDeepEqNatSuccR {Γ m b} :
  dnorm_tm Γ tNat m ->
  dneu_red Γ tNat b ->
  dneu Γ tProp (tEq tNat (tSucc m) b)
| neuDeepEqListL {Γ A A' a b} :
  dnorm_ty Γ A ->
  dneu_red Γ (tList A') a ->
  dnorm_tm Γ (tList A) b ->
  dneu Γ tProp (tEq (tList A) a b)
| neuDeepEqListNilR {Γ A A' A0 b} :
  dnorm_ty Γ A ->
  dneu_red Γ (tList A') b ->
  dneu Γ tProp (tEq (tList A) (tNil A0) b)
| neuDeepEqListConsR {Γ A A' A0 h t b} :
  dnorm_ty Γ A ->
  dnorm_tm Γ A h ->
  dnorm_tm Γ (tList A) t ->
  dneu_red Γ (tList A') b ->
  dneu Γ tProp (tEq (tList A) (tCons A0 h t) b)
| neuDeepEqSigWL {Γ gr A B Ta a b} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,, A) B ->
  dneu_red Γ Ta a ->
  dnorm_tm Γ (tSigW gr A B) b ->
  dneu Γ tProp (tEq (tSigW gr A B) a b)
| neuDeepEqSigWR {Γ gr g0 A B Ta A0 B0 a1 a2 b} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,, A) B ->
  dnorm_tm Γ A a1 ->
  dnorm_tm Γ B[a1..] a2 ->
  dneu_red Γ Ta b ->
  dneu Γ tProp (tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b)
(** Stage OB: stuck equalities of types. *)
| neuDeepEqTyL {Γ A B} :
  dneu_red Γ U A ->
  dnorm_ty Γ B ->
  dneu Γ tProp (tEqTy A B)
| neuDeepEqTyR {Γ A B} :
  isHeadType A ->
  dnorm_ty Γ A ->
  dneu_red Γ U B ->
  dneu Γ tProp (tEqTy A B)
(** Stage OB: stuck casts.  The proof of the type equality is not normalised; the inferred type is
    the target type.  The type at which the neutral argument is normal is any type ([Ta]): the
    algorithm compares that argument at the type it infers for it. *)
| neuDeepCastL {Γ A B Ta e t} :
  whne (tCast A B e t) ->
  dneu_red Γ U A ->
  dnorm_ty Γ B ->
  dneu_red Γ Ta t ->
  dneu Γ B (tCast A B e t)
| neuDeepCastR {Γ A B e t} :
  isHeadType A ->
  dnorm_ty Γ A ->
  dneu_red Γ U B ->
  dnorm_tm Γ A t ->
  dneu Γ B (tCast A B e t)
| neuDeepCastHead {Γ A B e t} :
  isHeadType A ->
  isHeadType B ->
  head_eqb A B = false ->
  dnorm_ty Γ A ->
  dnorm_ty Γ B ->
  dnorm_tm Γ A t ->
  dneu Γ B (tCast A B e t)
| neuDeepCastSigW {Γ gr gr' A B C D Ta e t} :
  Nat.eqb gr gr' = true ->
  dnorm_ty Γ (tSigW gr A B) ->
  dnorm_ty Γ (tSigW gr' C D) ->
  dneu_red Γ Ta t ->
  dneu Γ (tSigW gr' C D) (tCast (tSigW gr A B) (tSigW gr' C D) e t)
| neuDeepCastList {Γ A C Ta e t} :
  dnorm_ty Γ (tList A) ->
  dnorm_ty Γ (tList C) ->
  dneu_red Γ Ta t ->
  dneu Γ (tList C) (tCast (tList A) (tList C) e t)
| neuDeepCastId {Γ A x y C u v Ta e t} :
  dnorm_ty Γ (tId A x y) ->
  dnorm_ty Γ (tId C u v) ->
  dneu_red Γ Ta t ->
  dneu Γ (tId C u v) (tCast (tId A x y) (tId C u v) e t)
(** Cast-Refl: a stuck cast between convertible types is compared through its argument.  The source
    type is normalised (the algorithm compares it with the target type), the target type is not. *)
| neuDeepCastRefl {Γ A B Ta e t} :
  whne (tCast A B e t) ->
  dnorm_ty Γ A ->
  dneu Γ Ta t ->
  dneu Γ B (tCast A B e t)

with dneu_red : context -> term -> term -> Type :=
| neuDeepRed {Γ n A A'} :
  dneu Γ A n ->
  [A ⤳* A'] ->
  whnf A' ->
  dneu_red Γ A' n

(** Deeply normalising types *)
with dnorm_ty : context -> term -> Type :=
| typeDeepNorm {Γ A A'} :
  [A ⤳* A'] ->
  dnf_ty Γ A' ->
  dnorm_ty Γ A
(** **** Conversion of types reduced to weak-head normal forms *)
with dnf_ty : context -> term -> Type :=
| typeDeepU {Γ} :
  dnf_ty Γ U
| typeDeepPi {Γ gr A B} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,,A) B ->
  dnf_ty Γ (tProd gr A B)
| typeDeepNat {Γ} :
  dnf_ty Γ tNat
| typeDeepEmpty {Γ} :
  dnf_ty Γ tEmpty
| typeDeepSig {Γ gr A B} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,,A) B ->
  dnf_ty Γ (tSig gr A B)
| typeDeepId {Γ A x y} :
  dnorm_ty Γ A ->
  dnorm_tm Γ A x ->
  dnorm_tm Γ A y ->
  dnf_ty Γ (tId A x y)
| typeDeepSigW {Γ gr A B} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,,A) B ->
  dnf_ty Γ (tSigW gr A B)
| typeDeepList {Γ A} :
  dnorm_ty Γ A ->
  dnf_ty Γ (tList A)
| typeDeepNeu {Γ m T} :
  dneu Γ T m ->
  dnf_ty Γ m
| typeDeepProp {Γ} :
  dnf_ty Γ tProp
| typeDeepPrf {Γ P} :
  dnorm_tm Γ tProp P ->
  dnf_ty Γ (tPrf P).

Section InductionScheme.

  Scheme 
    Minimality for dnorm_tm Sort Type with
    Minimality for dnf_tm   Sort Type with
    Minimality for dneu     Sort Type with
    Minimality for dneu_red Sort Type with
    Minimality for dnorm_ty Sort Type with
    Minimality for dnf_ty   Sort Type.

  Combined Scheme _DeepNormInduction from
      dnorm_tm_rect_nodep,
      dnf_tm_rect_nodep,
      dneu_rect_nodep,
      dneu_red_rect_nodep,
      dnorm_ty_rect_nodep,
      dnf_ty_rect_nodep.

  Let _DeepNormInductionType :=
    ltac:(let ind := fresh "ind" in
        pose (ind := _DeepNormInduction);
        refold ;
        let ind_ty := type of ind in
        exact ind_ty).

  Let DeepNormInductionType :=
    ltac: (let ind := eval cbv delta [_DeepNormInductionType] zeta
      in _DeepNormInductionType in
      let ind' := polymorphise ind in
    exact ind').

  Lemma DeepNormInduction : DeepNormInductionType.
  Proof.
    intros PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy **.
    pose proof (_DeepNormInduction PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy) as H.
    destruct H as (?&?&?&?&?&?).
    all: try (assumption ; fail).
    repeat (split;[assumption|]); assumption.
  Qed.

  Definition DeepNormInductionConcl :=
    ltac:(
      let t := eval cbv delta [DeepNormInductionType] beta in DeepNormInductionType in
      let t' := remove_steps t in
      exact t').

End InductionScheme.

Lemma dnf_whnf :
  DeepNormInductionConcl
  (fun (Γ : context) (A t : term) => True)
  (fun (Γ : context) (A t : term) => isType A × whnf t)
  (fun (Γ : context) (A t : term) => whne t)
  (fun (Γ : context) (A t : term) => whnf A × whne t)
  (fun (Γ : context) (A : term) => True)
  (fun (Γ : context) (A : term) => isType A).
Proof.
  apply DeepNormInduction.
  all: intros ; prod_splitter ; prod_hyp_splitter ;
    try solve [eauto using isPosType_isType, isFun_whnf, isPair_whnf | econstructor ; eauto].
Qed.

Lemma dnf_ren :
  DeepNormInductionConcl
  (fun (Γ : context) (A t : term) => forall Δ (ρ : Δ ≤ Γ), dnorm_tm Δ A⟨ρ⟩ t⟨ρ⟩)
  (fun (Γ : context) (A t : term) => forall Δ (ρ : Δ ≤ Γ), dnf_tm Δ A⟨ρ⟩ t⟨ρ⟩)
  (fun (Γ : context) (A t : term) => forall Δ (ρ : Δ ≤ Γ), dneu Δ A⟨ρ⟩ t⟨ρ⟩)
  (fun (Γ : context) (A t : term) => forall Δ (ρ : Δ ≤ Γ), dneu_red Δ A⟨ρ⟩ t⟨ρ⟩)
  (fun (Γ : context) (A : term) => forall Δ (ρ : Δ ≤ Γ), dnorm_ty Δ A⟨ρ⟩)
  (fun (Γ : context) (A : term) => forall Δ (ρ : Δ ≤ Γ), dnf_ty Δ A⟨ρ⟩).
Proof.
  apply DeepNormInduction.
  all: try (intros ; solve [now econstructor ; eauto using credalg_wk]).
  all: try solve [econstructor ; eauto ; cbn ; now erewrite <- !wk_up_ren_on].
  all: try solve [intros; cbn; econstructor; now apply whnf_ren].
  all: try solve [intros * ? ? IH Δ ρ; cbn; econstructor; [now apply whnf_ren|];
    intros ?%whne_ren; now eapply IH].
  - intros * ?? IH **.
    econstructor.
    1: now apply whnf_ren.
    epose proof (IH _ (wk_up _ _)) as IH' ; cbn in IH'.
    assert (forall t, t⟨ρ⟩⟨↑⟩ = t⟨↑⟩⟨up_ren ρ⟩) as ->
      by (now asimpl).
    now rewrite wk_up_ren_on in IH'.
  - econstructor ; eauto.
    1: now apply whnf_ren.
    erewrite <- wk_up_ren_on, wk_fst, <- subst_ren_wk_up; eauto.
  - intros * ? IHa ? IHb **; cbn.
    econstructor; [now eapply IHa|].
    erewrite <- wk_up_ren_on, <- subst_ren_wk_up; now eapply IHb.
  - econstructor ; eauto.
    now apply isPosType_ren.
  - intros.
    econstructor.
    now eapply in_ctx_wk.
  - intros.
    erewrite subst_ren_wk_up.
    econstructor ; eauto.
    now rewrite wk_prod.
  - intros.
    erewrite subst_ren_wk_up.
    econstructor ; eauto.
    + now erewrite <- wk_up_ren_on.
    + now erewrite <- (wk_up_ren_on _ _ _ tNat), <- (subst_ren_wk_up (n := tZero) ρ).
    + now erewrite <- wk_up_ren_on, wk_elimSuccHypTy.
  - intros.
    erewrite subst_ren_wk_up.
    econstructor ; eauto.
  - intros.
    erewrite subst_ren_wk_up.
    econstructor ; eauto.
    now rewrite wk_sig.
  - intros * ?? ? IHP ? IHr **.
    erewrite <- !wk_idElim, subst_ren_wk_up2.
    econstructor ; eauto.
    + now erewrite !wk_up_wk1.
    + now rewrite <- wk_reflAt, <- subst_ren_wk_up2.
  - intros * ? IHn ? IHC ? IHu **.
    erewrite subst_ren_wk_up.
    eapply (neuDeepProdRec (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
    + rewrite wk_sigW; now eapply IHn.
    + rewrite wk_sigW; now eapply (IHC _ (wk_up (tSigW gr A B) ρ)).
    + rewrite <- wk_prodRecMotive; now eapply IHu.
  - intros * ? IHn ? IHP ? IHhn ? IHhc **.
    erewrite subst_ren_wk_up.
    econstructor.
    + now eapply IHn.
    + now eapply (IHP _ (wk_up (tList A) ρ)).
    + replace (P⟨upRen_term_term ρ⟩[(tNil A⟨ρ⟩)..]) with (P[(tNil A)..]⟨ρ⟩) by (now bsimpl). now eapply IHhn.
    + rewrite <- (wk_up_ren_on _ _ ρ (tList A) P), <- wk_elimConsHypTy. now eapply IHhc.
  (* Stage OB *)
  - intros * ? IHA ? IHB ? IHa1 ? IHa2 ? IHb Δ ρ; cbn.
    eapply neuDeepEqSigWR.
    + now eapply IHA.
    + now eapply (IHB _ (wk_up A ρ)).
    + now eapply IHa1.
    + refine (eq_rect _ (fun T => dnorm_tm Δ T a2⟨ρ⟩) (IHa2 Δ ρ) _ _).
      now bsimpl.
    + now eapply IHb.
  - intros * hA ? IHA ? IHB Δ ρ; cbn; eapply neuDeepEqTyR.
    + exact (wk_isHeadType ρ _ hA).
    + now eapply IHA.
    + now eapply IHB.
  - intros * hne ? IHA ? IHB ? IHt Δ ρ; cbn; eapply neuDeepCastL.
    + exact (wk_whne ρ _ hne).
    + now eapply IHA.
    + now eapply IHB.
    + now eapply IHt.
  - intros * hA ? IHA ? IHB ? IHt Δ ρ; cbn; eapply neuDeepCastR.
    + exact (wk_isHeadType ρ _ hA).
    + now eapply IHA.
    + now eapply IHB.
    + now eapply IHt.
  - intros * hA hB hAB ? IHA ? IHB ? IHt Δ ρ; cbn; eapply neuDeepCastHead.
    + exact (wk_isHeadType ρ _ hA).
    + exact (wk_isHeadType ρ _ hB).
    + change (head_eqb A⟨wk_to_ren ρ.(wk)⟩ B⟨wk_to_ren ρ.(wk)⟩ = false).
      now rewrite head_eqb_ren.
    + now eapply IHA.
    + now eapply IHB.
    + now eapply IHt.
  - intros * hne ? IHA ? IHt Δ ρ; cbn; eapply neuDeepCastRefl.
    + exact (wk_whne ρ _ hne).
    + now eapply IHA.
    + now eapply IHt.
  - econstructor ; eauto using credalg_wk.
    now apply whnf_ren.
    Unshelve.
    all: assumption.
Qed.

Lemma dnf_det :
  DeepNormInductionConcl
    (fun (Γ : context) (A t : term) => True)
    (fun (Γ : context) (A t : term) => True)
    (fun (Γ : context) (A t : term) => forall T, dneu Γ T t -> T = A)
    (fun (Γ : context) (A t : term) => forall T, dneu_red Γ T t -> T = A)
    (fun (Γ : context) (A : term) => True)
    (fun (Γ : context) (A : term) => True).
Proof.
  apply DeepNormInduction.
  all: try easy.
  all: intros until T ; intros HT.
  all: inversion HT ; subst ; eauto using in_ctx_inj.
  all: match goal with | H : forall _ : _, _ -> _ = _, H' : _ |- _ => apply H in H' end.
  1-3: congruence.
  subst ; now eapply whred_det.
Qed.