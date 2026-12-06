(** * LogRel.TypedConvProperties: properties of typed algorithmic conversion. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationDefinition.
From LogRel.Algorithmic Require Import Bundled.

Import DeclarativeTypingProperties AlgorithmicTypedConvData BundledTypingData.

(** ** Stability by weakening *)

Section ConvWk.
  Import AlgorithmicTypedConvData.
  
  Let PTyEq (Γ : context) (A B : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[al] A⟨ρ⟩ ≅ B⟨ρ⟩].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ (ρ : Δ ≤ Γ),
      [Δ |-[al] A⟨ρ⟩ ≅h B⟨ρ⟩].
  Let PNeEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[al] t⟨ρ⟩ ~ u⟨ρ⟩ ▹ A⟨ρ⟩].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[al] t⟨ρ⟩ ~h u⟨ρ⟩ ▹ A⟨ρ⟩].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[al] t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ),
      [Δ |-[al] t⟨ρ⟩ ≅h u⟨ρ⟩ : A⟨ρ⟩].

  Theorem algo_conv_wk :
    AlgoConvInductionConcl PTyEq PTyRedEq
      PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    - intros.
      econstructor.
      all: eauto using credalg_wk.
    - intros * ? ? ? IHB ? *.
      cbn.
      econstructor.
      1: now eauto.
      now eapply IHB with(ρ := wk_up _ ρ).
    - econstructor.
    - intros.
      now econstructor.
    - intros.
      now econstructor.
    - intros * ??? IHB ? *; do 2 rewrite <- wk_sig.
      econstructor.
      1: eauto.
      now eapply IHB.
    - intros; now econstructor.
    - intros * ??? IHB ? *; do 2 rewrite <- wk_sigW.
      econstructor.
      1: eauto.
      now eapply IHB.
    - intros * ? IHA *; cbn.
      econstructor. now eapply IHA.
    - intros.
      econstructor.
      3: easy.
      all: now apply whne_ren.
    - intros; cbn; now econstructor.
    - intros * ? IHP *; cbn; econstructor; now eapply IHP.
    - intros * ? ? ?.
      eapply convne_meta_conv.
      1: econstructor ; eauto using in_ctx_wk.
      all: reflexivity.
    - intros * ? IHm ? IHt ? ?.
      cbn in *.
      eapply convne_meta_conv ; [econstructor|..] ; refold.
      + eauto.
      + eauto.
      + now asimpl.
      + reflexivity.
    - intros * ? IHn ? IHP ? IHz ? IHs *.
      cbn.
      eapply convne_meta_conv ; [econstructor|..] ; refold.
      + eauto.
      + now eapply (IHP _ (wk_up tNat ρ)).
      + eapply convtm_meta_conv.
        * eapply IHz.
        * now bsimpl.
        * reflexivity.
      + eapply convtm_meta_conv.
        * eapply IHs.
        * unfold elimSuccHypTy.
          now bsimpl.
        * reflexivity.
      + now bsimpl.
      + now bsimpl.
    - intros * ? IHe ? IHP *.
      cbn.
      eapply convne_meta_conv ; [econstructor|..] ; refold.
      + eauto.
      + now eapply (IHP _ (wk_up tEmpty ρ)).
      + now bsimpl.
      + now bsimpl.
    - intros * ? IH *; cbn.
      econstructor; now eapply IH.
    - intros ???? A? ? IH *; cbn.
      rewrite (subst_ren_wk_up (A:=A)).
      econstructor; now eapply IH.
    - intros * ? IHe ? IHp **; erewrite <-2!wk_idElim, subst_ren_wk_up2.
      econstructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHp; constructor; tea.
      + rewrite <- wk_reflAt, <- subst_ren_wk_up2; eauto.
    - intros * ? IHn ? IHC ? IHu *.
      cbn.
      eapply convne_meta_conv ; [eapply (neuProdRecCong (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩))|..] ; refold.
      + rewrite wk_sigW; now eapply IHn.
      + rewrite wk_sigW; now eapply (IHC _ (wk_up (tSigW gr A B) ρ)).
      + eapply convtm_meta_conv.
        1: now eapply (IHu _ (wk_up B (wk_up A ρ))).
        2: reflexivity.
        now rewrite wk_prodRecMotive.
      + now bsimpl.
      + reflexivity.
    - intros * ? IHn ? IHP ? IHhn ? IHhc *.
      cbn.
      eapply convne_meta_conv ; [econstructor|..] ; refold.
      + now eapply IHn.
      + now eapply (IHP _ (wk_up (tList A) ρ)).
      + eapply convtm_meta_conv.
        * eapply IHhn.
        * now bsimpl.
        * reflexivity.
      + eapply convtm_meta_conv.
        * eapply IHhc.
        * now rewrite wk_elimConsHypTy, wk_up_ren_on.
        * reflexivity.
      + now bsimpl.
      + reflexivity.
    - intros * ? IHA *; cbn; econstructor; now eapply IHA.
    (* Stage OB: stuck equalities and casts. *)
    - intros * ?? ? IHA ? IHa ? IHb *; cbn.
      eapply neuEqCongAlg; [now apply whne_ren|now apply whne_ren|now eapply IHA|now eapply IHa|now eapply IHb].
    - intros * ? IHa ? IHb *; cbn.
      eapply neuEqNatLAlg; [now eapply IHa|now eapply IHb].
    - intros * ? IHb *; cbn.
      eapply neuEqNatZeroRAlg; now eapply IHb.
    - intros * ? IHm ? IHb *; cbn.
      eapply neuEqNatSuccRAlg; [now eapply IHm|now eapply IHb].
    - intros * ? IHA ? IHa ? IHb *; cbn.
      eapply neuEqListLAlg; [now eapply IHA|now eapply IHa|now eapply IHb].
    - intros * ? IHA ? IHb *; cbn.
      eapply neuEqListNilRAlg; [now eapply IHA|now eapply IHb].
    - intros * ? IHA ? IHh ? IHt ? IHb *; cbn.
      eapply neuEqListConsRAlg; [now eapply IHA|now eapply IHh|now eapply IHt|now eapply IHb].
    - intros * ? IHA ? IHB ? IHa ? IHb *; cbn.
      eapply neuEqSigWLAlg; [now eapply IHA|now eapply (IHB _ (wk_up A ρ))|now eapply IHa|now eapply IHb].
    - intros * ? IHA ? IHB ? IHa1 ? IHa2 ? IHb *; cbn.
      eapply neuEqSigWRAlg; [now eapply IHA|now eapply (IHB _ (wk_up A ρ))|now eapply IHa1| |now eapply IHb].
      eapply convtm_meta_conv; [eapply IHa2|now bsimpl|reflexivity].
    - intros * ?? ? IHA ? IHB *; cbn.
      eapply neuEqTyLAlg; [now apply whne_ren|now apply whne_ren|now eapply IHA|now eapply IHB].
    - intros * ?? ? IHA ?? ? IHB *; cbn.
      eapply neuEqTyRAlg; [now apply isHeadType_ren|now apply isHeadType_ren|now eapply IHA
        |now apply whne_ren|now apply whne_ren|now eapply IHB].
    - intros * w w' ?? ? IHA ? IHB ? IHt *.
      apply (whne_ren_fwd ρ) in w, w'; cbn in *.
      eapply neuCastLAlg; [exact w|exact w'|now apply whne_ren|now apply whne_ren
        |now eapply IHA|now eapply IHB|now eapply IHt].
    - intros * ?? ? IHA ?? ? IHB ? IHt *; cbn.
      eapply neuCastRAlg; [now apply isHeadType_ren|now apply isHeadType_ren|now eapply IHA
        |now apply whne_ren|now apply whne_ren|now eapply IHB|now eapply IHt].
    - intros * ?? ? ?? ? ? IHA ? IHB ? IHt *; cbn.
      eapply neuCastHeadAlg; [now apply isHeadType_ren|now apply isHeadType_ren|(etransitivity; [apply head_eqb_ren|eassumption])
        |now apply isHeadType_ren|now apply isHeadType_ren|(etransitivity; [apply head_eqb_ren|eassumption])
        |now eapply IHA|now eapply IHB|now eapply IHt].
    - intros * ? IHA ? IHC ? IHt *; cbn.
      eapply neuCastSigWAlg; [now eapply IHA|now eapply IHC|now eapply IHt].
    - intros * ? IHA ? IHC ? IHt *; cbn.
      eapply neuCastListAlg; [now eapply IHA|now eapply IHC|now eapply IHt].
    - intros * ? IHA ? IHC ? IHt *; cbn.
      eapply neuCastIdAlg; [now eapply IHA|now eapply IHC|now eapply IHt].
    - intros * w ? IHAB ? IHt *.
      apply (whne_ren_fwd ρ) in w; cbn in *.
      eapply neuCastReflLAlg; [exact w|now eapply IHAB|now eapply IHt].
    - intros * w ? IHAB ? IHt *.
      apply (whne_ren_fwd ρ) in w; cbn in *.
      eapply neuCastReflRAlg; [exact w|now eapply IHAB|now eapply IHt].
    - intros.
      econstructor.
      + eauto.
      + eauto using credalg_wk.
      + gen_typing. 
    - intros.
      econstructor.
      1-3: eauto using credalg_wk.
      now eauto.
    - intros * ? ? ? IHB ? ?.
      cbn.
      econstructor.
      1: now eauto.
      now eapply IHB with(ρ := wk_up _ ρ).
    - now econstructor.
    - now econstructor.
    - now econstructor.
    - now econstructor.
    - intros * ? ? ? IH ? ?.
      cbn.
      econstructor.
      1-2: gen_typing.
      specialize IH with(ρ := wk_up _ ρ).
      cbn in *.
      assert (eq: forall t, t⟨ρ⟩⟨↑⟩ = t⟨↑⟩⟨up_ren ρ⟩) by now asimpl.
      do 2 rewrite eq.
      apply IH.
    - intros * ??? IHB *. 
      do 2 rewrite <- wk_sig.
      econstructor.
      1: now eauto.
      now eapply IHB.
    - intros * ??? IHfst ? IHsnd *.
      rewrite <- wk_sig.
      econstructor.
      1,2: gen_typing.
      1: eauto.
      rewrite wk_fst, <- subst_ren_wk_up; eauto.
    - intros; econstructor; eauto.
    - intros; econstructor; eauto.
    - intros * ??? IHB *.
      do 2 rewrite <- wk_sigW.
      econstructor.
      1: now eauto.
      now eapply IHB.
    - intros * ? IHa ? IHb *.
      rewrite <- wk_sigW, <- 2!wk_pairW.
      econstructor.
      1: now eapply IHa.
      rewrite <- subst_ren_wk_up; now eapply IHb.
    - intros * ? IHA *; cbn.
      econstructor. now eapply IHA.
    - intros; cbn; now econstructor.
    - intros * ? IHh ? IHt *; cbn.
      econstructor; [now eapply IHh|now eapply IHt].
    - intros.
      econstructor.
      + eauto.
      + now eapply isPosType_ren.
    - intros * ? IHP *; cbn; econstructor; now eapply IHP.
    - intros * ? IHA ? IHB *; cbn; econstructor; [now eapply IHA| now eapply IHB with (ρ := wk_up _ ρ)].
    - intros * ?? ? IHt ? IHu *; cbn; eapply termPrfIrrAlg.
      1,2: now eapply whnf_ren.
      + intros ?%whne_ren; now eapply IHt.
      + intros ?%whne_ren; now eapply IHu.
  Qed.

  Corollary algo_conv_shift : AlgoConvInductionConcl
      (fun (Γ : context) (A B : term) => forall T, [Γ,, T |-[al] A⟨↑⟩ ≅ B⟨↑⟩])
      (fun (Γ : context) (A B : term) => forall T, [Γ,, T |-[al] A⟨↑⟩ ≅h B⟨↑⟩])
      (fun (Γ : context) (A m n : term) => forall T, [Γ,, T |-[al] m⟨↑⟩ ~ n⟨↑⟩ ▹ A⟨↑⟩])
      (fun (Γ : context) (A m n : term) => forall T, [Γ,, T |-[al] m⟨↑⟩ ~h n⟨↑⟩ ▹ A⟨↑⟩])
      (fun (Γ : context) (A t u : term) => forall T, [Γ,, T |-[al] t⟨↑⟩ ≅ u⟨↑⟩ : A⟨↑⟩])
      (fun (Γ : context) (A t u : term) => forall T, [Γ,, T |-[al] t⟨↑⟩ ≅h u⟨↑⟩ : A⟨↑⟩]).
  Proof.
    red.
    repeat match goal with |- _ × _ => split end.
    all: intros Γ * Hty T.
    all: eapply algo_conv_wk in Hty.
    all: specialize (Hty _ (@wk1 Γ T)).
    all: repeat rewrite <- (extRen_term _ _ (@wk1_ren Γ T)) ; refold.
    all: now eapply Hty.
  Qed.

End ConvWk.


(** ** Relation to weak-head normal forms *)

(** We show that the predicates that should apply only to weak-head normal forms/neutrals
indeed imply that the relevant arguments are such weak-head normal forms/neutrals. *)
Section AlgoConvWh.

  Let PTyEq (Γ : context) (A B : term) := True.
  Let PTyRedEq (Γ : context) (A B : term) := 
    isType A × isType B.
  Let PNeEq (Γ : context) (A t u : term) := 
    whne t × whne u.
  Let PNeRedEq (Γ : context) (A t u : term) :=
    [× whne t, whne u & whnf A].
  Let PTmEq (Γ : context) (A t u : term) := True.
  Let PTmRedEq (Γ : context) (A t u : term) := 
    [× whnf t, whnf u & isType A].

  Theorem algo_conv_wh :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq; cbn.
    apply AlgoConvInduction.
    all: intros ; prod_splitter ; prod_hyp_splitter.
    all: try solve [now constructor].
    all: try solve [eapply whne_tCastSigW; [apply PeanoNat.Nat.eqb_refl|eassumption]].
    all: gen_typing.
  Qed.
End AlgoConvWh.

(** ** Determinism: there is at most one inferred type *)

Section AlgoConvDet.

Import AlgorithmicTypedConvData.

Let PTyEq (Γ : context) (A B : term) := True.
Let PTyRedEq (Γ : context) (A B : term) := True.
Let PNeEq (Γ : context) (A t u : term) := 
  forall A' u', [Γ |-[al] t ~ u' ▹ A'] -> A' = A.
Let PNeRedEq (Γ : context) (A t u : term) :=
  forall A' u', [Γ |-[al] t ~h u' ▹ A'] -> A' = A.
Let PTmEq (Γ : context) (A t u : term) := True.
Let PTmRedEq (Γ : context) (A t u : term) := True.

(** Stage OB: Cast-Refl on the right ([neuCastReflRAlg]) keeps the left term and compares it with
    the argument of the cast, a subterm of the right term.  Determinism of the output type is
    therefore shown, in each case, by well-founded induction on the right term. *)
Lemma algo_neu_det_wf Γ t A :
  (forall A' u', [Γ |-[al] t ~ u' ▹ A'] ->
    (forall A'' u'', term_subterm u'' u' -> [Γ |-[al] t ~ u'' ▹ A''] -> A'' = A) -> A' = A) ->
  forall A' u', [Γ |-[al] t ~ u' ▹ A'] -> A' = A.
Proof.
  intros H A' u'; revert A'.
  pattern u'; apply (well_founded_induction_type well_founded_term_subterm); clear u'.
  intros u' IH A' Hc.
  eapply H; [exact Hc|].
  intros A'' u'' hsub Hc'; exact (IH u'' hsub A'' Hc').
Qed.

#[local] Ltac det_reflR IHsub :=
  eapply IHsub; [|eassumption]; eauto with subterm_relation.

#[local] Ltac det_prep :=
  intros *;
  repeat lazymatch goal with
  | |- forall (_ : term) (_ : term), _ -> @eq term _ _ => fail
  | |- forall _, _ => intro
  end;
  apply algo_neu_det_wf; intros ?? Hconv IHsub; inversion Hconv; subst; clear Hconv; refold.

Theorem algo_conv_det :
  AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
Proof.
  subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq; cbn.
  apply AlgoConvInduction.
  all: try easy.
  - intros * ?; apply algo_neu_det_wf; intros ?? Hconv IHsub.
    inversion Hconv ; subst ; clear Hconv.
    all: try solve [det_reflR IHsub].
    now eapply in_ctx_inj.
  - intros * ? IH ? ?; apply algo_neu_det_wf; intros ?? Hconv IHsub.
    inversion Hconv ; subst ; clear Hconv ; refold.
    all: try solve [det_reflR IHsub].
    match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => apply IH in H; now inversion H end.
  - intros * ? IH ??????; apply algo_neu_det_wf; intros ?? Hconv IHsub.
    inversion Hconv ; subst ; clear Hconv ; refold.
    all: try solve [det_reflR IHsub].
    now reflexivity.
  - intros * ? IH ??; apply algo_neu_det_wf; intros ?? Hconv IHsub.
    inversion Hconv ; subst ; clear Hconv ; refold.
    all: try solve [det_reflR IHsub].
    now reflexivity.
  - intros * ? IH; apply algo_neu_det_wf; intros ?? Hconv IHsub.
    inversion Hconv; subst; clear Hconv; refold.
    all: try solve [det_reflR IHsub].
    match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => apply IH in H; now inversion H end.
  - intros * ? IH; apply algo_neu_det_wf; intros ?? Hconv IHsub.
    inversion Hconv; subst; clear Hconv; refold.
    all: try solve [det_reflR IHsub].
    match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => apply IH in H; now inversion H end.
  (* J, prodRec, listElim, PAbsurd, and the stuck equalities and casts of stage OB: the output type
     is read off the left term. *)
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  - det_prep. all: first [reflexivity | det_reflR IHsub].
  (* Cast-Refl on the right: the left term and the output type are those of the premise. *)
  all: try solve [intros * ? ? ? ? IH; exact IH].
  - intros * ? IH ???? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    eapply IH in H2 as ->.
    now eapply whred_det.
Qed.

End AlgoConvDet.

(** ** Stability of algorithmic conversion by type/term expansion *)

  Lemma algo_conv_ty_expand Γ A A' B B':
    [A ⤳* A'] -> [B ⤳* B'] -> [Γ |-[al] A' ≅ B'] -> [Γ |-[al] A ≅ B].
  Proof.
    intros ?? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    econstructor ; [..|eassumption].
    all: now etransitivity.
  Qed.

  Lemma algo_conv_tm_expand Γ A A' t t' u u':
    [A ⤳* A'] -> [t ⤳* t'] -> [u ⤳* u'] -> [Γ |-[al] t' ≅ u' : A'] -> [Γ |-[al] t ≅ u : A].
  Proof.
    intros ??? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    econstructor ; [..|eassumption].
    all: now etransitivity.
  Qed.

(** Algorithmic conversion implies normalisation *)
Section AlgoConvNorm.
  
  Let PTyEq (Γ : context) (A B : term) := dnorm_ty Γ A.
  Let PTyRedEq (Γ : context) (A B : term) := dnf_ty Γ A.
  Let PNeEq (Γ : context) (A t u : term) := dneu Γ A t.
  Let PNeRedEq (Γ : context) (A t u : term) := dneu_red Γ A t.
  Let PTmEq (Γ : context) (A t u : term) := dnorm_tm Γ A t.
  Let PTmRedEq (Γ : context) (A t u : term) := dnf_tm Γ A t.

  Lemma algo_conv_dnorm :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction ; cbn.
    all: intros.
    all: try solve [now eapply termDeepPrf].
    all: try solve [now econstructor].
    (* Stage OB: the stuck equalities and casts whose deep normal form is not the first to apply. *)
    all: try assumption.
    all: first
      [ solve [eapply neuDeepEqNatL; eauto] | solve [eapply neuDeepEqNatZeroR; eauto]
      | solve [eapply neuDeepEqNatSuccR; eauto] | solve [eapply neuDeepEqListL; eauto]
      | solve [eapply neuDeepEqListNilR; eauto] | solve [eapply neuDeepEqListConsR; eauto]
      | solve [eapply neuDeepEqSigWL; eauto] | solve [eapply neuDeepEqSigWR; eauto]
      | solve [eapply neuDeepEqTyR; eauto] | solve [eapply neuDeepCastR; eauto]
      | solve [eapply neuDeepCastHead; eauto]
      | solve [eapply neuDeepCastSigW; eauto using PeanoNat.Nat.eqb_refl]
      | solve [eapply neuDeepCastList; eauto] | solve [eapply neuDeepCastId; eauto]
      | solve [eapply neuDeepCastRefl; eauto] ].
  Qed.

End AlgoConvNorm.

(** From this, we deduce that completeness of algorithmic typing wrt. declarative typing
  implies normalisation, through reflexivity of declarative typing. We can combine this later
  with the consequence of the logical relation to obtain deep normalisation. *)

Section CompleteNormalisation.
  Import BundledIntermediateData.

  #[refine]Instance CompleteAlgoNormalisation
    `{! ConvImplies de al} :
    DeepNormalisation de := {}.
  Proof.
    - intros * Hty.
      eapply algo_conv_dnorm.
      now eapply TermRefl, tm_conv_compl in Hty.
    - intros * Hty.
      eapply algo_conv_dnorm.
      now eapply TypeRefl, ty_conv_compl in Hty.
  Qed.

End CompleteNormalisation.

(** ** Stability of algorithmic conversion by context and type change *)

(** If the input context and input type (when there is one) are changed to convertible
ones, algorithmic conversion still holds, possibly with a different output type
(when there is one). *)

Section AlgoConvConv.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq' (Γ : context) (A B : term) := forall Γ',
    [|-[de] Γ' ≅ Γ] ->
    [Γ' |-[al] A ≅ B].
  Let PTyRedEq' (Γ : context) (A B : term) := forall Γ',
    [|-[de] Γ' ≅ Γ] ->
    [Γ' |-[al] A ≅h B].
  Let PNeEq' (Γ : context) (A t u : term) := forall Γ',
    [|-[de] Γ' ≅ Γ] ->
    ∑ A', [Γ' |-[al] t ~ u ▹ A'] × [Γ' |-[de] A' ≅ A].
  Let PNeRedEq' (Γ : context) (A t u : term) := forall Γ',
    [|-[de] Γ' ≅ Γ] ->
    ∑ A', [× [Γ' |-[al] t ~h u ▹ A'], isType A' & [Γ' |-[de] A' ≅ A]].
  Let PTmEq' (Γ : context) (A t u : term) := forall Γ' A',
    [|-[de] Γ' ≅ Γ] -> [Γ' |-[de] A ≅ A'] ->
    [Γ' |-[al] t ≅ u : A'].
  Let PTmRedEq' (Γ : context) (A t u : term) := forall Γ' A',
    [|-[de] Γ' ≅ Γ] ->  isType A' -> [Γ' |-[de] A ≅ A'] ->
    [Γ' |-[al] t ≅h u : A'].

  Theorem bundled_conv_conv :
    BundledConvInductionConcl PTyEq' PTyRedEq' PNeEq' PNeRedEq' PTmEq' PTmRedEq'.
  Proof.
    subst PTyEq' PTyRedEq' PNeEq' PNeRedEq' PTmEq' PTmRedEq'.
    apply BundledConvInduction ; cbn in *.
    - intros * ??? IH **.
      econstructor ; tea.
      now eapply IH.
    - intros * ? IHA ? IHB ? H **.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      econstructor ; tea.
      econstructor.
      eapply stability ; tea.
      destruct IHA.
      now boundary.
    - now econstructor.
    - now econstructor.
    - now econstructor.
    - intros * ? ihA ? ihB ? h **.
      econstructor.
      1: now eapply ihA.
      eapply ihB.
      econstructor ; tea.
      econstructor.
      eapply stability ; tea.
      destruct ihA.
      now boundary.
    - intros * ? ihA ? ihx ? ihy ? h **.
      econstructor; [now eapply ihA| eapply ihx | eapply ihy]; tea.
      1,2: eapply stability; tea; now eapply lrefl.
    - intros * ? ihA ? ihB ? h **.
      econstructor.
      1: now eapply ihA.
      eapply ihB.
      econstructor ; tea.
      econstructor.
      eapply stability ; tea.
      destruct ihA.
      now boundary.
    - intros * ? ihA ? h **.
      econstructor.
      now eapply ihA.
    - intros * ?? ? IHM **.
      edestruct IHM as [[? []]] ; tea.
      now econstructor.
    - now econstructor.
    - intros * ? [ihP _] ? h **.
      eapply typePrfCongAlg.
      eapply ihP; tea.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * HΓ **.
      eapply in_ctx_conv_r in HΓ as [? []] ; tea.
      eexists ; split.
      1: now econstructor.
      eassumption.
    - intros * ? IHm Ht [IHt []%boundary] **.
      edestruct IHm as [[? [?? (?&?&[->])%conv_prod_r]] ?] ; tea.
      eexists ; split.
      + econstructor ; tea.
        now eapply IHt.
      + eapply typing_subst1 ; tea.
        econstructor.
        now eapply stability.
    - intros * ? IHn ? IHP ? IHz ? IHs **.
      edestruct IHn as [[? [?? ->%conv_nat_r]]?] ; tea.
      eexists ; split.
      1: econstructor.
      + eauto.
      + eapply IHP.
        econstructor ; tea ; do 2 econstructor ; boundary.
      + eapply IHz ; tea.
        econstructor.
        eapply stability ; tea.
        destruct IHz.
        boundary.
      + eapply IHs ; tea.
        eapply TypeRefl ; refold.
        eapply stability ; tea.
        destruct IHs.
        boundary.
      + econstructor.
        destruct IHP.
        eapply stability ; tea.
        eapply typing_subst1.
        all: now boundary.
    - intros * ? IHe ? IHP **.
      edestruct IHe as [[? [?? ->%conv_empty_r]]?] ; tea.
      eexists ; split.
      1: econstructor.
      + eauto.
      + eapply IHP.
        econstructor ; tea ; do 2 econstructor ; boundary.
      + econstructor.
        destruct IHP.
        eapply stability ; tea.
        eapply typing_subst1.
        all: now boundary.
    - intros * ? [ih ?] [hm hn] ??.
      edestruct ih as [?[?? [?[? [->] ]]%conv_sig_r]]; tea.
      eexists; split; tea; now econstructor.
    - intros * ? [ih ?] **.
      edestruct ih as [?[?? [?[? [->] ]]%conv_sig_r]]; tea.
      eexists; split.
      1: now econstructor.
      eapply typing_subst1 ; tea.
      do 3 econstructor.
      1: eapply stability ; boundary.
      symmetry.
      econstructor ; tea.
      boundary.
    - intros * ? [ih ?] ? [ihP] ? [ihhr] [hm hn] **.
      assert (well_typed (ta := de) Γ' (tIdElim A x P hr y e)) as hm'
        by (edestruct hm ; eexists ; now eapply stability).
      assert (well_typed (ta := de) Γ' (tIdElim A' x' P' hr' y' e')) as hn'
        by (edestruct hn ; eexists ; now eapply stability).
      edestruct ih as (?&[[? ihe]%dup]) ; tea.
      pose proof hm' as [? [? [[] ]]%termGen'].
      pose proof hn' as [? [? [[] ]]%termGen'].
      eapply algo_conv_sound in ihe.
      2-3: now eexists.
      epose proof (conv_neu_typing_unique _ _ _ _ ihe) as [].
      epose proof (idElimConv hm' hn') as (?&?&?&[]) ; tea ; subst.
      1: gen_typing.
      eexists; split.
      1: econstructor; tea; eauto.
      + eapply ihP.
        symmetry.
        eapply idElimMotiveCtxConv ; tea.
        * econstructor. boundary.
        * now econstructor.
      + eapply ihhr ; tea.
        econstructor.
        eapply typing_subst2 ; tea.
        1: boundary.
        eapply typing_meta_conv.
        1: eapply obs_reflAt; boundary.
        cbn.
        now bsimpl.
      + eapply TypeRefl; refold; now boundary.
    - intros * ? [ih hnn] ? [ihC hC] ? [ihu hu] [hm hn] Γ' HΓ.
      assert [Γ,, tSigW gr A B |-[de] C] by boundary.
      assert [|-[de] Γ,, tSigW gr A B] by boundary.
      assert [Γ |-[de] tSigW gr A B] as [HA HB]%dup by boundary.
      eapply sigW_ty_inv in HB as [HA' HB].
      assert [Γ |-[de] n : tSigW gr A B] by (pose proof hnn as ?%conv_neu_sound; boundary).
      edestruct ih as [T [hT isT eT]]; tea.
      pose proof eT as [A0 [B0 [-> eA eB]]]%conv_sigW_r; tea.
      assert [Γ' |-[de] A] by (eapply stability; tea).
      assert [|-[de] Γ',, A ≅ Γ,, A] by (eapply conv_ccons; tea; now eapply TypeRefl).
      assert [Γ',, A |-[de] B] by (eapply stability; tea).
      assert [|-[de] Γ',, tSigW gr A0 B0 ≅ Γ,, tSigW gr A B] by now eapply conv_ccons.
      assert [|-[de] Γ',, A0,, B0 ≅ Γ,, A,, B] by (eapply conv_ccons; [eapply conv_ccons|]; tea).
      assert [Γ' |-[de] A0] by boundary.
      assert [Γ',, A0 |-[de] B0] by boundary.
      assert [Γ',, tSigW gr A0 B0 |-[de] C] by (eapply stability; tea).
      eexists; split.
      1: eapply (neuProdRecCong (A := A0) (B := B0)); tea.
      + now eapply ihC.
      + eapply ihu; tea.
        eapply TypeSym, prodRecMotive_conv_annot; tea.
        now eapply TypeRefl.
      + eapply TypeRefl, stability; [|exact HΓ].
        now eapply typing_subst1.
    - intros * ? [ih hnn] ? [ihP hP] ? [ihhn hhn] ? [ihhc hhc] [hm hm'] Γ' HΓ.
      assert [Γ,, tList A |-[de] P] by boundary.
      assert [|-[de] Γ,, tList A] by boundary.
      assert [Γ |-[de] tList A] by boundary.
      pose proof hm as [? [? [[] ]]%termGen'].
      edestruct ih as [T [hT isT eT]]; tea.
      pose proof eT as [A0 [-> eA]]%conv_list_r; tea.
      assert [Γ' |-[de] tList A] by (eapply stability; tea).
      assert [|-[de] Γ',, tList A ≅ Γ,, tList A] by (eapply conv_ccons; tea; now eapply TypeRefl).
      eexists; split.
      1: eapply (neuListElimCong (A'' := A0)); tea.
      + now eapply ihP.
      + eapply ihhn; tea.
        eapply TypeRefl, stability; [|exact HΓ].
        boundary.
      + eapply ihhc; tea.
        eapply TypeRefl, stability; [|exact HΓ].
        boundary.
      + eapply TypeRefl, stability; [|exact HΓ].
        now eapply typing_subst1.
    - intros * ? [ihA hA] ? Γ' HΓ.
      eexists; split.
      1: econstructor; now eapply ihA.
      eapply TypeRefl, stability; [|exact HΓ].
      boundary.
    (* Stage OB: stuck equalities and casts. *)
    - intros * wA wA' ? [ihA hA] ? [iha ha] ? [ihb hb] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> HA ? ?]&?)%termGen'].
      assert (eA : [Γ' |-[de] A ≅ A]) by (eapply TypeRefl, stability; [|exact HΓ]; exact HA).
      edestruct ihA as [? [? ? ->%conv_univ_r]]; tea.
      eexists; split.
      1: eapply neuEqCongAlg; tea; [eapply iha|eapply ihb]; tea.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [iha ha] ? [ihb hb] [hm hn] Γ' HΓ.
      assert (eN : [Γ' |-[de] tNat ≅ tNat]) by (eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l).
      edestruct iha as [? [? ? ->%conv_nat_r]]; tea.
      eexists; split.
      1: eapply neuEqNatLAlg; tea; eapply ihb; tea.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihb hb] [hm hn] Γ' HΓ.
      edestruct ihb as [? [? ? ->%conv_nat_r]]; tea.
      eexists; split.
      1: now eapply neuEqNatZeroRAlg.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihm hm0] ? [ihb hb] [hm hn] Γ' HΓ.
      assert (eN : [Γ' |-[de] tNat ≅ tNat]) by (eapply TypeRefl; econstructor; now eapply boundary_ctx_conv_l).
      edestruct ihb as [? [? ? ->%conv_nat_r]]; tea.
      eexists; split.
      1: eapply neuEqNatSuccRAlg; tea; eapply ihm; tea.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [iha ha] ? [ihb hb] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> HL ? ?]&?)%termGen'].
      assert (eL : [Γ' |-[de] tList A ≅ tList A]) by (eapply TypeRefl, stability; [|exact HΓ]; exact HL).
      edestruct iha as [Tx [hT isT eT]]; tea.
      pose proof eT as [A00 [-> ?]]%conv_list_r; tea.
      eexists; split.
      1: eapply neuEqListLAlg; [now eapply ihA|exact hT|eapply ihb; tea].
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [ihb hb] [hm hn] Γ' HΓ.
      edestruct ihb as [Tx [hT isT eT]]; tea.
      pose proof eT as [A00 [-> ?]]%conv_list_r; tea.
      eexists; split.
      1: eapply neuEqListNilRAlg; [now eapply ihA|exact hT].
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [ihh hh] ? [iht ht] ? [ihb hb] [hm hn] Γ' HΓ.
      assert [Γ |-[de] A] by boundary.
      assert (eA : [Γ' |-[de] A ≅ A]) by (eapply TypeRefl, stability; [|exact HΓ]; assumption).
      assert (eL : [Γ' |-[de] tList A ≅ tList A]) by now eapply TypeListCong.
      edestruct ihb as [Tx [hT isT eT]]; tea.
      pose proof eT as [A00 [-> ?]]%conv_list_r; tea.
      eexists; split.
      1: eapply neuEqListConsRAlg; [now eapply ihA|eapply ihh; tea|eapply iht; tea|exact hT].
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [ihB hB] ? [iha ha] ? [ihb hb] [hm hn] Γ' HΓ.
      assert [Γ |-[de] A] by boundary.
      assert [Γ,, A |-[de] B] by boundary.
      assert (eA : [Γ' |-[de] A ≅ A]) by (eapply TypeRefl, stability; [|exact HΓ]; assumption).
      assert (HΓA : [|-[de] Γ',, A ≅ Γ,, A]) by (eapply conv_ccons; tea).
      assert [Γ |-[de] tSigW gr A B] by now econstructor.
      assert (eS : [Γ' |-[de] tSigW gr A B ≅ tSigW gr A B])
        by (eapply TypeRefl, stability; [|exact HΓ]; assumption).
      edestruct iha as [Tx [hT isT eT]]; tea.
      eexists; split.
      1: eapply neuEqSigWLAlg; [now eapply ihA|now eapply ihB|exact hT|eapply ihb; tea].
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [ihB hB] ? [iha1 ha1] ? [iha2 ha2] ? [ihb hb] [hm hn] Γ' HΓ.
      assert [Γ |-[de] A] by boundary.
      assert [Γ,, A |-[de] B] by boundary.
      assert [Γ |-[de] a1 : A] by boundary.
      assert [Γ |-[de] B[a1..]] by now eapply typing_subst1.
      assert (eA : [Γ' |-[de] A ≅ A]) by (eapply TypeRefl, stability; [|exact HΓ]; assumption).
      assert (eBa : [Γ' |-[de] B[a1..] ≅ B[a1..]])
        by (eapply TypeRefl, stability; [|exact HΓ]; assumption).
      assert (HΓA : [|-[de] Γ',, A ≅ Γ,, A]) by (eapply conv_ccons; tea).
      edestruct ihb as [Tx [hT isT eT]]; tea.
      eexists; split.
      1: eapply neuEqSigWRAlg; [now eapply ihA|now eapply ihB|eapply iha1; tea|eapply iha2; tea|exact hT].
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ?? ? [ihA hA] ? [ihB hB] [hm hn] Γ' HΓ.
      edestruct ihA as [? [? ? ->%conv_univ_r]]; tea.
      eexists; split.
      1: eapply neuEqTyLAlg; tea; now eapply ihB.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ?? ? [ihA hA] ?? ? [ihB hB] [hm hn] Γ' HΓ.
      edestruct ihB as [? [? ? ->%conv_univ_r]]; tea.
      eexists; split.
      1: eapply neuEqTyRAlg; tea; now eapply ihA.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ???? ? [ihA hA] ? [ihB hB] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> ? HB ? ?]&?)%termGen'].
      edestruct ihA as [? [? ? ->%conv_univ_r]]; tea.
      edestruct iht as [Tx [hT isT eT]]; tea.
      eexists; split.
      1: eapply neuCastLAlg; tea; now eapply ihB.
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ?? ? [ihA hA] ?? ? [ihB hB] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> HA HB ? ?]&?)%termGen'].
      assert (eA : [Γ' |-[de] A ≅ A]) by (eapply TypeRefl, stability; [|exact HΓ]; exact HA).
      edestruct ihB as [? [? ? ->%conv_univ_r]]; tea.
      eexists; split.
      1: eapply neuCastRAlg; tea; [now eapply ihA|eapply iht; tea].
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ?????? ? [ihA hA] ? [ihB hB] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> HA HB ? ?]&?)%termGen'].
      assert (eA : [Γ' |-[de] A ≅ A]) by (eapply TypeRefl, stability; [|exact HΓ]; exact HA).
      eexists; split.
      1: eapply neuCastHeadAlg; tea; [now eapply ihA|now eapply ihB|eapply iht; tea].
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ? [ihA hA] ? [ihC hC] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> ? HB ? ?]&?)%termGen'].
      edestruct iht as [Tx [hT isT eT]]; tea.
      eexists; split.
      1: eapply neuCastSigWAlg; [now eapply ihA|now eapply ihC|exact hT].
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ? [ihA hA] ? [ihC hC] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> ? HB ? ?]&?)%termGen'].
      edestruct iht as [Tx [hT isT eT]]; tea.
      eexists; split.
      1: eapply neuCastListAlg; [now eapply ihA|now eapply ihC|exact hT].
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ? [ihA hA] ? [ihC hC] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> ? HB ? ?]&?)%termGen'].
      edestruct iht as [Tx [hT isT eT]]; tea.
      eexists; split.
      1: eapply neuCastIdAlg; [now eapply ihA|now eapply ihC|exact hT].
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ? ? [ihAB hAB] ? [iht ht] [hm hn] Γ' HΓ.
      pose proof hm as [? (?&[-> ? HB ? ?]&?)%termGen'].
      edestruct iht as [Tx' [hT' eT']]; tea.
      eexists; split.
      1: eapply neuCastReflLAlg; [assumption|now eapply ihAB|exact hT'].
      eapply TypeRefl, stability; [|exact HΓ]; exact HB.
    - intros * ? ? [ihAB hAB] ? [iht ht] [hm hn] Γ' HΓ.
      edestruct iht as [Tx' [hT' eT']]; tea.
      eexists; split.
      1: eapply neuCastReflRAlg; [assumption|now eapply ihAB|exact hT'].
      exact eT'.
    - intros * ? IHm **.
      edestruct IHm as [[A'' []] ?]; tea.
      assert [Γ' |-[de] A' ≅ A''] as HconvA'.
      {
        eapply conv_red_l ; tea.
        now symmetry.
      }
      pose proof HconvA' as [? []]%red_ty_complete_l.
      2:{
        eapply type_isType ; tea.
        now boundary.
      }
      eexists ; split.
      + econstructor.
        1: eauto.
        1: now eapply redty_red.
        gen_typing.
      + eassumption.
      + symmetry ; etransitivity ; tea.
        now eapply RedConvTyC.
    - intros * ? ? ? []%algo_conv_wh IH [] ? A'' **.
      assert [Γ' |-[de] A' ≅ A''] as HconvA'
        by now eapply conv_red_l.
      pose proof HconvA' as [? []]%red_ty_complete_l ; tea.
      econstructor ; tea.
      1: now eapply redty_red.
      eapply IH ; tea.
      etransitivity ; tea.
      now eapply RedConvTyC.
    - intros * ? [IHA HconvA] ? IHB ? ? ? * ? ? ->%conv_univ_l ; tea.
      econstructor.
      + eapply IHA ; tea.
        do 2 econstructor.
        boundary.
      + assert [Γ' |-[de] A].
        {
          eapply stability ; tea.
          econstructor.
          now boundary.
        }
        eapply IHB ; tea.
        all: econstructor ; tea.
        all: econstructor ; tea.
        econstructor.
        all: gen_typing.
    - intros * ??? * ?? ->%conv_univ_l ; tea.
      now econstructor.
    - intros * ??? * ?? ->%conv_nat_l ; tea.
      now econstructor.
    - intros * ? IH [] * ?? ->%conv_nat_l ; tea.
      econstructor.
      eapply IH ; tea.
      do 2 econstructor ; boundary.
    - intros * ??? * ?? ->%conv_univ_l ; tea.
      now econstructor.
    - intros * ? ? ? IHf ? ? ? * ? ? (?&?&[->])%conv_prod_l ; tea.
      econstructor ; tea.
      eapply IHf ; tea.
      now econstructor.
    - intros * ? [ihA] ? [ihB] [] * ?? ->%conv_univ_l ; tea.
      econstructor.
      + eapply ihA ; tea.
        do 2 econstructor ; boundary.
      + assert [ |-[ de ] Γ',, A ≅ Γ,, A].
        {
          econstructor; tea; eapply stability; tea.
          eapply lrefl; now econstructor.
        }
      eapply ihB; tea.
      do 2 constructor; boundary.
    - intros * ??? [ihA] ? [ihB] [] * ?? [?[?[->]]]%conv_sig_l ; tea.
      econstructor; tea.
      1: eapply ihA; tea; now symmetry.
      eapply ihB; tea.
      eapply typing_subst1; tea.
      do 2 econstructor.
      now eapply stability.
    - intros * ? [ihA] ? [ihx] ? [ihy] ? * ? ? ->%conv_univ_l ; tea.
      assert [Γ' |-[de] A ≅ A] by (eapply stability; tea; eapply lrefl; now econstructor).
      econstructor; tea.
      + eapply ihA; tea; constructor; eapply stability; tea; now boundary.
      + eapply ihx; tea.
      + eapply ihy; tea.
    - intros * ??? * ? ? [?[?[? [->]]]]%conv_id_l ; tea.
      now econstructor.
    - intros * ? [ihA] ? [ihB] [] * ?? ->%conv_univ_l ; tea.
      econstructor.
      + eapply ihA ; tea.
        do 2 econstructor ; boundary.
      + assert [ |-[ de ] Γ',, A ≅ Γ,, A].
        {
          econstructor; tea; eapply stability; tea.
          eapply lrefl; now econstructor.
        }
      eapply ihB; tea.
      do 2 constructor; boundary.
    - intros * ? [iha ha] ? [ihb hb] [] * HΓ ? [A1 [B1 [-> eA eB]]]%conv_sigW_l ; tea.
      econstructor.
      1: now eapply iha.
      eapply ihb; tea.
      eapply typing_subst1; tea.
      eapply TermRefl, stability; [|exact HΓ].
      boundary.
    - intros * ? [ihA] [] * ?? ->%conv_univ_l ; tea.
      econstructor.
      eapply ihA ; tea.
      do 2 econstructor ; boundary.
    - intros Γ A A' A'' [] Γ' T HΓ HT HcT.
      eapply conv_list_l in HcT as [A1 [-> eA]]; tea.
      now econstructor.
    - intros * ? [ihh hh] ? [iht ht] [] * HΓ ? [A1 [-> eA]]%conv_list_l ; tea.
      econstructor.
      1: now eapply ihh.
      eapply iht; tea.
      now econstructor.
    - intros * ? IHm HtyP ? ? ? * ? HtyA' HconvN.
      edestruct IHm as [[? []] ?] ; tea.
      unshelve eapply ty_conv_inj in HconvN.
      1: now gen_typing.
      1: assumption.
      econstructor ; tea.
      destruct HtyP, HtyA'.
      all: cbn in HconvN ; try now exfalso.
      all: now constructor.
    - intros * ? [ihP] [] * HΓ ? ->%conv_univ_l ; tea.
      eapply termPrfCongAlg.
      eapply ihP ; tea.
      eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [ihB hB] [] * HΓ ? ->%conv_prop_l ; tea.
      assert [Γ |-[de] A] by boundary.
      assert [ |-[ de ] Γ',, A ≅ Γ,, A].
      { econstructor; tea; eapply stability; tea; now eapply TypeRefl. }
      eapply termPallCongAlg.
      + now eapply ihA.
      + eapply ihB; tea.
        eapply TypeRefl; eapply wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * wt wu ft IHt fu IHu [] * HΓ ? [? [-> ?]]%conv_prf_l ; tea.
      assert (∑ T', whne t -> [Γ' |-[al] t ~ t ▹ T']) as [T' HT'].
      { eapply whnf_can_whne in wt as [hc|hn] ; [|edestruct (fst (IHt hn)) as [A0 [? _]] ; tea].
        - exists t; intros hn; exfalso; now eapply can_whne_exclusive.
        - now exists A0. }
      assert (∑ U', whne u -> [Γ' |-[al] u ~ u ▹ U']) as [U' HU'].
      { eapply whnf_can_whne in wu as [hc|hn] ; [|edestruct (fst (IHu hn)) as [A0 [? _]] ; tea].
        - exists u; intros hn; exfalso; now eapply can_whne_exclusive.
        - now exists A0. }
      now eapply termPrfIrrAlg.
  Qed.

  Let PTyEq (Γ : context) (A B : term) := True.
  Let PTyRedEq (Γ : context) (A B : term) := True.
  Let PNeEq (Γ : context) (A t u : term) := forall Γ',
    [|-[de] Γ' ≅ Γ] ->
    (well_typed (ta := de) Γ t) ->
    (well_typed (ta := de) Γ u) ->
    ∑ A', [Γ' |-[al] t ~ u ▹ A'] × [Γ' |-[de] A' ≅ A].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Γ',
    [|-[de] Γ' ≅ Γ] ->
    (well_typed (ta := de) Γ t) ->
    (well_typed (ta := de) Γ u) ->
    ∑ A', [× [Γ' |-[al] t ~h u ▹ A'], isType A' & [Γ' |-[de] A' ≅ A]].
  Let PTmEq (Γ : context) (A t u : term) := forall Γ' A',
    [|-[de] Γ' ≅ Γ] -> [Γ' |-[de] A ≅ A'] ->
    [Γ |-[de] t : A] -> [Γ |-[de] u : A ] ->
    [Γ' |-[al] t ≅ u : A'].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Γ' A',
    [|-[de] Γ' ≅ Γ] -> isType A' -> [Γ' |-[de] A ≅ A'] ->
    [Γ |-[de] t : A] -> [Γ |-[de] u : A ] ->
    [Γ' |-[al] t ≅h u : A'].

  Corollary algo_conv_conv : AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    pose proof bundled_conv_conv as Hind.
    subst PTyEq' PTyRedEq' PNeEq' PNeRedEq' PTmEq' PTmRedEq'.
    unfold BundledConvInductionConcl, AlgoConvInductionConcl in *.
    unshelve (repeat (split ; [destruct Hind as [Hind _] ; shelve | destruct Hind as [_ Hind]])).
    1-2: now constructor.
    all: intros * Hconv ; intros ; eapply Hind ; tea.
    all: match goal with H : ConvCtx _ _ |- _ => symmetry in H ; apply boundary_ctx_conv_l in H end.
    all: split ; tea.
    all: try solve [now apply algo_conv_wh in Hconv as []].
    all: now boundary.
  Qed.

  (** Context conversion for algorithmic type conversion (the corollary above drops it). *)
  Corollary algo_conv_ty_ctx Γ Γ' A B :
    [Γ |-[al] A ≅ B] -> [|-[de] Γ' ≅ Γ] -> [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ' |-[al] A ≅ B].
  Proof.
    intros Hconv HΓ hA hB.
    pose proof bundled_conv_conv as Hind.
    subst PTyEq' PTyRedEq' PNeEq' PNeRedEq' PTmEq' PTmRedEq'.
    unfold BundledConvInductionConcl in Hind.
    destruct Hind as [Hind _].
    eapply Hind; tea.
    split; tea.
    symmetry in HΓ; now eapply boundary_ctx_conv_l in HΓ.
  Qed.

End AlgoConvConv.

(** ** Lifting of algorithmic conversion from terms at the universe to types *)

Section TermTypeConv.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := True.
  Let PNeEq (Γ : context) (A t u : term) := True.
  Let PTmEq (Γ : context) (A t u : term) :=
      [A ⤳* U] ->
      [Γ |-[al] t ≅ u].
  Let PTmRedEq (Γ : context) (A t u : term) :=
    A = U ->
    [Γ |-[al] t ≅h u].

  Theorem algo_conv_tm_ty :
  AlgoConvInductionConcl PTyEq PTyEq PNeEq PNeEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PNeEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    all: try solve [now constructor].
    - intros * ? ? ? Hconv IH ?.
      econstructor ; tea.
      eapply IH, whred_det ; tea.
      2: gen_typing.
      eapply algo_conv_wh in Hconv as [].
      now gen_typing.
    - intros.
      congruence.
    - intros.
      congruence.
    - intros.
      congruence.
    - intros; congruence.
    - intros; congruence.
    - intros; congruence.
    - intros; congruence.
    - intros; congruence.
    - intros * H.
      econstructor ; tea.
      all: now apply algo_conv_wh in H.
    - intros; congruence.
    - intros; congruence.
  Qed.

End TermTypeConv.
(** ** Left reflexivity *)

(** Stage OB: if two terms are algorithmically convertible, the left one is convertible to
  itself (with the same inferred type, for neutrals).  The algorithm is syntax-directed and does
  not look at typing, so this is a plain induction; it lets the two-sided transitivity of
  [TypedConvPER] give the usual one. *)
Section AlgoConvLRefl.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := [Γ |-[al] A ≅ A].
  Let PTyRedEq (Γ : context) (A B : term) := [Γ |-[al] A ≅h A].
  Let PNeEq (Γ : context) (A t u : term) := [Γ |-[al] t ~ t ▹ A].
  Let PNeRedEq (Γ : context) (A t u : term) := [Γ |-[al] t ~h t ▹ A].
  Let PTmEq (Γ : context) (A t u : term) := [Γ |-[al] t ≅ t : A].
  Let PTmRedEq (Γ : context) (A t u : term) := [Γ |-[al] t ≅h t : A].

  #[local] Ltac lrefl_step :=
    first
    [ solve [eassumption]
    | solve [eapply neuCastReflLAlg; [eassumption|eassumption|eapply neuCastReflRAlg; eassumption]]
    | solve [eapply typeConvRed; eauto] | solve [eapply typePiCongAlg; eauto]
    | solve [eapply typeUnivConvAlg; eauto] | solve [eapply typeNatConvAlg; eauto]
    | solve [eapply typeEmptyConvAlg; eauto] | solve [eapply typeSigCongAlg; eauto]
    | solve [eapply typeIdCongAlg; eauto] | solve [eapply typeSigWCongAlg; eauto]
    | solve [eapply typeListCongAlg; eauto] | solve [eapply typeNeuConvAlg; eauto]
    | solve [eapply typePropConvAlg; eauto] | solve [eapply typePrfCongAlg; eauto]
    | solve [eapply neuVarConvAlg; eauto] | solve [eapply neuAppCongAlg; eauto]
    | solve [eapply neuNatElimCong; eauto] | solve [eapply neuEmptyElimCong; eauto]
    | solve [eapply neuFstCongAlg; eauto] | solve [eapply neuSndCongAlg; eauto]
    | solve [eapply neuIdElimCong; eauto] | solve [eapply neuProdRecCong; eauto]
    | solve [eapply neuListElimCong; eauto] | solve [eapply neuPAbsurdCongAlg; eauto]
    | solve [eapply neuEqCongAlg; eauto] | solve [eapply neuEqNatLAlg; eauto]
    | solve [eapply neuEqNatZeroRAlg; eauto] | solve [eapply neuEqNatSuccRAlg; eauto]
    | solve [eapply neuEqListLAlg; eauto] | solve [eapply neuEqListNilRAlg; eauto]
    | solve [eapply neuEqListConsRAlg; eauto] | solve [eapply neuEqSigWLAlg; eauto]
    | solve [eapply neuEqSigWRAlg; eauto] | solve [eapply neuEqTyLAlg; eauto]
    | solve [eapply neuEqTyRAlg; eauto] | solve [eapply neuCastLAlg; eauto]
    | solve [eapply neuCastRAlg; eauto] | solve [eapply neuCastHeadAlg; eauto]
    | solve [eapply neuCastSigWAlg; eauto] | solve [eapply neuCastListAlg; eauto]
    | solve [eapply neuCastIdAlg; eauto]
    | solve [eapply neuConvRed; eauto] | solve [eapply termConvRed; eauto]
    | solve [eapply termPiCongAlg; eauto] | solve [eapply termNatReflAlg; eauto]
    | solve [eapply termZeroReflAlg; eauto] | solve [eapply termSuccCongAlg; eauto]
    | solve [eapply termEmptyReflAlg; eauto] | solve [eapply termFunConvAlg; eauto]
    | solve [eapply termSigCongAlg; eauto] | solve [eapply termPairConvAlg; eauto]
    | solve [eapply termIdCongAlg; eauto] | solve [eapply termIdReflCong; eauto]
    | solve [eapply termSigWCongAlg; eauto] | solve [eapply termPairWCongAlg; eauto]
    | solve [eapply termListCongAlg; eauto] | solve [eapply termNilCongAlg; eauto]
    | solve [eapply termConsCongAlg; eauto] | solve [eapply termNeuConvAlg; eauto]
    | solve [eapply termPrfCongAlg; eauto] | solve [eapply termPallCongAlg; eauto]
    | solve [eapply termPrfIrrAlg; eauto] ].

  Theorem algo_conv_lrefl :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    all: intros; lrefl_step.
  Qed.

End AlgoConvLRefl.
