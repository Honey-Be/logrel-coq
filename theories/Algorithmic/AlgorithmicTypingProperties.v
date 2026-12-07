(** * LogRel.AlgorithmicTypingProperties: properties of algorithmic typing. *)
From LogRel Require Import Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties TypedConvInstances.

From LogRel Require Import Utils.

Section TypingWk.

  Context `{ta : tag} `{! ConvType ta}.
  Hypothesis conv_wk :
    forall Γ A B, [Γ |-[ta] A ≅ B] ->
    forall Δ (ρ : Δ ≤ Γ), [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].

  Import AlgorithmicTypingData.

  Let PTy (Γ : context) (A : term) := forall Δ (ρ : Δ ≤ Γ), [Δ |-[ta] A⟨ρ⟩].
  Let PInf (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[ta] t⟨ρ⟩ ▹ A⟨ρ⟩].
  Let PInfRed (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ),
    [Δ |-[ta] t⟨ρ⟩ ▹h A⟨ρ⟩].
  Let PCheck (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ),
  [Δ |-[ta] t⟨ρ⟩ ◃ A⟨ρ⟩].

  Theorem algo_typing_wk :
    AlgoTypingInductionConcl PTy PInf PInfRed PCheck.
  Proof.
    subst PTy PInf PInfRed PCheck.
    apply AlgoTypingInduction.
    - constructor.
    - intros * ? ? ? IHB **.
      cbn.
      econstructor.
      + now eauto.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros.
      now econstructor.
    - now constructor.
    - intros * ? ? ? IHB **.
      rewrite <-wk_sig.
      econstructor.
      + now eauto.
      + now eapply IHB.
    - intros; rewrite <- wk_Id; econstructor; eauto.
    - intros * ? ? ? IHB **.
      rewrite <-wk_sigW.
      econstructor.
      + now eauto.
      + now eapply IHB.
    - intros * ? IHA Δ ρ; cbn; econstructor; now eapply IHA.
    - constructor.
      + now intros ?%isCanonical_ren.
      + eauto. 
    - intros; cbn; eapply wfTypePropSort.
    - intros * ? IHP Δ ρ; cbn; eapply wfTypePrf; now eapply IHP.
    - intros.
      eapply typing_meta_conv.
      + now econstructor ; eapply in_ctx_wk.
      + reflexivity.
    - intros * ? ? ? IHB.
      cbn.
      econstructor.
      + eauto.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros * ? ? ? IHt ? ?.
      cbn.
      econstructor.
      + now eauto.
      + now eapply IHt with(ρ := wk_up _ ρ).
    - intros.
      cbn in *.
      eapply typing_meta_conv.
      + now econstructor.
      + now asimpl.
    - now econstructor.
    - now econstructor.
    - now econstructor.
    - intros * ? IHn ? IHP ? IHz ? IHs *.
      cbn in *.
      eapply typing_meta_conv.
      1: econstructor.
      + eauto.
      + eapply IHP with (ρ := wk_up _ ρ).
      + eapply typing_meta_conv.
        1: eapply IHz.
        now bsimpl.
      + eapply typing_meta_conv.
        1: eapply IHs.
        unfold elimSuccHypTy.
        now bsimpl.
      + now bsimpl.
    - intros.
      now econstructor.
    - intros * ? IHe ? IHP *.
      cbn in *.
      eapply typing_meta_conv.
      1: econstructor.
      + eauto.
      + eapply IHP with (ρ := wk_up _ ρ).
      + now bsimpl. 
    - intros * ??? IHB *.
      rewrite <- wk_sig.
      econstructor; eauto.
    - intros * ???????? *.
      rewrite <- wk_pair, <-wk_sig.
      econstructor.
      1-3: now eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * ?? *.
      rewrite <- wk_fst; now econstructor.
    - intros ?? A ?? ? IH *.
      rewrite <- wk_snd, (subst_ren_wk_up (A:=A)).
      econstructor.
      now eapply IH.
    - intros; rewrite <- wk_Id; econstructor; eauto.
    - intros * ? IHA ? IHx ? IHy ? IHp Δ ρ; rewrite <- wk_refl.
      econstructor; [now eapply IHA|now eapply IHx|now eapply IHy|exact (IHp Δ ρ)].
    - intros; erewrite <- wk_idElim, subst_ren_wk_up2; econstructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ); eauto.
      + rewrite <- wk_reflAt, <- subst_ren_wk_up2; eauto.
    - intros * ??? IHB *.
      rewrite <- wk_sigW.
      econstructor; eauto.
    - intros * ???????? *.
      rewrite <- wk_pairW, <-wk_sigW.
      econstructor.
      1-3: now eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * ? IHt ? IHC ? IHu *.
      cbn.
      eapply typing_meta_conv.
      1: eapply (infProdRec (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
      + rewrite wk_sigW; now eapply IHt.
      + rewrite wk_sigW; now eapply (IHC _ (wk_up (tSigW gr A B) ρ)).
      + eapply typing_meta_conv.
        1: now eapply (IHu _ (wk_up B (wk_up A ρ))).
        now rewrite wk_prodRecMotive.
      + now bsimpl.
    - intros * ? IHA Δ ρ; cbn; econstructor; now eapply IHA.
    - intros * ? IHA Δ ρ; cbn; econstructor; now eapply IHA.
    - intros * ? IHA ? IHhd ? IHtl Δ ρ; cbn.
      econstructor; [now eapply IHA|now eapply IHhd|now eapply (IHtl _ ρ)].
    - intros * ? IHA ? IHP ? IHhn ? IHhc ? IHl Δ ρ.
      erewrite (subst_ren_wk_up (A := tList A)); cbn.
      econstructor.
      + now eapply IHA.
      + now eapply (IHP _ (wk_up (tList A) ρ)).
      + eapply typing_meta_conv.
        1: now eapply IHhn.
        now bsimpl.
      + eapply typing_meta_conv.
        1: now eapply IHhc.
        now rewrite wk_elimConsHypTy.
      + now eapply IHl.
    - intros * ? IHP Δ ρ; cbn; eapply infPrf; now eapply IHP.
    - intros * ? IHA ? IHB Δ ρ; cbn; eapply infPall.
      + now eapply IHA.
      + now eapply IHB with (ρ := wk_up _ ρ).
    - intros * ? IHA ? IHt Δ ρ; cbn; eapply infPlam.
      + now eapply IHA.
      + now eapply IHt with (ρ := wk_up _ ρ).
    - intros * ? IHf Hred ? IHa Δ ρ; cbn.
      eapply typing_meta_conv.
      1: eapply (infPapp (A := A⟨ρ⟩) (B := B⟨upRen_term_term ρ⟩)).
      + now eapply IHf.
      + change (tPall A⟨ρ⟩ B⟨upRen_term_term ρ⟩) with ((tPall A B)⟨ρ⟩).
        now eapply credalg_wk.
      + now eapply IHa.
      + now bsimpl.
    - intros * ? IHA ? IHe Δ ρ; cbn; eapply infPAbsurd.
      + now eapply IHA.
      + now eapply IHe.
    (* Stage OB: observational equality. *)
    - intros * ? IHA ? IHa ? IHb Δ ρ; cbn; eapply infEq.
      + now eapply IHA.
      + now eapply IHa.
      + now eapply IHb.
    - intros * ? IHA ? IHB Δ ρ; cbn; eapply infEqTy; [now eapply IHA|now eapply IHB].
    - intros * ? IHA ? IHa Δ ρ; cbn; eapply infEqRefl; [now eapply IHA|now eapply IHa].
    - intros * ? IHA Δ ρ; cbn; eapply infEqTyRefl; now eapply IHA.
    - intros * ? IHA ? IHa ? IHP ? IHb ? IHe ? IHd Δ ρ; cbn.
      eapply typing_meta_conv.
      1: eapply infEqTransp.
      + now eapply IHA.
      + now eapply IHa.
      + now eapply IHP with (ρ := wk_up _ ρ).
      + now eapply IHb.
      + now eapply IHe.
      + eapply typing_meta_conv.
        1: now eapply IHd.
        now bsimpl.
      + now bsimpl.
    - intros * ? IHA ? IHB ? IHe ? IHt Δ ρ; cbn; eapply infCast.
      + now eapply IHA.
      + now eapply IHB.
      + now eapply IHe.
      + now eapply IHt.
    - intros.
      econstructor.
      + eauto.
      + eauto using credalg_wk.
      + now eapply whnf_ren. 
    - intros.
      econstructor.
      + eauto.
      + now eapply conv_wk.
  Qed.

  Corollary algo_typing_shift : AlgoTypingInductionConcl
  (fun (Γ : context) (A : term) => forall T, [Γ,, T |-[ta] A⟨↑⟩])
  (fun (Γ : context) (A t : term) => forall T, [Γ,, T |-[ta] t⟨↑⟩ ▹ A⟨↑⟩])
  (fun (Γ : context) (A t : term) => forall T, [Γ,, T |-[ta] t⟨↑⟩ ▹h A⟨↑⟩])
  (fun (Γ : context) (A t : term) => forall T, [Γ,, T |-[ta] t⟨↑⟩ ◃ A⟨↑⟩]).
  Proof.
  red.
  repeat match goal with |- _ × _ => split end.
  all: intros Γ * Hty T.
  all: eapply algo_typing_wk in Hty.
  all: specialize (Hty _ (@wk1 Γ T)).
  all: repeat rewrite <- (extRen_term _ _ (@wk1_ren Γ T)) ; refold.
  all: now eapply Hty.
  Qed.

End TypingWk.


Section AlgoTypingDet.

Context `{ta : tag} `{! ConvType ta}.

Import AlgorithmicTypingData.

Theorem algo_typing_det :
  AlgoTypingInductionConcl
    (fun _ _ => True)
    (fun Γ A t => forall A', [Γ |-[ta] t ▹ A'] -> A' = A)
    (fun Γ A t => forall A', [Γ |-[ta] t ▹h A'] -> A' = A)
    (fun _ _ _ => True).
Proof.
  apply AlgoTypingInduction.
  all: try easy.
  - intros * ? ? Hinf.
    inversion Hinf ; subst ; clear Hinf.
    now eapply in_ctx_inj.
  - intros * ? IHA ? IHB ? Hconv.
    now inversion Hconv.
  - intros * ?? ? IHt ? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    match goal with H : [_,, _ |-[ta] _ ▹ _] |- _ => eapply IHt in H end; subst.
    now reflexivity.
  - intros * ? IHf ?? ? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    match goal with H : [_ |-[ta] _ ▹h _] |- _ => eapply IHf in H end.
    congruence.
  - intros * Hconv.
    now inversion Hconv.
  - intros * Hconv.
    now inversion Hconv.
  - intros * ?? ? Hconv.
    now inversion Hconv.
  - intros * ? IH ?????? ? Hconv.
    now inversion Hconv.
  - intros * Hconv.
    now inversion Hconv.
  - intros * ? IH ?? ? Hconv.
    now inversion Hconv.
  - intros * ? IH ??? Hconv.
    now inversion Hconv.
  - intros * ????????? Hconv.
    now inversion Hconv.
  - intros * ? IH ? Hconv.
    inversion Hconv; subst; refold.
    match goal with H : [_ |-[ta] _ ▹h _] |- _ => apply IH in H; try constructor; now inversion H end.
  - intros * ? IH ? Hconv.
    inversion Hconv; subst; refold.
    match goal with H : [_ |-[ta] _ ▹h _] |- _ => apply IH in H; try constructor; now inversion H end.
  - intros * ?????? * Hconv; inversion Hconv; now subst.
  - intros * ???????? * Hconv; now inversion Hconv.
  - intros * ???????????? * Hconv; now inversion Hconv.
  - intros * ????? Hconv.
    now inversion Hconv.
  - intros * ????????? Hconv.
    now inversion Hconv.
  - intros * ?????? * Hconv; inversion Hconv; now subst.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros * ? _ ? IHt ? Hinf.
    inversion Hinf; subst; refold.
    match goal with H : [_ |-[ta] _ ▹h _] |- _ => eapply IHt in H end.
    congruence.
  - intros * ? IHf Hred ? _ ? Hinf.
    inversion Hinf; subst; refold.
    match goal with H : [_ |-[ta] _ ▹h _] |- _ => eapply IHf in H end.
    match goal with H : tPrf _ = tPrf _ |- _ => injection H as -> end.
    match goal with H : [P ⤳* tPall _ _] |- _ =>
      unshelve epose proof (whred_det _ _ _ _ _ H Hred) as e; [constructor|constructor|] end.
    injection e as -> ->.
    reflexivity.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  (* Stage OB: observational equality. *)
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros; match goal with H : [_ |-[ta] _ ▹ _] |- _ => inversion H; now subst end.
  - intros * ? IH ?? ? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    eapply IH in H2 ; subst.
    eapply whred_det ; tea.
Qed.

End AlgoTypingDet.


(** ** Small types are large types *)

(** In the generic instance we allow to turn any small type into a type,
while in the definition of algorithmic typing we only allow it when A is a non-canonical
type (in which case it has to be small).
So we need to show admissibility of the more general rule. *)

Section SmallLarge.
  Import DeclarativeTypingProperties AlgorithmicTypingData AlgorithmicTypedConvData BundledTypingData.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de}.

  Lemma algo_typing_small_large Γ A :
    [Γ |-[bn] A : U] ->
    [Γ |-[bn] A].
  Proof.
    enough (BundledTypingInductionConcl
      (fun _ _ => True)
      (fun Γ A t => [Γ |-[de] A ≅ U] -> [Γ |-[al] t])
      (fun Γ A t => A = U -> [Γ |-[al] t])
      (fun _ _ _ => True)) as (?&?&H&?).
    {
      intros [].
      split ; tea.
      eapply H.
      2: reflexivity.
      do 2 (econstructor ; tea).
      now eapply redty_red, red_compl_univ_r.
      constructor.
    }
    eapply BundledTypingInduction.
    all: try solve [
      econstructor |
      intros; econstructor; [intros Hcan; inversion Hcan| econstructor;[now econstructor|now eapply redty_red, red_compl_univ_r|constructor]]|
      intros; match goal with H : [_ |- _ ≅ _] |- _ => unshelve eapply ty_conv_inj in H; try now econstructor; now cbn in H end ].

      intros * ? [IH []] **; subst.
      eapply IH.
      eapply subject_reduction_type ; tea.
      boundary.
  Qed.

End SmallLarge.

(** The shape of the inferred type is the same as that of any type *)

Section InferShape.
  Import DeclarativeTypingProperties AlgorithmicTypingData.
  Context `{ta : tag} `{! ConvType ta}.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de}.

  Hypothesis conv_sound :
    forall Γ A A', [Γ |-[de] A] -> [Γ |-[de] A'] -> [Γ |-[ta] A ≅ A'] -> [Γ |-[de] A ≅ A'].

  Lemma infer_U Γ A T : [Γ |-[de] A : U] -> [Γ |-[ta] A ▹h T] -> T = U.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    destruct H ; cbn in * ; try easy.
    now destruct s.
  Qed.

  Lemma infer_nat Γ A T : [Γ |-[de] A : tNat] -> [Γ |-[ta] A ▹h T] -> T = tNat.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    now destruct H ; cbn in *.
  Qed.

  Lemma infer_empty Γ A T : [Γ |-[de] A : tEmpty] -> [Γ |-[ta] A ▹h T] -> T = tEmpty.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    now destruct H ; cbn in *.
  Qed.

  Lemma infer_prod {gr} Γ A B f T : [Γ |-[de] f : tProd gr A B] -> [Γ |-[ta] f ▹h T] ->
    ∑ A' B', T = tProd gr A' B'.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    destruct H ; cbn in * ; try easy.
    destruct Hal; subst; now do 2 eexists.
  Qed.

  Lemma infer_sig {gr} Γ A B f T : [Γ |-[de] f : tSig gr A B] -> [Γ |-[ta] f ▹h T] ->
    ∑ A' B', T = tSig gr A' B'.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    destruct H ; cbn in * ; try easy.
    destruct Hal; subst; now do 2 eexists.
  Qed.

  Lemma infer_sigW {gr} Γ A B f T : [Γ |-[de] f : tSigW gr A B] -> [Γ |-[ta] f ▹h T] ->
    ∑ A' B', T = tSigW gr A' B'.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    destruct H ; cbn in * ; try easy.
    destruct Hal; subst; now do 2 eexists.
  Qed.

  Lemma infer_list Γ A f T : [Γ |-[de] f : tList A] -> [Γ |-[ta] f ▹h T] ->
    ∑ A', T = tList A'.
  Proof.
    intros Hde [Hal Hal']%dup.
    eapply algo_infer_unique in Hal ; tea.
    2: boundary.
    assert (isType T).
    {
      eapply type_isType.
      1: boundary.
      now inversion Hal'.
    }
    unshelve eapply ty_conv_inj in Hal ; tea.
    1: constructor.
    destruct H ; cbn in * ; try easy.
    all: now eexists.
  Qed.

  Lemma infer_U_ty Γ A T : [Γ |-[de] A] -> [Γ |-[ta] A ▹h T] -> T = U.
  Proof.
    intros Hde Hal.
    inversion Hde ; subst ; refold.
    1-10: inversion Hal as [???? Hal'] ; subst ; refold.
    1-10: inversion Hal' ; subst ; refold.
    1-8: symmetry ; eapply red_whnf ; tea ; constructor.
    now eapply infer_U.
  Qed.

End InferShape.


(** ** Stability of algorithmic typing by context conversion *)

(** Needed for [tProdRec]: the motive and the branch are checked in contexts built from
the inferred type of the scrutinee, which is only convertible to the one used by the
generic typing rule. Conversions are handled through completeness of algorithmic
conversion. *)

Section AlgoTypingCtxConv.
  Import DeclarativeTypingProperties AlgorithmicTypingData AlgorithmicTypedConvData BundledTypingData.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de}
    `{!ConvImplies de al}.

  #[local] Ltac stab := eapply stability; [|eassumption].
  #[local] Ltac trefl := eapply TypeRefl; refold; stab; boundary.
  #[local] Ltac ctxext := eapply conv_ccons; [eassumption|]; trefl.

  (** A proposition convertible to a quantification reduces to one. *)
  Lemma prop_red_pall Γ P A B :
    [Γ |-[de] P ≅ tPall A B : tProp] ->
    ∑ A1 B1, [× [P ⤳* tPall A1 B1], [Γ |-[de] A1 ≅ A] & [Γ,, A1 |-[de] B1 ≅ B : tProp]].
  Proof.
    intros h.
    assert [Γ |-[de] P : tProp] as HP by boundary.
    pose proof (tm_conv_compl _ _ _ _ h) as hal.
    inversion hal as [? ? P' ? Q' ? T' rT rP rQ h']; subst; refold.
    eapply red_whnf in rT as <-; [|constructor].
    eapply red_whnf in rQ as <-; [|constructor].
    inversion h'; subst; refold.
    all: lazymatch goal with
      | H : [_ |-[al] _ ~ _ ▹ _] |- _ =>
        exfalso; eapply algo_conv_wh in H as [_ w]; inversion w
      | rP : [_ ⤳* tPall ?A1 ?B1] |- _ =>
        assert (e : [Γ |-[de] tPall A1 B1 ≅ tPall A B : tProp]) by
          (etransitivity; [symmetry; eapply RedConvTeC, subject_reduction; tea|exact h]);
        eapply (prop_conv_inj _ _ _ PallProp PallProp) in e as [eA eB]; cbn in *;
        do 2 eexists; split; tea
    end.
  Qed.

  Theorem algo_typing_ctx_conv : BundledTypingInductionConcl
    (fun Γ A => forall Γ', [|-[de] Γ' ≅ Γ] -> [Γ' |-[al] A])
    (fun Γ A t => forall Γ', [|-[de] Γ' ≅ Γ] -> ∑ A', [Γ' |-[al] t ▹ A'] × [Γ' |-[de] A' ≅ A])
    (fun Γ A t => forall Γ', [|-[de] Γ' ≅ Γ] ->
      ∑ A', [× [Γ' |-[al] t ▹h A'], isType A' & [Γ' |-[de] A' ≅ A]])
    (fun Γ A t => forall Γ' A', [|-[de] Γ' ≅ Γ] -> [Γ' |-[de] A ≅ A'] -> [Γ' |-[al] t ◃ A']).
  Proof.
    apply BundledTypingInduction.
    (* types *)
    - intros; constructor.
    - intros * ? [IHA HA] ? [IHB HB] HΓ Γ' HΓ'.
      constructor; [now eapply IHA|].
      eapply IHB; ctxext.
    - intros; constructor.
    - intros; constructor.
    - intros * ? [IHA HA] ? [IHB HB] HΓ Γ' HΓ'.
      constructor; [now eapply IHA|].
      eapply IHB; ctxext.
    - intros * ? [IHA HA] ? [IHx Hx] ? [IHy Hy] HΓ Γ' HΓ'.
      constructor; [now eapply IHA|eapply IHx|eapply IHy]; tea.
      all: trefl.
    - intros * ? [IHA HA] ? [IHB HB] HΓ Γ' HΓ'.
      constructor; [now eapply IHA|].
      eapply IHB; ctxext.
    - intros * ? [IHA HA] HΓ Γ' HΓ'.
      constructor; now eapply IHA.
    - intros * ? ? [IH [HA _]] HΓ Γ' HΓ'.
      edestruct IH as [T [hT isT eT]]; tea.
      eapply conv_univ_r in eT as ->; tea.
      now constructor.
    - intros; eapply wfTypePropSort.
    - intros * ? [IHP HP] HΓ Γ' HΓ'.
      eapply wfTypePrf; eapply IHP; tea; trefl.
    (* inference *)
    - intros * Hin HΓ Γ' HΓ'.
      eapply in_ctx_conv_r in Hin as [d [? ?]]; tea.
      eexists; split; [now constructor|eassumption].
    - intros * ? [IHA [HA _]] ? [IHB [HB _]] HΓ Γ' HΓ'.
      edestruct IHA as [T [hT isT eT]]; tea.
      eapply conv_univ_r in eT as ->; tea.
      assert [Γ |-[de] A] by now constructor.
      edestruct IHB as [T' [hT' isT' eT']]; [ctxext|].
      eapply conv_univ_r in eT' as ->; tea.
      eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHt [Ht _]] HΓ Γ' HΓ'.
      assert [Γ' |-[de] A] by (stab; tea).
      edestruct IHt as [B' [hB' eB']]; [ctxext|].
      eexists; split.
      1: econstructor; [now eapply IHA| eassumption].
      eapply TypePiCong; tea.
      now eapply TypeRefl.
    - intros * ? [IHf [Hf _]] ? [IHa Ha] HΓ Γ' HΓ'.
      edestruct IHf as [T [hT isT eT]]; tea.
      eapply conv_prod_r in eT as [A' [B' [-> eA eB]]]; tea.
      assert [Γ' |-[de] a : A] by (stab; tea).
      eexists; split.
      1: econstructor; tea; eapply IHa; tea.
      eapply typing_subst1; tea.
      now eapply TermRefl.
    - intros; eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros; eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHt [Ht _]] HΓ Γ' HΓ'.
      edestruct IHt as [T [hT isT eT]]; tea.
      eapply conv_nat_r in eT as ->; tea.
      eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHn [Hn _]] ? [IHP HP] ? [IHz Hz] ? [IHs Hs] HΓ Γ' HΓ'.
      edestruct IHn as [T [hT isT eT]]; tea.
      eapply conv_nat_r in eT as ->; tea.
      assert [|-[de] Γ',, tNat ≅ Γ,, tNat] by (eapply conv_ccons; [eassumption|]; eapply TypeRefl; constructor; boundary).
      eexists; split.
      1: econstructor; tea.
      + now eapply IHP.
      + eapply IHz; tea; trefl.
      + eapply IHs; tea; trefl.
      + eapply TypeRefl; stab.
        now eapply typing_subst1.
    - intros; eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHe [He _]] ? [IHP HP] HΓ Γ' HΓ'.
      edestruct IHe as [T [hT isT eT]]; tea.
      eapply conv_empty_r in eT as ->; tea.
      assert [|-[de] Γ',, tEmpty ≅ Γ,, tEmpty] by (eapply conv_ccons; [eassumption|]; eapply TypeRefl; constructor; boundary).
      eexists; split.
      1: econstructor; tea.
      + now eapply IHP.
      + eapply TypeRefl; stab.
        now eapply typing_subst1.
    - intros * ? [IHA [HA _]] ? [IHB [HB _]] HΓ Γ' HΓ'.
      edestruct IHA as [T [hT isT eT]]; tea.
      eapply conv_univ_r in eT as ->; tea.
      assert [Γ |-[de] A] by now constructor.
      edestruct IHB as [T' [hT' isT' eT']]; [ctxext|].
      eapply conv_univ_r in eT' as ->; tea.
      eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHB HB] ? [IHa Ha] ? [IHb Hb] HΓ Γ' HΓ'.
      eexists; split.
      1: econstructor; [now eapply IHA|eapply IHB; ctxext|eapply IHa|eapply IHb]; tea.
      1-2: trefl.
      eapply TypeRefl; stab.
      now constructor.
    - intros * ? [IHp [Hp _]] HΓ Γ' HΓ'.
      edestruct IHp as [T [hT isT eT]]; tea.
      eapply conv_sig_r in eT as [A' [B' [-> eA eB]]]; tea.
      eexists; split; [now econstructor|eassumption].
    - intros * ? [IHp [Hp _]] HΓ Γ' HΓ'.
      edestruct IHp as [T [hT isT eT]]; tea.
      pose proof eT as [A' [B' [-> eA eB]]]%conv_sig_r; tea.
      assert [Γ' |-[de] p : tSig gr A' B'] by (eapply wfTermConv; [stab; tea|now eapply TypeSym]).
      eexists; split; [now econstructor|].
      eapply typing_subst1; tea.
      eapply TermRefl; now econstructor.
    - intros * ? [IHA [HA _]] ? [IHx Hx] ? [IHy Hy] HΓ Γ' HΓ'.
      edestruct IHA as [T [hT isT eT]]; tea.
      eapply conv_univ_r in eT as ->; tea.
      assert [Γ |-[de] A] by now constructor.
      eexists; split.
      1: econstructor; [eassumption|eapply IHx|eapply IHy]; tea; trefl.
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHx Hx] ? [IHy Hy] ? [IHp Hp] HΓ Γ' HΓ'.
      eexists; split.
      1: econstructor; [now eapply IHA|eapply IHx|eapply IHy|eapply IHp]; tea; trefl.
      eapply TypeRefl; stab.
      now constructor.
    - intros * ? [IHA HA] ? [IHx Hx] ? [IHP HP] ? [IHhr Hhr] ? [IHy Hy] ? [IHe He] HΓ Γ' HΓ'.
      assert [|-[de] Γ ≅ Γ'] by now symmetry.
      eexists; split.
      1: econstructor; [now eapply IHA|eapply IHx|eapply IHP|eapply IHhr|eapply IHy|eapply IHe]; tea.
      1,3,4,5: trefl.
      + eapply idElimMotiveCtxConv; tea.
        * now eapply TypeRefl.
        * now eapply TermRefl.
      + eapply TypeRefl; stab.
        enough [Γ |-[de] tIdElim A x P hr y e : P[e .: y..]] by boundary.
        now constructor.
    - intros * ? [IHA [HA _]] ? [IHB [HB _]] HΓ Γ' HΓ'.
      edestruct IHA as [T [hT isT eT]]; tea.
      eapply conv_univ_r in eT as ->; tea.
      assert [Γ |-[de] A] by now constructor.
      edestruct IHB as [T' [hT' isT' eT']]; [ctxext|].
      eapply conv_univ_r in eT' as ->; tea.
      eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHB HB] ? [IHa Ha] ? [IHb Hb] HΓ Γ' HΓ'.
      eexists; split.
      1: econstructor; [now eapply IHA|eapply IHB; ctxext|eapply IHa|eapply IHb]; tea.
      1-2: trefl.
      eapply TypeRefl; stab.
      now constructor.
    - intros * ? [IHt [Ht _]] ? [IHC HC] ? [IHu Hu] HΓ Γ' HΓ'.
      assert [Γ |-[de] tSigW gr A B] as [HA HB]%sigW_ty_inv by boundary.
      edestruct IHt as [T [hT isT eT]]; tea.
      pose proof eT as [A' [B' [-> eA eB]]]%conv_sigW_r; tea.
      assert [Γ' |-[de] A] by (stab; tea).
      assert [Γ' |-[de] A'] by boundary.
      assert [|-[de] Γ',, A ≅ Γ,, A] by ctxext.
      assert [Γ',, A |-[de] B] by (stab; tea).
      assert [|-[de] Γ',, A' ≅ Γ',, A] by (eapply conv_ccons; [eapply ctx_refl; boundary|tea]).
      assert [Γ',, A' |-[de] B'] by boundary.
      assert [|-[de] Γ',, tSigW gr A' B' ≅ Γ,, tSigW gr A B] by (eapply conv_ccons; tea).
      assert [|-[de] Γ',, A',, B' ≅ Γ,, A,, B] by (eapply conv_ccons; [eapply conv_ccons|]; tea).
      assert [Γ',, tSigW gr A' B' |-[de] C] by (stab; tea).
      eexists; split.
      1: eapply (infProdRec (A := A') (B := B')); tea.
      + now eapply IHC.
      + eapply IHu; tea.
        eapply TypeSym, prodRecMotive_conv_annot; tea.
        now eapply TypeRefl.
      + eapply TypeRefl; stab.
        now eapply typing_subst1.
    - intros * ? [IHA [HA _]] HΓ Γ' HΓ'.
      edestruct IHA as [T [hT isT eT]]; tea.
      eapply conv_univ_r in eT as ->; tea.
      eexists; split; [now constructor|].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] HΓ Γ' HΓ'.
      eexists; split; [constructor; now eapply IHA|].
      eapply TypeRefl; stab.
      now constructor.
    - intros * ? [IHA HA] ? [IHhd Hhd] ? [IHtl Htl] HΓ Γ' HΓ'.
      assert [Γ |-[de] tList A] by now constructor.
      eexists; split.
      1: econstructor; [now eapply IHA|eapply IHhd|eapply IHtl]; tea; trefl.
      eapply TypeRefl; stab.
      now constructor.
    - intros * ? [IHA HA] ? [IHP HP] ? [IHhn Hhn] ? [IHhc Hhc] ? [IHl Hl] HΓ Γ' HΓ'.
      assert [Γ |-[de] tList A] by now constructor.
      assert [|-[de] Γ',, tList A ≅ Γ,, tList A] by ctxext.
      eexists; split.
      1: econstructor; [now eapply IHA|now eapply IHP|eapply IHhn|eapply IHhc|eapply IHl]; tea; trefl.
      eapply TypeRefl; stab.
      enough [Γ |-[de] tListElim gp gq gr A P hn hc l : P[l..]] by boundary.
      now constructor.
    - intros * ? [IHP HP] HΓ Γ' HΓ'.
      eexists; split.
      1: eapply infPrf; eapply IHP; tea; trefl.
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHB HB] HΓ Γ' HΓ'.
      assert [|-[de] Γ',, A ≅ Γ,, A] by ctxext.
      eexists; split.
      1: eapply infPall; [now eapply IHA|eapply IHB; tea; trefl].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHt [Ht _]] HΓ Γ' HΓ'.
      assert [|-[de] Γ',, A ≅ Γ,, A] by ctxext.
      edestruct IHt as [T [hT isT eT]]; tea.
      eapply TypeSym, conv_prf_l in eT as [P' [-> eP]]; tea.
      assert [Γ' |-[de] A] by (stab; tea).
      eexists; split.
      1: eapply infPlam; [now eapply IHA|exact hT].
      eapply TypePrfCong, TermPallCong; tea.
      + now eapply TypeRefl.
      + now eapply TermSym.
    - intros * ? [IHf [Hf _]] Hred ? [IHa Ha] HΓ Γ' HΓ'.
      edestruct IHf as [T [hT isT eT]]; tea.
      eapply TypeSym, conv_prf_l in eT as [P' [-> eP]]; tea.
      assert (HP : [Γ |-[de] P : tProp]) by (eapply prf_ty_inv; boundary).
      assert (HPconv : [Γ |-[de] P ≅ tPall A B : tProp])
        by (eapply RedConvTeC, subject_reduction; tea).
      assert (h : [Γ' |-[de] P' ≅ tPall A B : tProp]).
      { eapply TermTrans; [eapply TermSym; exact eP|]. stab; tea. }
      destruct (prop_red_pall _ _ _ _ h) as (A1&B1&[r1 eA1 eB1]).
      assert [Γ |-[de] tPall A B : tProp] as (?&[? HA HB]&?)%termGen' by boundary.
      assert [Γ' |-[de] A] by (stab; tea).
      eexists; split.
      1: eapply infPapp; [exact hT|exact r1|eapply IHa; tea; now eapply TypeSym].
      eapply TypePrfCong.
      replace tProp with tProp[a..] by reflexivity.
      eapply typing_subst1; [|exact eB1].
      eapply TermRefl, wfTermConv; [stab; tea|now eapply TypeSym].
    - intros * ? [IHA HA] ? [IHe He] HΓ Γ' HΓ'.
      assert [Γ' |-[de] A] by (stab; tea).
      eexists; split.
      1: eapply infPAbsurd; [now eapply IHA|eapply IHe; tea; trefl].
      now eapply TypeRefl.
    (* Stage OB: observational equality. *)
    - intros * ? [IHA HA] ? [IHa Ha] ? [IHb Hb] HΓ Γ' HΓ'.
      eexists; split.
      1: eapply infEq; [now eapply IHA|eapply IHa|eapply IHb]; tea; trefl.
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHB HB] HΓ Γ' HΓ'.
      eexists; split.
      1: eapply infEqTy; [now eapply IHA|now eapply IHB].
      eapply TypeRefl; constructor; boundary.
    - intros * ? [IHA HA] ? [IHa Ha] HΓ Γ' HΓ'.
      eexists; split.
      1: eapply infEqRefl; [now eapply IHA|eapply IHa; tea; trefl].
      eapply TypeRefl; stab.
      enough [Γ |-[de] tEqRefl A a : tPrf (tEq A a a)] by boundary.
      now constructor.
    - intros * ? [IHA HA] HΓ Γ' HΓ'.
      eexists; split.
      1: eapply infEqTyRefl; now eapply IHA.
      eapply TypeRefl; stab.
      enough [Γ |-[de] tEqTyRefl A : tPrf (tEqTy A A)] by boundary.
      now constructor.
    - intros * ? [IHA HA] ? [IHa Ha] ? [IHP HP] ? [IHb Hb] ? [IHe He] ? [IHd Hd] HΓ Γ' HΓ'.
      assert [|-[de] Γ',, A ≅ Γ,, A] by ctxext.
      eexists; split.
      1: eapply infEqTransp;
        [now eapply IHA|eapply IHa|eapply IHP|eapply IHb|eapply IHe|eapply IHd]; tea; trefl.
      eapply TypeRefl; stab.
      enough [Γ |-[de] tEqTransp A a P b e d : tPrf P[b..]] by boundary.
      now constructor.
    - intros * ? [IHA HA] ? [IHB HB] ? [IHe He] ? [IHt Ht] HΓ Γ' HΓ'.
      eexists; split.
      1: eapply infCast; [now eapply IHA|now eapply IHB|eapply IHe|eapply IHt]; tea; trefl.
      eapply TypeRefl; stab; tea.
    (* reduction and checking *)
    - intros * ? [IH [Ht _]] Hred Hwh HΓ Γ' HΓ'.
      edestruct IH as [A'' [hA'' eA'']]; tea.
      assert [Γ |-[de] A] by boundary.
      assert [Γ |-[de] A ≅ A'] as eAA' by (eapply RedConvTyC, subject_reduction_type; tea).
      assert [Γ' |-[de] A'' ≅ A'] as HconvA'.
      {
        eapply TypeTrans; tea.
        stab; tea.
      }
      assert [Γ' |-[de] A'] by boundary.
      pose proof (TypeSym HconvA') as [A3 [Hred3 isT3]]%red_ty_complete_l.
      2: eapply type_isType; tea.
      exists A3; split.
      + econstructor; [eassumption| now eapply redty_red| now eapply isType_whnf].
      + eassumption.
      + eapply TypeTrans; [|eassumption].
        eapply TypeSym, RedConvTyC; tea.
    - intros * ? [IH [Ht _]] Hconv HΓ HA' Γ' A'' HΓ' eA''.
      edestruct IH as [A0 [hA0 eA0]]; tea.
      econstructor; tea.
      eapply ty_conv_compl.
      eapply TypeTrans; [eassumption|].
      eapply TypeTrans; [|eassumption].
      stab.
      eapply algo_conv_sound_ty; tea.
      boundary.
  Qed.

End AlgoTypingCtxConv.

Import BundledIntermediateData IntermediateTypingProperties.

(** ** Instance *)
(** Equipped with the equivalence of declarative and algorithmic conversion,
we easily derive our third instance. *)

Module AlgorithmicTypingProperties.
  Import AlgorithmicTypedConvData DeclarativeTypingProperties.
  Export BundledTypingData AlgorithmicConvProperties.

  #[local] Ltac intros_bn :=
    intros ;
    repeat match goal with | H : context [bn] |- _ => destruct H end ;
    econstructor ; try assumption.

  #[export, refine] Instance WfCtxAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    WfContextProperties (ta := bn) := {}.
  Proof.
    1-8: intros_bn.
    - now do 2 constructor.
    - constructor ; tea.
      now apply algo_typing_sound.
  Qed.

  #[export, refine] Instance WfTypeAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} `{!ConvImplies de al}:
    WfTypeProperties (ta := bn) := {}.
  Proof.
    all: cycle -1.
    1: intros; now eapply algo_typing_small_large.
    1: intros_bn; eapply algo_typing_wk ; tea ; intros ; now eapply algo_conv_wk.
    1-3: intros_bn; now econstructor.
    1: intros_bn; econstructor; tea; econstructor ; tea; now eapply ty_conv_compl.
    1: intros_bn; now econstructor.
    1: intros_bn; now econstructor.
    intros_bn.
    all: first [now eapply wfTypePropSort | now eapply wfTypeProp].
  Qed.

  #[export, refine] Instance TypingAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} `{!ConvImplies de al}:
    TypingProperties (ta := bn) := {}.
  Proof.
    - intros_bn.
      + now eapply algo_typing_wk; tea ; intros ; now eapply algo_conv_wk.
      + gen_typing.
    - intros_bn.
      + now econstructor.
      + constructor.
        now eapply in_ctx_wf.
    - intros_bn.
      + do 2 econstructor ; tea.
        all: try constructor.
        all: now eapply (redty_red (ta := de)), red_compl_univ_r.
      + now do 2 econstructor.
    - intros_bn.
      + now econstructor.
      + econstructor ; tea.
        2: econstructor.
        all: boundary.
    - intros * [? ? ? (?&?&[])%red_compl_prod_r] [].
      esplit ; tea.
      + do 2 econstructor ; tea.
        1: now eapply (redty_red (ta := de)).
        1: constructor.
        eapply ty_conv_compl.
        now etransitivity.
      + eapply typing_subst1 ; tea.
        econstructor.
        now eapply inf_conv_decl.
    - intros_bn.
      1: now econstructor.
      now do 2 econstructor.
    - intros_bn.
      1: now econstructor.
      now do 2 econstructor.
    - intros_bn.
      + do 2 econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_nat_r.
      + now do 2 econstructor.
    - intros_bn.
      1: econstructor ; tea.
      + econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_nat_r.
      + econstructor ; tea.
        now eapply ty_conv_compl.
      + econstructor ; tea.
        now eapply ty_conv_compl.
      + econstructor.
        eapply typing_subst1.
        1: eauto using inf_conv_decl.
        now eapply algo_typing_sound.
    - intros_bn.
      1: econstructor.
      gen_typing.
    - intros_bn.
      1: econstructor ; tea.
      + econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_empty_r.
      + econstructor.
        eapply typing_subst1.
        1: eauto using inf_conv_decl.
        now eapply algo_typing_sound.
    - intros_bn.
      1: do 2 econstructor; tea ; try constructor.
      1,2: now eapply (redty_red (ta:=de)), red_compl_univ_r.
      gen_typing.
    - intros_bn.
      1: do 2 (econstructor; tea); now eapply ty_conv_compl.
      econstructor.
      2,3: eapply TypeRefl; refold.
      1,2: boundary.
      now eapply algo_typing_sound.
    - intros * [].
      pose proof bun_inf_conv_conv as [?[?[]]]%red_compl_sig_r .
      econstructor; tea.
      do 2 econstructor; tea.
      2: constructor.
      now eapply (redty_red (ta:=de)).
    - intros * [].
      pose proof bun_inf_conv_conv as [?[?[]]]%red_compl_sig_r .
      econstructor; tea.
      1: do 2 econstructor; tea; [now eapply (redty_red (ta:=de))|constructor].
      eapply typing_subst1; tea.
      eapply TermConv; refold ; [|now symmetry].
      econstructor. eapply TermRefl.
      now eapply inf_conv_decl.
    - intros_bn.
      + econstructor; tea.
        2,3: econstructor ; tea; now eapply ty_conv_compl.
        econstructor; tea; [now eapply red_compl_univ_r|constructor].
      + now do 2 econstructor.
    - intros * tyA tyx tyy typ.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tyx as ?%bn_typing_sound.
      pose proof tyy as ?%bn_typing_sound.
      pose proof typ as ?%bn_typing_sound.
      destruct tyA, tyx, tyy, typ.
      econstructor; [assumption| |].
      + eapply infRefl; tea.
        all: econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; now eapply DeclarativeTyping.wftTypeId.
    - intros * tyA tyx tyP tyhr tyy tye.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tyx as ?%bn_typing_sound.
      pose proof tyP as ?%bn_alg_typing_sound.
      pose proof tyhr as ?%bn_typing_sound.
      pose proof tyy as ?%bn_typing_sound.
      pose proof tye as ?%bn_typing_sound.
      destruct tyA, tyx, tyP, tyhr, tyy, tye.
      econstructor; tea.
      + econstructor; tea; econstructor; tea.
        all: now eapply ty_conv_compl.
      + econstructor; eapply typing_subst2; tea.
        cbn; now rewrite 2!wk1_ren_on, 2!shift_one_eq.
    - intros_bn.
      1: do 2 econstructor; tea ; try constructor.
      1,2: now eapply (redty_red (ta:=de)), red_compl_univ_r.
      gen_typing.
    - intros_bn.
      1: do 2 (econstructor; tea); now eapply ty_conv_compl.
      econstructor.
      2,3: eapply TypeRefl; refold.
      1,2: boundary.
      now eapply algo_typing_sound.
    - intros * tyA tyB tyC tyt tyu.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tyB as ?%bn_alg_typing_sound.
      pose proof tyC as ?%bn_alg_typing_sound.
      pose proof tyt as ?%bn_typing_sound.
      pose proof tyu as ?%bn_typing_sound.
      assert [|-[de] Γ] by boundary.
      destruct tyt as [? T inft convt].
      pose proof convt as (A1&B1&[redT eA eB])%red_compl_sigW_r.
      assert [Γ |-[de] tSigW gr A1 B1 ≅ tSigW gr A B] as eΣ.
      { eapply TypeTrans; [eapply TypeSym, RedConvTyC; tea | tea]. }
      assert [Γ |-[de] A1] by boundary.
      assert [Γ,, A1 |-[de] B1] by boundary.
      assert [|-[de] Γ,, A1,, B1 ≅ Γ,, A,, B] as ectx.
      { eapply conv_ccons; [eapply conv_ccons; [now eapply ctx_refl| exact eA] | exact eB]. }
      destruct tyu as [? U' infu convu].
      econstructor; tea.
      + eapply (infProdRec (A := A1) (B := B1)).
        * econstructor; [eassumption| now eapply (redty_red (ta:=de)) | constructor].
        * eapply (fst algo_typing_ctx_conv); [exact tyC|].
          eapply conv_ccons; [now eapply ctx_refl|exact eΣ].
        * assert (CheckBun (Γ,, A,, B) (prodRecMotive gr A B C) u) as cu.
          { econstructor; [eassumption| now eapply prodRecMotive_ty |].
            econstructor; [exact infu| now eapply ty_conv_compl]. }
          eapply (snd (snd (snd algo_typing_ctx_conv))); [exact cu|exact ectx|].
          eapply stability; [|exact ectx].
          eapply prodRecMotive_conv_annot; tea.
          1: now eapply TypeSym.
          now eapply TypeRefl.
      + eapply TypeRefl; refold.
        now eapply typing_subst1.
    - intros_bn.
      + econstructor.
        econstructor; tea; [now eapply (redty_red (ta:=de)), red_compl_univ_r|constructor].
      + now do 2 econstructor.
    - intros_bn.
      1: now econstructor.
      eapply TypeRefl; constructor; now eapply algo_typing_sound.
    - intros * tyA tyhd tytl.
      pose proof tyA as ?%bn_alg_typing_sound.
      destruct tyA, tyhd, tytl.
      econstructor; [assumption| |].
      + eapply infCons; tea.
        all: econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; now econstructor.
    - intros * tyA tyP tyhn tyhc tyl.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tyP as ?%bn_alg_typing_sound.
      pose proof tyhn as ?%bn_typing_sound.
      pose proof tyhc as ?%bn_typing_sound.
      pose proof tyl as ?%bn_typing_sound.
      destruct tyA, tyP, tyhn, tyhc, tyl.
      econstructor; [assumption| |].
      + eapply infListElim; tea.
        all: econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; refold.
        now eapply typing_subst1.
    - intros * tyP.
      destruct tyP.
      econstructor; [assumption| |].
      + eapply infPrf.
        econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; now econstructor.
    - intros * tyA tyB.
      pose proof tyA as ?%bn_alg_typing_sound.
      destruct tyA, tyB.
      econstructor; [assumption| |].
      + eapply infPall; tea.
        econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; now econstructor.
    - intros * tyA tyB tyt.
      pose proof tyA as ?%bn_alg_typing_sound.
      destruct tyA, tyB, tyt as [? T inft convt].
      pose proof (TypeSym convt) as (P'&[redT eP])%red_compl_prf_l.
      econstructor; [assumption| |].
      + eapply infPlam; tea.
        econstructor; [exact inft| now eapply (redty_red (ta := de)) | constructor].
      + eapply TypePrfCong, TermPallCong; tea.
        * now eapply TypeRefl.
        * now eapply TermSym.
    - intros * tyA tyB tyf tya.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tya as ?%bn_typing_sound.
      destruct tyA, tyB, tyf as [? T inff convf], tya as [? Ta infa conva].
      pose proof (TypeSym convf) as (P'&[redT eP])%red_compl_prf_l.
      destruct (prop_red_pall Γ P' A B) as (A1&B1&[r1 eA1 eB1]).
      1: now eapply TermSym.
      assert [Γ |-[de] a : A1] by (eapply wfTermConv; [eassumption|now eapply TypeSym]).
      econstructor; [assumption| |].
      + eapply infPapp; [|exact r1|].
        * econstructor; [exact inff| now eapply (redty_red (ta := de)) | constructor].
        * econstructor; [exact infa|].
          eapply ty_conv_compl, TypeTrans; [exact conva|now eapply TypeSym].
      + eapply TypePrfCong.
        replace tProp with tProp[a..] by reflexivity.
        eapply typing_subst1; [|exact eB1].
        now eapply TermRefl.
    - intros * tyA tye.
      pose proof tyA as ?%bn_alg_typing_sound.
      destruct tyA, tye.
      econstructor; [assumption| |].
      + eapply infPAbsurd; tea.
        econstructor; tea; now eapply ty_conv_compl.
      + now eapply TypeRefl.
    - intros_bn.
      1: eassumption.
      etransitivity ; tea.
      symmetry.
      eapply RedConvTyC, subject_reduction_type ; tea.
      now eapply algo_typing_sound.
    - intros_bn.
      1: eassumption.
      etransitivity ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
    (* Stage OB: observational equality. *)
    - intros * tyA tya tyb.
      destruct tyA, tya, tyb.
      econstructor; [assumption| |].
      + eapply infEq; tea.
        all: econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; now econstructor.
    - intros * tyA tyB.
      destruct tyA, tyB.
      econstructor; [assumption| |].
      + now eapply infEqTy.
      + eapply TypeRefl; now econstructor.
    - intros * tyA tya.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tya as ?%bn_typing_sound.
      destruct tyA, tya.
      econstructor; [assumption| |].
      + eapply infEqRefl; tea.
        econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; refold.
        enough [Γ |-[de] tEqRefl A a : tPrf (tEq A a a)] by boundary.
        now eapply wfTermEqRefl.
    - intros * tyA.
      pose proof tyA as ?%bn_alg_typing_sound.
      destruct tyA.
      econstructor; [assumption| |].
      + now eapply infEqTyRefl.
      + eapply TypeRefl; refold.
        enough [Γ |-[de] tEqTyRefl A : tPrf (tEqTy A A)] by boundary.
        now eapply wfTermEqTyRefl.
    - intros * tyA tya tyP tyb tye tyd.
      pose proof tyA as ?%bn_alg_typing_sound.
      pose proof tya as ?%bn_typing_sound.
      pose proof tyP as ?%bn_typing_sound.
      pose proof tyb as ?%bn_typing_sound.
      pose proof tye as ?%bn_typing_sound.
      pose proof tyd as ?%bn_typing_sound.
      destruct tyA, tya, tyP, tyb, tye, tyd.
      econstructor; [assumption| |].
      + eapply infEqTransp; tea.
        all: econstructor; tea; now eapply ty_conv_compl.
      + eapply TypeRefl; refold.
        enough [Γ |-[de] tEqTransp A a P b e d : tPrf P[b..]] by boundary.
        now eapply wfTermEqTransp.
    - intros * tyA tyB tye tyt.
      pose proof tyB as ?%bn_alg_typing_sound.
      destruct tyA, tyB, tye, tyt.
      econstructor; [assumption| |].
      + eapply infCast; tea.
        all: econstructor; tea; now eapply ty_conv_compl.
      + now eapply TypeRefl.
    - intros * tye [? tyP r].
      pose proof tyP as hP%bn_typing_sound.
      destruct tye.
      econstructor; [assumption|eassumption|].
      etransitivity; [eassumption|].
      eapply TypePrfCong, RedConvTeC, subject_reduction; tea.
  Qed.

  (** Stage OB: helpers for the reductions below. The redex is typed with the bundled typing
    rules above; its reduction comes from the declarative instance. *)
  Section BnRedHelpers.
    Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
      `{!PropConstructorsInj de} `{!ConvImplies de al}.

    Lemma bn_wft_sound Γ A : [Γ |-[bn] A] -> [Γ |-[de] A].
    Proof.
      intros []; now eapply algo_typing_sound.
    Qed.

    Lemma bn_redtm_sound Γ A t u : [Γ |-[bn] t ⤳* u : A] -> [Γ |-[de] t ⤳* u : A].
    Proof.
      intros [? h r]; eapply subject_reduction; [now eapply bn_typing_sound|exact r].
    Qed.

    Lemma bn_redty_sound Γ A B : [Γ |-[bn] A ⤳* B] -> [Γ |-[de] A ⤳* B].
    Proof.
      intros [? h r]; eapply subject_reduction_type; [now eapply algo_typing_sound|exact r].
    Qed.

    Lemma bn_red_src Γ A t u : [Γ |-[bn] t ⤳* u : A] -> [Γ |-[bn] t : A].
    Proof.
      now intros [].
    Qed.

    Lemma bn_redty_src Γ A B : [Γ |-[bn] A ⤳* B] -> [Γ |-[bn] A].
    Proof.
      intros []; now econstructor.
    Qed.

    Lemma bn_red_of_de Γ A t u :
      [Γ |-[bn] t : A] -> [Γ |-[de] t ⤳* u : A] -> [Γ |-[bn] t ⤳* u : A].
    Proof.
      intros h r; econstructor; [now destruct h|exact h|now eapply redtm_sound].
    Qed.

    (** Bundled typing changes its type along a declarative conversion. *)
    Lemma bn_ty_conv_de Γ t A B : [Γ |-[bn] t : A] -> [Γ |-[de] A ≅ B] -> [Γ |-[bn] t : B].
    Proof.
      intros [] e; econstructor; tea; etransitivity; tea.
    Qed.

    Lemma bn_nil_conv Γ A A0 :
      [Γ |-[bn] A0] -> [Γ |-[de] A ≅ A0] -> [Γ |-[bn] tNil A0 : tList A].
    Proof.
      intros hA0 e.
      eapply bn_ty_conv_de; [now eapply ty_nil|now eapply TypeSym, TypeListCong].
    Qed.

    Lemma bn_cons_conv Γ A A0 h t :
      [Γ |-[bn] A0] -> [Γ |-[de] A ≅ A0] -> [Γ |-[bn] h : A] -> [Γ |-[bn] t : tList A] ->
      [Γ |-[bn] tCons A0 h t : tList A].
    Proof.
      intros hA0 e hh ht.
      eapply bn_ty_conv_de; [eapply ty_cons|].
      - exact hA0.
      - eapply bn_ty_conv_de; [exact hh|exact e].
      - eapply bn_ty_conv_de; [exact ht|now eapply TypeListCong].
      - now eapply TypeSym, TypeListCong.
    Qed.

    Lemma bn_pairW_conv Γ gr A B A0 B0 a b :
      [Γ |-[bn] A0] -> [Γ,, A0 |-[bn] B0] -> [Γ |-[de] tSigW gr A B ≅ tSigW gr A0 B0] ->
      [Γ |-[bn] a : A0] -> [Γ |-[bn] b : B0[a..]] ->
      [Γ |-[bn] tPairW gr A0 B0 a b : tSigW gr A B].
    Proof.
      intros hA0 hB0 e ha hb.
      eapply bn_ty_conv_de; [now eapply ty_pairW|now eapply TypeSym].
    Qed.

    Lemma bn_refl_conv Γ A x y A0 x0 y0 p :
      [Γ |-[de] A] -> [Γ |-[bn] A0] -> [Γ |-[bn] x0 : A] -> [Γ |-[bn] y0 : A] ->
      [Γ |-[de] A ≅ A0] -> [Γ |-[de] x ≅ x0 : A] -> [Γ |-[de] y ≅ y0 : A] ->
      [Γ |-[bn] p : tPrf (tEq A x y)] ->
      [Γ |-[bn] tRefl A0 x0 y0 p : tId A x y].
    Proof.
      intros hA hA0 hx0 hy0 e ex ey hp.
      eapply bn_ty_conv_de; [eapply ty_refl|].
      - exact hA0.
      - eapply bn_ty_conv_de; [exact hx0|exact e].
      - eapply bn_ty_conv_de; [exact hy0|exact e].
      - eapply bn_ty_conv_de; [exact hp|].
        eapply TypePrfCong, TermEqCong; tea.
      - eapply TypeSym, TypeIdCong; tea.
    Qed.

  End BnRedHelpers.

  (** Adds the declarative counterpart of every bundled hypothesis, keeping the original. *)
  Ltac bn_prep :=
    repeat match goal with
    | H : [|-[bn] ?Γ] |- _ =>
        tryif (match goal with _ : [|-[de] Γ] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof (bn_wf_ctx _ H) as h)
    | H : [?Γ |-[bn] ?A] |- _ =>
        tryif (match goal with _ : [Γ |-[de] A] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof (bn_wft_sound _ _ H) as h)
    | H : [?Γ |-[bn] ?t : ?A] |- _ =>
        tryif (match goal with _ : [Γ |-[de] t : A] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof H as h%bn_typing_sound)
    | H : [?Γ |-[bn] ?A ≅ ?B] |- _ =>
        tryif (match goal with _ : [Γ |-[de] A ≅ B] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof H as h%bn_conv_sound)
    | H : [?Γ |-[bn] ?t ≅ ?u : ?A] |- _ =>
        tryif (match goal with _ : [Γ |-[de] t ≅ u : A] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof H as h%bn_conv_sound)
    | H : [?Γ |-[bn] ?t ⤳* ?u : ?A] |- _ =>
        tryif (match goal with _ : [Γ |-[de] t ⤳* u : A] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof (bn_redtm_sound _ _ _ _ H) as h)
    | H : [?Γ |-[bn] ?A ⤳* ?B] |- _ =>
        tryif (match goal with _ : [Γ |-[de] A ⤳* B] |- _ => idtac end) then fail
        else (let h := fresh "d" in pose proof (bn_redty_sound _ _ _ H) as h)
    end.

  Ltac bn_wfc :=
    first [ assumption
          | eapply wfc_ty; eassumption
          | eapply wfc_wft; eassumption
          | eapply wfc_redtm; eassumption
          | eapply wfc_redty; eassumption ].

  (** Bundled typing of the arguments of a redex. *)
  Ltac bn_arg :=
    first [ eassumption
          | eapply bn_red_src; eassumption
          | eapply ty_zero; bn_wfc
          | eapply ty_succ; eassumption
          | eapply bn_pairW_conv; eassumption
          | eapply bn_nil_conv; eassumption
          | eapply bn_cons_conv; eassumption
          | eapply bn_refl_conv; eassumption ].

  Ltac bn_tyarg :=
    first [ eassumption
          | eapply bn_redty_src; eassumption
          | eapply wft_U; bn_wfc
          | eapply wft_propsort; bn_wfc
          | eapply wft_term, ty_nat; bn_wfc
          | eapply wft_term, ty_empty; bn_wfc
          | eapply wft_term, ty_prf; eassumption
          | eapply wft_Id; eassumption
          | eapply wft_prod; eassumption
          | eapply wft_sig; eassumption
          | eapply wft_sigW; eassumption
          | eapply wft_list; eassumption ].

  Ltac bn_lhs :=
    first [ eapply ty_eq; [bn_tyarg|bn_arg|bn_arg]
          | eapply ty_eqty; [bn_tyarg|bn_tyarg]
          | eapply ty_cast; [bn_tyarg|bn_tyarg|bn_arg|bn_arg] ].

  #[export, refine] Instance RedTermAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} `{!ConvImplies de al}:
    RedTermProperties (ta := bn) := {}.
  Proof.
    - intros_bn.
      2: now apply credalg_wk.
      econstructor ; tea.
      1: now eapply algo_typing_wk; tea ; intros ; now eapply algo_conv_wk.
      now eapply typing_wk.
    - intros * [? []]; assumption.
    - now intros * [].
    - intros_bn.
      2: apply redalg_one_step; now constructor.
      econstructor ; tea.
      + econstructor.
        1: now do 2 econstructor.
        econstructor ; tea.
        now eapply ty_conv_compl.
      + eapply typing_subst1 ; tea.
        econstructor.
        now eapply inf_conv_decl.
    - intros * HP Hz Hs.
      assert [|-[de] Γ] by (destruct Hz ; boundary).
      split ; tea.
      + eapply ty_natElim ; tea.
        econstructor ; tea.
        1: econstructor.
        now do 2 econstructor.
      + apply redalg_one_step ; now constructor.
    - intros * HP Hz Hs [].
      assert [|-[de] Γ] by (destruct Hz ; boundary).
      split ; tea.
      + eapply ty_natElim ; tea.
        econstructor.
        * eassumption.
        * do 2 econstructor ; tea.
          2: now constructor.
          now eapply (redty_red (ta := de)), red_compl_nat_r.
        * now do 2 econstructor.
      + apply redalg_one_step; now constructor.
    - intros_bn.
      + eapply red_compl_prod_r in bun_inf_conv_conv0 as (?&?&[]).
        econstructor ; tea.
        1: econstructor.
        * econstructor ; tea.
          2: now constructor.
          now eapply (redty_red (ta := de)).
        * econstructor ; tea.
          eapply ty_conv_compl ; now etransitivity.
        * eapply typing_subst1 ; tea.
          econstructor.
          now eapply inf_conv_decl.
      + now apply redalg_app.
    - intros * [] [] [] [? []].
      assert [Γ |-[al] n ▹h tNat].
      {
        econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_nat_r.
      }
      split ; tea.
      1: econstructor ; tea.
      1: econstructor ; tea.
      + econstructor ; tea.
        now eapply ty_conv_compl.
      + econstructor ; tea.
        now eapply ty_conv_compl.
      + econstructor.
        eapply typing_subst1.
        all: eapply algo_typing_sound ; tea.
        2: now econstructor.
        econstructor ; tea.
        now eapply ty_conv_compl.
      + now apply redalg_natElim.
    - intros * [] [?[]].
      assert [Γ |-[al] n ▹h tEmpty].
      {
        econstructor ; tea.
        2: now constructor.
        now eapply (redty_red (ta := de)), red_compl_empty_r.
      }
      split ; tea.
      1: econstructor ; tea.
      1: econstructor ; tea.
      + econstructor.
        eapply typing_subst1.
        all: eapply algo_typing_sound ; tea.
        2: now econstructor.
        econstructor ; tea.
        now eapply ty_conv_compl.
      + now apply redalg_natEmpty.
    - intros_bn.
      2: econstructor; [|reflexivity]; now constructor.
      econstructor.
      1: tea.
      2: eapply TypeRefl; refold; now boundary.
      do 2 econstructor.
      1: do 2 (econstructor; tea); now eapply ty_conv_compl.
      2: now constructor.
      reflexivity.
    - intros * [? []].
      pose proof bun_inf_conv_conv as [?[?[]]]%red_compl_sig_r.
      econstructor; tea.
      2: now apply redalg_fst.
      econstructor; tea.
      do 2 econstructor; tea; [now eapply (redty_red (ta:=de))|now constructor].
    - intros_bn.
      2: econstructor; [|reflexivity]; now constructor.
      econstructor.
      1: tea.
      + do 2 econstructor.
        2: reflexivity.
        2: now constructor.
        do 2 (econstructor; tea); now eapply ty_conv_compl.
      + eapply TypeRefl; eapply typing_subst1.
        2: now eapply algo_typing_sound.
        do 2 econstructor.
        * boundary.
        * now eapply algo_typing_sound.
        * now eapply inf_conv_decl.
        * now eapply inf_conv_decl.
    - intros * [? []].
      pose proof bun_inf_conv_conv as [?[?[]]]%red_compl_sig_r.
      econstructor; tea.
      2: now apply redalg_snd.
      econstructor; tea.
      1: do 2 econstructor; tea; [now eapply (redty_red (ta:=de))|now constructor].
      eapply typing_subst1 ; tea.
      eapply TermRefl; eapply wfTermConv; refold; [|now symmetry].
      econstructor; now eapply inf_conv_decl.
    - intros; bn_prep; apply bn_red_of_de.
      + eapply ty_IdElim; tea.
        eapply bn_refl_conv; tea.
      + eapply (redtm_idElimRefl (ta := de)); tea.
    - intros * tyA tyx tyP tyhr tyy [? tye].
      pose proof tyP as ?%bn_alg_typing_sound.
      pose proof tyy as ?%bn_typing_sound.
      pose proof tye as ?%bn_typing_sound.
      revert tyA tyx tyP tyhr tyy tye; intros_bn.
      2: now eapply redalg_idElim.
      econstructor; tea.
      + econstructor; tea; econstructor; tea.
        all: now eapply ty_conv_compl.
      + econstructor; eapply typing_subst2; tea.
        cbn; now rewrite 2!wk1_ren_on, 2!shift_one_eq.
    - intros * tyA tyB tyC tyA' tyB' convΣ tya tyb tya' tyb' tyu.
      assert [Γ |-[bn] tPairW gr A' B' a b : tSigW gr A B] as typ.
      { eapply ty_conv; [now eapply ty_pairW|now symmetry]. }
      econstructor.
      + now destruct tyA.
      + exact (ty_prodRec tyA tyB tyC typ tyu).
      + eapply redalg_one_step; constructor.
    - intros * tyA tyB tyC [? tyt redt] tyu.
      econstructor.
      + now destruct tyA.
      + exact (ty_prodRec tyA tyB tyC tyt tyu).
      + now eapply redalg_prodRec.
    - intros * tyA tyP tyhn tyhc tyA' convA.
      assert [Γ |-[bn] tNil A' : tList A] as tyl.
      { eapply ty_conv; [now eapply ty_nil|].
        eapply convty_list; now symmetry. }
      econstructor.
      + now destruct tyA.
      + exact (ty_listElim tyA tyP tyhn tyhc tyl).
      + eapply redalg_one_step; constructor.
    - intros * tyA tyP tyhn tyhc tyA' convA tyhd tytl.
      assert [Γ |-[bn] hd : A'] as tyhd' by (eapply ty_conv; [exact tyhd|exact convA]).
      assert [Γ |-[bn] tl : tList A'] as tytl' by (eapply ty_conv; [exact tytl|now eapply convty_list]).
      assert [Γ |-[bn] tCons A' hd tl : tList A] as tyl.
      { eapply ty_conv; [now eapply ty_cons|].
        eapply convty_list; now symmetry. }
      econstructor.
      + now destruct tyA.
      + exact (ty_listElim tyA tyP tyhn tyhc tyl).
      + eapply redalg_one_step; constructor.
    - intros * tyA tyP tyhn tyhc [? tyl redl].
      econstructor.
      + now destruct tyA.
      + exact (ty_listElim tyA tyP tyhn tyhc tyl).
      + now eapply redalg_listElim.
    - intros_bn.
      eapply algo_conv_sound in bun_conv_ty ; tea.
      econstructor ; tea.
      now etransitivity.
    - intros_bn.
      all: now econstructor.
    - red. intros_bn.
      2: now etransitivity.
      now econstructor.
    (* Stage OB: reductions of [tEq], [tEqTy] and [tCast]. *)
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eq (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqUniv (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqProp (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqPrf (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqEmpty (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqId (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqPi (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqSig (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatL (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatZeroR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatSuccR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatZZ (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatZS (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatSZ (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqNatSS (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListL (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListNilR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListConsR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListNN (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListNC (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListCN (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqListCC (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqSigWL (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqSigWR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqSigWPair (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqTyL (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqTyR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_eqTyHead (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castL (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castR (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castNe (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castUniv (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castNat (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castEmpty (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castProp (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castPrf (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castPi (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castSig (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castSigWSubst (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castSigWPair (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castListSubst (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castListNil (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castListCons (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castIdSubst (ta := de)); tea].
    - intros; bn_prep; apply bn_red_of_de; [bn_lhs|eapply (redtm_castIdRefl (ta := de)); tea].
  Qed.

  #[export, refine] Instance RedTypeAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    RedTypeProperties (ta := bn) := {}.
  Proof.
    - intros_bn.
      1: now apply algo_typing_wk; tea ; intros ; now eapply algo_conv_wk.
      now apply credalg_wk.
    - intros * []; assumption.
    - now intros_bn.
    - intros * [?[]%algo_typing_small_large].
      now econstructor.
    - intros_bn.
      now econstructor.
    - red. intros_bn.
      now etransitivity.
  Qed.

  #[export] Instance AlgorithmicTypingProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} `{!ConvImplies de al}:
    GenericTypingProperties bn _ _ _ _ _ _ _ _ := {}.

End AlgorithmicTypingProperties.

(** ** Consequences *)

Import AlgorithmicTypingData AlgorithmicTypingProperties DeclarativeTypingProperties.

(** *** Uniqueness of types *)

Lemma type_uniqueness `{! TypingImplies de bn} Γ A A' t :
  [Γ |-[de] t : A] ->
  [Γ |-[de] t : A'] ->
  [Γ |-[de] A ≅ A'].
Proof.
  intros [?? Hinf]%tm_compl [?? Hinf']%tm_compl.
  eapply algo_typing_det in Hinf.
  2: eassumption.
  subst.
  etransitivity ; tea.
  now symmetry.
Qed.