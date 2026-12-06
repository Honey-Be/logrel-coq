(** * LogRel.TypingProperties.DeclarativeProperties: basic properties of declarative typing, showing it is an instance of generic typing. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.

Import DeclarativeTypingData.

(** ** Stability by weakening *)

Lemma shift_up_ren {Γ Δ t} (ρ : Δ ≤ Γ) : t⟨ρ⟩⟨↑⟩ = t⟨↑ >> up_ren ρ⟩.
Proof. now asimpl. Qed.

(** Stage OB: weakening of the reducts of observational equality, from their renaming lemmas. *)
Section ObsWk.
  Context {Γ Δ : context} (ρ : Δ ≤ Γ).

  Lemma wk_eq A a b : tEq A⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (tEq A a b)⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_prf P : tPrf P⟨ρ⟩ = (tPrf P)⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_eqTransp A a P b e d :
    tEqTransp A⟨ρ⟩ a⟨ρ⟩ P⟨wk_up A ρ⟩ b⟨ρ⟩ e⟨ρ⟩ d⟨ρ⟩ = (tEqTransp A a P b e d)⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_pTrue : pTrue⟨ρ⟩ = pTrue.
  Proof. reflexivity. Qed.
  Lemma wk_pFalse : pFalse⟨ρ⟩ = pFalse.
  Proof. reflexivity. Qed.
  Lemma wk_pAnd P Q : (pAnd P Q)⟨ρ⟩ = pAnd P⟨ρ⟩ Q⟨ρ⟩.
  Proof. exact (pAnd_ren P Q (wk_to_ren ρ.(wk))). Qed.
  Lemma wk_pIff P Q : (pIff P Q)⟨ρ⟩ = pIff P⟨ρ⟩ Q⟨ρ⟩.
  Proof. exact (pIff_ren P Q (wk_to_ren ρ.(wk))). Qed.
  Lemma wk_reflAt A x : (reflAt A x)⟨ρ⟩ = reflAt A⟨ρ⟩ x⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_eqTyRed A B : (eqTyRed A B)⟨ρ⟩ = eqTyRed A⟨ρ⟩ B⟨ρ⟩.
  Proof. exact (eqTyRed_ren (wk_to_ren ρ.(wk)) A B). Qed.
  Lemma wk_eqPi gr A B f g : (eqPi gr A B f g)⟨ρ⟩ = eqPi gr A⟨ρ⟩ B⟨wk_up A ρ⟩ f⟨ρ⟩ g⟨ρ⟩.
  Proof. exact (eqPi_ren (wk_to_ren ρ.(wk)) gr A B f g). Qed.
  Lemma wk_eqSigLike A B a b a' b' :
    (eqSigLike A B a b a' b')⟨ρ⟩ = eqSigLike A⟨ρ⟩ B⟨wk_up A ρ⟩ a⟨ρ⟩ b⟨ρ⟩ a'⟨ρ⟩ b'⟨ρ⟩.
  Proof. exact (eqSigLike_ren (wk_to_ren ρ.(wk)) A B a b a' b'). Qed.
  Lemma wk_castPi gr A B A' B' e f :
    (castPi gr A B A' B' e f)⟨ρ⟩ = castPi gr A⟨ρ⟩ B⟨wk_up A ρ⟩ A'⟨ρ⟩ B'⟨wk_up A' ρ⟩ e⟨ρ⟩ f⟨ρ⟩.
  Proof. exact (castPi_ren (wk_to_ren ρ.(wk)) gr A B A' B' e f). Qed.
  Lemma wk_castSig gr A B A' B' e t :
    (castSig gr A B A' B' e t)⟨ρ⟩ = castSig gr A⟨ρ⟩ B⟨wk_up A ρ⟩ A'⟨ρ⟩ B'⟨wk_up A' ρ⟩ e⟨ρ⟩ t⟨ρ⟩.
  Proof. exact (castSig_ren (wk_to_ren ρ.(wk)) gr A B A' B' e t). Qed.
  Lemma wk_castSigW gr A B A' B' e a b :
    (castSigW gr A B A' B' e a b)⟨ρ⟩ =
    castSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩ A'⟨ρ⟩ B'⟨wk_up A' ρ⟩ e⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩.
  Proof. exact (castSigW_ren (wk_to_ren ρ.(wk)) gr A B A' B' e a b). Qed.
  Lemma wk_castIdProof A x y A' x' y' e p :
    (castIdProof A x y A' x' y' e p)⟨ρ⟩ =
    castIdProof A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩ e⟨ρ⟩ p⟨ρ⟩.
  Proof. exact (castIdProof_ren (wk_to_ren ρ.(wk)) A x y A' x' y' e p). Qed.
  Lemma wk_idElimFord A x P hr y A' x' y' p :
    (idElimFord A x P hr y A' x' y' p)⟨ρ⟩ =
    idElimFord A⟨ρ⟩ x⟨ρ⟩ P⟨wk_up (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) (wk_up A ρ)⟩ hr⟨ρ⟩ y⟨ρ⟩
      A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩ p⟨ρ⟩.
  Proof. exact (idElimFord_ren (wk_to_ren ρ.(wk)) A x P hr y A' x' y' p). Qed.
  Lemma wk_isHeadType A : isHeadType A -> isHeadType A⟨ρ⟩.
  Proof. exact (isHeadType_ren_fwd (wk_to_ren ρ.(wk)) A). Qed.
  Lemma wk_whne A : whne A -> whne A⟨ρ⟩.
  Proof. exact (whne_ren_fwd (wk_to_ren ρ.(wk)) A). Qed.
End ObsWk.

Section TypingWk.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩].
  Let PTm (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
  Let PTyEq (Γ : context) (A B : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].

  Theorem typing_wk : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    subst PCon PTy PTm PTyEq PTmEq.
    apply WfDeclInduction.
    - trivial.
    - trivial.
    - intros ? ? IH.
      now econstructor.
    - intros Γ gr A B HA IHA HB IHB Δ ρ HΔ.
      econstructor ; fold ren_term.
      1: now eapply IHA.
      eapply IHB with (ρ := wk_up _ ρ).
      now constructor.
    - intros; now constructor.
    - intros; now constructor.
    - intros ??????? ih ** ; rewrite <- wk_sig.
      constructor; eauto.
      eapply ih; constructor; eauto.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      constructor; eauto.
    - intros * _ ihA _ ihB **; rewrite <- wk_sigW.
      constructor; eauto.
      eapply ihB; constructor; eauto.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros; cbn; now eapply wfTypeProp.
    - intros * _ ihP Δ ρ HΔ; cbn; eapply wfTypePrf; now eapply ihP.
    - intros * _ IHA ? * ?.
      econstructor.
      now eapply IHA.
    - intros * _ IHΓ Hnth ? * ?.
      eapply typing_meta_conv.
      1: econstructor ; tea.
      1: eapply in_ctx_wk ; tea.
      reflexivity.
    - intros * _ IHA _ IHB ? ρ ?.
      cbn.
      econstructor.
      1: now eapply IHA.
      eapply IHB with (ρ := wk_up _ ρ).
      econstructor ; tea.
      econstructor.
      now eapply IHA.
    - intros * _ IHA _ IHt ? ρ ?.
      econstructor.
      1: now eapply IHA.
      eapply IHt with (ρ := wk_up _ ρ).
      econstructor ; tea.
      now eapply IHA.
    - intros * _ IHf _ IHu ? ρ ?.
      cbn.
      red in IHf.
      cbn in IHf.
      eapply typing_meta_conv.
      1: econstructor.
      1: now eapply IHf.
      1: now eapply IHu.
      now asimpl.
    - intros; now constructor.
    - intros; now constructor.
    - intros; cbn; econstructor; eauto.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **; cbn.
      erewrite subst_ren_wk_up; eapply wfTermNatElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros; now constructor.
    - intros * ? ihP ? ihe **; cbn.
      erewrite subst_ren_wk_up; eapply wfTermEmptyElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * now eapply ihe.
    - intros ????? ih1 ? ih2 ** ; rewrite <- wk_sig; cbn.
      constructor.
      1: now eapply ih1.
      eapply ih2 ; constructor; eauto.
      now constructor.
    - intros ??????? ihA ? ihB ? iha ? ihb **.
      rewrite <- wk_sig; rewrite <- wk_pair.
      constructor; eauto.
      1: eapply ihB; constructor; eauto.
      rewrite <- subst_ren_wk_up.
      now eapply ihb.
    - intros; cbn; econstructor; eauto.
    - intros ?????? ih **.
      unshelve erewrite subst_ren_wk_up; tea.
      econstructor; now eapply ih.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      constructor; eauto.
    - intros * _ IHA _ IHx _ IHy _ IHp **; rewrite <- wk_Id, <- wk_refl.
      constructor; eauto.
      now eapply IHp.
    - intros * _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
      rewrite <- wk_idElim.
      erewrite subst_ren_wk_up2.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
      constructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; constructor; tea.
        rewrite <- wk_Id; constructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + rewrite <- wk_reflAt, <- subst_ren_wk_up2; eauto.
    - intros * _ ihA _ ihB **; rewrite <- wk_sigW; cbn.
      constructor.
      1: now eapply ihA.
      eapply ihB; constructor; eauto.
      now constructor.
    - intros * _ ihA _ ihB _ iha _ ihb **.
      rewrite <- wk_sigW, <- wk_pairW.
      constructor; eauto.
      1: eapply ihB; constructor; eauto.
      rewrite <- subst_ren_wk_up.
      now eapply ihb.
    - intros * _ ihA _ ihB _ ihC _ iht _ ihu Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tSigW gr A B)).
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; eauto).
      assert [Δ ,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩] by now eapply (ihB _ (wk_up _ ρ)).
      assert [|- Δ ,, tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩] by (constructor; tea; now constructor).
      eapply (wfTermProdRec (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
      + now eapply ihA.
      + tea.
      + rewrite wk_sigW; eapply (ihC _ (wk_up _ ρ)); now rewrite <- wk_sigW.
      + rewrite wk_sigW; now eapply iht.
      + rewrite <- wk_prodRecMotive; eapply (ihu _ (wk_up _ (wk_up _ ρ))).
        now constructor.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihA _ ihhd _ ihtl **; cbn; constructor; eauto.
    - intros * _ ihA _ ihP _ ihhn _ ihhc _ ihl Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tList A)); cbn; eapply wfTermListElim.
      * now eapply ihA.
      * eapply ihP; constructor; tea; constructor; now eapply ihA.
      * eapply typing_meta_conv.
        1: now eapply ihhn.
        now bsimpl.
      * eapply typing_meta_conv.
        1: now eapply ihhc.
        now rewrite wk_elimConsHypTy.
      * now eapply ihl.
    - intros * _ ihP Δ ρ HΔ; cbn; eapply wfTermPrf; now eapply ihP.
    - intros * _ ihA _ ihB Δ ρ HΔ; cbn; eapply wfTermPall.
      + now eapply ihA.
      + eapply ihB with (ρ := wk_up _ ρ); constructor; tea; now eapply ihA.
    - intros * _ ihA _ ihB _ iht Δ ρ HΔ; cbn; eapply wfTermPlam.
      + now eapply ihA.
      + eapply ihB with (ρ := wk_up _ ρ); constructor; tea; now eapply ihA.
      + eapply iht with (ρ := wk_up _ ρ); constructor; tea; now eapply ihA.
    - intros * _ ihA _ ihB _ ihf _ iha Δ ρ HΔ; cbn.
      red in ihf; cbn in ihf.
      eapply typing_meta_conv.
      1: eapply wfTermPapp; [now eapply ihA| |now eapply ihf|now eapply iha].
      1: eapply ihB with (ρ := wk_up _ ρ); constructor; tea; now eapply ihA.
      now asimpl.
    - intros * _ ihA _ ihe Δ ρ HΔ; cbn; eapply wfTermPAbsurd.
      + now eapply ihA.
      + now eapply ihe.
    - intros * _ ihA _ iha _ ihb Δ ρ HΔ; cbn; eapply wfTermEq.
      + now eapply ihA.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ ihA _ ihB Δ ρ HΔ; cbn; eapply wfTermEqTy.
      + now eapply ihA.
      + now eapply ihB.
    - intros * _ ihA _ iha Δ ρ HΔ; cbn; eapply wfTermEqRefl.
      + now eapply ihA.
      + now eapply iha.
    - intros * _ ihA Δ ρ HΔ; cbn; eapply wfTermEqTyRefl.
      now eapply ihA.
    - intros * _ ihA _ iha _ ihP _ ihb _ ihe _ ihd Δ ρ HΔ.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      rewrite <- wk_eqTransp, <- wk_prf, (subst_ren_wk_up (A := A)).
      eapply wfTermEqTransp.
      + now eapply ihA.
      + now eapply iha.
      + now eapply ihP with (ρ := wk_up _ ρ).
      + now eapply ihb.
      + now eapply ihe.
      + rewrite <- subst_ren_wk_up; now eapply ihd.
    - intros * _ ihA _ ihB _ ihe _ iht Δ ρ HΔ; cbn; eapply wfTermCast.
      + now eapply ihA.
      + now eapply ihB.
      + now eapply ihe.
      + now eapply iht.
    - intros * _ IHt _ IHAB ? ρ ?.
      econstructor.
      1: now eapply IHt.
      now eapply IHAB.
    - intros Γ gr A A' B B' _ IHA _ IHAA' _ IHBB' ? ρ ?.
      cbn.
      econstructor.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
    - intros ??????????? ih **.
      do 2 rewrite <- wk_sig; constructor; eauto.
      eapply ih; constructor; eauto.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2!wk_Id; constructor; eauto.
    - intros * ? ihA ? ihAB ? ihCD **; rewrite <- !wk_sigW.
      constructor; eauto.
      eapply ihCD; constructor; eauto.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihP Δ ρ HΔ; cbn; eapply TypePrfCong; now eapply ihP.
    - intros * _ IHA ? ρ ?.
      eapply TypeRefl.
      now eapply IHA.
    - intros * _ IH ? ρ ?.
      econstructor.
      now eapply IH.
    - intros * _ IH ? ρ ?.
      now econstructor ; eapply IH.
    - intros * _ IHA _ IHB ? ρ ?.
      eapply TypeTrans.
      + now eapply IHA.
      + now eapply IHB.
    - intros Γ gr u t A B _ IHA _ IHt _ IHu ? ρ ?.
      cbn.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHA.
      + eapply IHt with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
      + now eapply IHu.
      + now asimpl.
      + now asimpl.
    - intros Γ gr A A' B B' _ IHA _ IHAA' _ IHBB' ? ρ ?.
      cbn.
      econstructor.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ ρ).
        pose (IHA _ ρ H).
        econstructor; tea; now econstructor.
    - intros Γ gr u u' f f' A B _ IHf _ IHu ? ρ ?.
      cbn.
      red in IHf.
      cbn in IHf.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHf.
      + now eapply IHu.
      + now asimpl.
      + now asimpl.
    - intros * _ IHA _ IHA' _ IHA'' _ IHe ? ρ ?.
      cbn; econstructor; try easy.
      apply (IHe _ (wk_up _ ρ)).
      now constructor.
    - intros * _ IHf ? ρ ?.
      cbn.
      rewrite <- shift_upRen.
      now apply TermFunEta, IHf.
    - intros * ? ih **; cbn; constructor; now apply ih.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **; cbn.
      erewrite subst_ren_wk_up.
      eapply TermNatElimCong.
      * eapply ihP; constructor; tea; now constructor.
      * eapply convtm_meta_conv.
        1: now eapply ihhz.
        2: reflexivity.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihhz ? ihhs **.
      erewrite subst_ren_wk_up.
      eapply TermNatElimZero; fold ren_term.
      * eapply ihP; constructor; tea; now constructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
    - intros * ? ihP ? ihhz ? ihhs ? ihn **.
      erewrite subst_ren_wk_up.
      eapply TermNatElimSucc; fold ren_term.
      * eapply ihP; constructor; tea; now constructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
    - intros * ? ihP ? ihe **; cbn.
      erewrite subst_ren_wk_up.
      eapply TermEmptyElimCong.
      * eapply ihP; constructor; tea; now constructor.
      * now eapply ihe.
    - intros * ????? ih ** ; do 2 rewrite <- wk_sig.
      constructor; eauto.
      eapply ih; constructor; tea; constructor; eauto.
    - intros * ? ihA₀ ? ihA ? ihA' ? ihB ? ihB' ? iha ? ihb Δ ρ **.
      rewrite <- wk_sig, <- !wk_pair.
      assert [|-[de] Δ,, A⟨ρ⟩] by now constructor.
      constructor; eauto.
      rewrite <- subst_ren_wk_up; now apply ihb.
    - intros * ? ihp Δ ρ **.
      rewrite <- wk_sig, <- wk_pair.
      constructor; rewrite wk_sig; eauto.
    - intros * ? ih **. econstructor; now eapply ih.
    - intros * ??? ihB ** ; rewrite <- wk_fst; rewrite <- wk_pair; constructor; eauto.
      1: eapply ihB; constructor; eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * ? ih **.
      unshelve erewrite subst_ren_wk_up; tea; cbn.
      econstructor; now eapply ih.
    - intros * ??? ihB **.
      rewrite <- wk_snd; rewrite <- wk_pair.
      unshelve erewrite subst_ren_wk_up.
      2:constructor; eauto.
      1: eapply ihB; constructor; eauto.
      rewrite <- subst_ren_wk_up; eauto.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2! wk_Id; constructor; eauto.
    - intros * _ IHA _ IHx _ IHy _ IHp _ IHp' **.
      rewrite <- 2!wk_refl, <- wk_Id; constructor; eauto.
      all: first [now eapply IHp | now eapply IHp'].
    - intros * _ IHA0 _ IHx0 _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
      rewrite <- 2!wk_idElim; erewrite subst_ren_wk_up2.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
      constructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; constructor; tea.
        rewrite <- wk_Id; constructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + rewrite <- wk_reflAt, <- subst_ren_wk_up2; eauto.
    - intros * _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHA' _ IHx' _ IHy' _ IHAA' _ IHxx' _ IHyy' _ IHp **.
      rewrite <- wk_idElim, wk_idElimFord; erewrite subst_ren_wk_up2.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
      rewrite <- wk_refl; eapply TermIdElimRefl.
      all: try solve [first [now eapply IHA | now eapply IHx | now eapply IHy | now eapply IHA'
        | now eapply IHx' | now eapply IHy' | now eapply IHAA' | now eapply IHxx' | now eapply IHyy'
        | now eapply IHp]].
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; constructor; tea.
        rewrite <- wk_Id; constructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + rewrite <- wk_reflAt, <- subst_ren_wk_up2; now eapply IHhr.
    - intros * ????? ih ** ; rewrite <- !wk_sigW.
      constructor; eauto.
      eapply ih; constructor; tea; constructor; eauto.
    - intros * _ ihA _ ihB _ ihA' _ ihB' _ ihA'' _ ihB'' _ ihc' _ ihc'' _ iha _ ihb _ iha1 _ ihb1 _ iha2 _ ihb2 Δ ρ HΔ.
      rewrite <- wk_sigW, <- !wk_pairW.
      assert [|-[de] Δ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      assert [|-[de] Δ,, A'⟨ρ⟩] by (constructor; tea; now eapply ihA').
      assert [|-[de] Δ,, A''⟨ρ⟩] by (constructor; tea; now eapply ihA'').
      eapply TermPairWCong.
      + now eapply ihA.
      + now eapply (ihB _ (wk_up _ ρ)).
      + now eapply ihA'.
      + now eapply (ihB' _ (wk_up _ ρ)).
      + now eapply ihA''.
      + now eapply (ihB'' _ (wk_up _ ρ)).
      + rewrite 2!wk_sigW; now eapply ihc'.
      + rewrite 2!wk_sigW; now eapply ihc''.
      + now eapply iha.
      + rewrite <- subst_ren_wk_up; now apply ihb.
      + now eapply iha1.
      + rewrite <- subst_ren_wk_up; now apply ihb1.
      + now eapply iha2.
      + rewrite <- subst_ren_wk_up; now apply ihb2.
    - intros * _ ihA _ ihB _ ihC _ iht _ ihu Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tSigW gr A B)).
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; eauto).
      assert [Δ ,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩] by now eapply (ihB _ (wk_up _ ρ)).
      assert [|- Δ ,, tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩] by (constructor; tea; now constructor).
      eapply (TermProdRecCong (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
      + now eapply ihA.
      + tea.
      + rewrite wk_sigW; eapply (ihC _ (wk_up _ ρ)); now rewrite <- wk_sigW.
      + rewrite wk_sigW; now eapply iht.
      + rewrite <- wk_prodRecMotive; eapply (ihu _ (wk_up _ (wk_up _ ρ))).
        now constructor.
    - intros * _ ihA _ ihB _ ihC _ ihA' _ ihB' _ ihAB _ iha _ ihb _ iha' _ ihb' _ ihu Δ ρ HΔ.
      erewrite (subst_ren_wk_up2 (A := B) (B := A)), (subst_ren_wk_up (A := tSigW gr A B)).
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; eauto).
      assert [Δ ,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩] by now eapply (ihB _ (wk_up _ ρ)).
      assert [|- Δ ,, tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩] by (constructor; tea; now constructor).
      change (tProdRec r gr C (tPairW gr A' B' a b) u)⟨ρ⟩ with
        (tProdRec r gr C⟨wk_up (tSigW gr A B) ρ⟩ (tPairW gr A' B' a b)⟨ρ⟩ u⟨wk_up B (wk_up A ρ)⟩).
      rewrite <- wk_pairW.
      eapply (TermProdRecBeta (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
      + now eapply ihA.
      + tea.
      + rewrite wk_sigW; eapply (ihC _ (wk_up _ ρ)); now rewrite <- wk_sigW.
      + now eapply ihA'.
      + eapply (ihB' _ (wk_up _ ρ)); constructor; tea; now eapply ihA'.
      + rewrite !wk_sigW; now eapply ihAB.
      + now eapply iha.
      + rewrite <- subst_ren_wk_up; now eapply ihb.
      + now eapply iha'.
      + rewrite <- subst_ren_wk_up; now eapply ihb'.
      + rewrite <- wk_prodRecMotive; eapply (ihu _ (wk_up _ (wk_up _ ρ))).
        now constructor.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihA _ ihA' _ ihA'' **; cbn; constructor; eauto.
    - intros * _ ihA _ ihA' _ ihA'' _ ihhd _ ihtl **; cbn; constructor; eauto.
    - intros * _ ihA _ ihAA' _ ihP _ ihhn _ ihhc _ ihl Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tList A)); cbn; eapply TermListElimCong.
      * now eapply ihA.
      * now eapply ihAA'.
      * eapply ihP; constructor; tea; constructor; now eapply ihA.
      * eapply convtm_meta_conv.
        1: now eapply ihhn.
        2: reflexivity.
        now bsimpl.
      * eapply convtm_meta_conv.
        1: now eapply ihhc.
        2: reflexivity.
        now rewrite wk_elimConsHypTy.
      * now eapply ihl.
    - intros * _ ihA _ ihP _ ihhn _ ihhc _ ihA' _ ihAA' Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tList A)); cbn; eapply TermListElimNil.
      * now eapply ihA.
      * eapply ihP; constructor; tea; constructor; now eapply ihA.
      * eapply typing_meta_conv.
        1: now eapply ihhn.
        now bsimpl.
      * eapply typing_meta_conv.
        1: now eapply ihhc.
        now rewrite wk_elimConsHypTy.
      * now eapply ihA'.
      * now eapply ihAA'.
    - intros * _ ihA _ ihP _ ihhn _ ihhc _ ihA' _ ihAA' _ ihhd _ ihtl Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tList A)); cbn; eapply TermListElimCons.
      * now eapply ihA.
      * eapply ihP; constructor; tea; constructor; now eapply ihA.
      * eapply typing_meta_conv.
        1: now eapply ihhn.
        now bsimpl.
      * eapply typing_meta_conv.
        1: now eapply ihhc.
        now rewrite wk_elimConsHypTy.
      * now eapply ihA'.
      * now eapply ihAA'.
      * now eapply ihhd.
      * now eapply ihtl.
    - intros * _ ihP Δ ρ HΔ; cbn; eapply TermPrfCong; now eapply ihP.
    - intros * _ ihA _ ihAA' _ ihB Δ ρ HΔ; cbn; eapply TermPallCong.
      + now eapply ihA.
      + now eapply ihAA'.
      + eapply ihB with (ρ := wk_up _ ρ); constructor; tea; now eapply ihA.
    - intros * _ ihP _ iht _ ihu Δ ρ HΔ; cbn; eapply TermProofIrr.
      + now eapply ihP.
      + now eapply iht.
      + now eapply ihu.
    - intros * _ ihA _ ihAA' _ ihe _ ihe' Δ ρ HΔ; cbn; eapply TermPAbsurdCong.
      + now eapply ihA.
      + now eapply ihAA'.
      + now eapply ihe.
      + now eapply ihe'.
    (* Stage OB *)
    - intros * _ ihA _ ihAA' _ iha _ ihb Δ ρ HΔ; cbn; eapply TermEqCong.
      + now eapply ihA.
      + now eapply ihAA'.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ ihA _ ihB _ ihAA' _ ihBB' Δ ρ HΔ; cbn; eapply TermEqTyCong.
      + now eapply ihA.
      + now eapply ihB.
      + now eapply ihAA'.
      + now eapply ihBB'.
    - intros * _ ihA _ ihB _ ihAA' _ ihBB' _ ihe _ ihe' _ iht Δ ρ HΔ; cbn; eapply TermCastCong.
      + now eapply ihA.
      + now eapply ihB.
      + now eapply ihAA'.
      + now eapply ihBB'.
      + now eapply ihe.
      + now eapply ihe'.
      + now eapply iht.
    - intros * _ ihA _ ihB _ ihAB _ ihe _ iht Δ ρ HΔ; cbn; eapply TermCastRefl.
      + now eapply ihA.
      + now eapply ihB.
      + now eapply ihAB.
      + now eapply ihe.
      + now eapply iht.
    - intros * _ iha _ ihb Δ ρ HΔ; cbn; eapply TermEqUnivRed.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ iha _ ihb Δ ρ HΔ; rewrite wk_pIff; cbn; eapply TermEqPropRed.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ ihP _ iha _ ihb Δ ρ HΔ; rewrite wk_pTrue; cbn; eapply TermEqPrfRed.
      + now eapply ihP.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ iha _ ihb Δ ρ HΔ; rewrite wk_pTrue; cbn; eapply TermEqEmptyRed.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ ihA _ ihx _ ihy _ iha _ ihb Δ ρ HΔ; rewrite wk_pTrue; cbn; eapply TermEqIdRed.
      + now eapply ihA.
      + now eapply ihx.
      + now eapply ihy.
      + now eapply iha.
      + now eapply ihb.
    - intros * _ ihA _ ihB _ ihf _ ihg Δ ρ HΔ; rewrite wk_eqPi; cbn.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      eapply TermEqPiRed.
      + now eapply ihA.
      + now eapply ihB with (ρ := wk_up _ ρ).
      + now eapply ihf.
      + now eapply ihg.
    - intros * _ ihA _ ihB _ ihu _ ihv Δ ρ HΔ; rewrite wk_eqSigLike; cbn.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      eapply TermEqSigRed.
      + now eapply ihA.
      + now eapply ihB with (ρ := wk_up _ ρ).
      + now eapply ihu.
      + now eapply ihv.
    - intros * _ _ Δ ρ HΔ; rewrite wk_pTrue; cbn; now eapply TermEqNatZZ.
    - intros * _ ihn Δ ρ HΔ; rewrite wk_pFalse; cbn; eapply TermEqNatZS; now eapply ihn.
    - intros * _ ihm Δ ρ HΔ; rewrite wk_pFalse; cbn; eapply TermEqNatSZ; now eapply ihm.
    - intros * _ ihm _ ihn Δ ρ HΔ; cbn; eapply TermEqNatSS.
      + now eapply ihm.
      + now eapply ihn.
    - intros * _ ihA _ ih1 _ ih2 Δ ρ HΔ; rewrite wk_pTrue; cbn; eapply TermEqListNN.
      + now eapply ihA.
      + now eapply ih1.
      + now eapply ih2.
    - intros * _ ihA _ ih1 _ ih2 Δ ρ HΔ; rewrite wk_pFalse; cbn; eapply TermEqListNC.
      + now eapply ihA.
      + now eapply ih1.
      + now eapply ih2.
    - intros * _ ihA _ ih1 _ ih2 Δ ρ HΔ; rewrite wk_pFalse; cbn; eapply TermEqListCN.
      + now eapply ihA.
      + now eapply ih1.
      + now eapply ih2.
    - intros * _ ihA _ ihA1 _ ihAA1 _ ihh _ iht _ ihA2 _ ihAA2 _ ihh' _ iht' Δ ρ HΔ.
      rewrite wk_pAnd; cbn; eapply TermEqListCC.
      + now eapply ihA.
      + now eapply ihA1.
      + now eapply ihAA1.
      + now eapply ihh.
      + now eapply iht.
      + now eapply ihA2.
      + now eapply ihAA2.
      + now eapply ihh'.
      + now eapply iht'.
    - intros * _ ihA _ ihB _ ihA1 _ ihB1 _ ihA2 _ ihB2 _ ihc1 _ ihc2 _ iha1 _ iha2 _ iha1' _ iha2'
        _ ihb1 _ ihb2 _ ihb1' _ ihb2' Δ ρ HΔ.
      rewrite wk_eqSigLike, <- wk_eq, <- wk_sigW, <- !wk_pairW.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      assert [|- Δ ,, A1⟨ρ⟩] by (constructor; tea; now eapply ihA1).
      assert [|- Δ ,, A2⟨ρ⟩] by (constructor; tea; now eapply ihA2).
      eapply TermEqSigWRed.
      + now eapply ihA.
      + now eapply ihB with (ρ := wk_up _ ρ).
      + now eapply ihA1.
      + now eapply ihB1 with (ρ := wk_up _ ρ).
      + now eapply ihA2.
      + now eapply ihB2 with (ρ := wk_up _ ρ).
      + rewrite !wk_sigW; now eapply ihc1.
      + rewrite !wk_sigW; now eapply ihc2.
      + now eapply iha1.
      + rewrite <- subst_ren_wk_up; now eapply iha2.
      + now eapply iha1'.
      + rewrite <- subst_ren_wk_up; now eapply iha2'.
      + now eapply ihb1.
      + rewrite <- subst_ren_wk_up; now eapply ihb2.
      + now eapply ihb1'.
      + rewrite <- subst_ren_wk_up; now eapply ihb2'.
    - intros * hA hB _ ihA _ ihB Δ ρ HΔ; rewrite wk_eqTyRed; cbn; eapply TermEqTyRed.
      + now apply wk_isHeadType.
      + now apply wk_isHeadType.
      + now eapply ihA.
      + now eapply ihB.
    - intros * _ ihA _ ihB _ ihA' _ ihB' _ ihe _ ihf Δ ρ HΔ; rewrite wk_castPi; cbn.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      assert [|- Δ ,, A'⟨ρ⟩] by (constructor; tea; now eapply ihA').
      eapply TermCastPiRed.
      + now eapply ihA.
      + now eapply ihB with (ρ := wk_up _ ρ).
      + now eapply ihA'.
      + now eapply ihB' with (ρ := wk_up _ ρ).
      + now eapply ihe.
      + now eapply ihf.
    - intros * _ ihA _ ihB _ ihA' _ ihB' _ ihe _ iht Δ ρ HΔ; rewrite wk_castSig; cbn.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      assert [|- Δ ,, A'⟨ρ⟩] by (constructor; tea; now eapply ihA').
      eapply TermCastSigRed.
      + now eapply ihA.
      + now eapply ihB with (ρ := wk_up _ ρ).
      + now eapply ihA'.
      + now eapply ihB' with (ρ := wk_up _ ρ).
      + now eapply ihe.
      + now eapply iht.
    - intros * _ ihA _ ihB _ ihA' _ ihB' _ ihA0 _ ihB0 _ ihc _ ihe _ iha _ ihb _ iha0 _ ihb0 Δ ρ HΔ.
      rewrite wk_castSigW.
      change (tCast (tSigW gr A B) (tSigW gr A' B') e (tPairW gr A0 B0 a b))⟨ρ⟩ with
        (tCast (tSigW gr A B)⟨ρ⟩ (tSigW gr A' B')⟨ρ⟩ e⟨ρ⟩ (tPairW gr A0 B0 a b)⟨ρ⟩).
      rewrite <- !wk_sigW, <- wk_pairW.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      assert [|- Δ ,, A'⟨ρ⟩] by (constructor; tea; now eapply ihA').
      assert [|- Δ ,, A0⟨ρ⟩] by (constructor; tea; now eapply ihA0).
      eapply TermCastSigWRed.
      + now eapply ihA.
      + now eapply ihB with (ρ := wk_up _ ρ).
      + now eapply ihA'.
      + now eapply ihB' with (ρ := wk_up _ ρ).
      + now eapply ihA0.
      + now eapply ihB0 with (ρ := wk_up _ ρ).
      + rewrite !wk_sigW; now eapply ihc.
      + rewrite !wk_sigW; now eapply ihe.
      + now eapply iha.
      + rewrite <- subst_ren_wk_up; now eapply ihb.
      + now eapply iha0.
      + rewrite <- subst_ren_wk_up; now eapply ihb0.
    - intros * _ ihA _ ihA' _ ihe _ ihA0 _ ihAA0 Δ ρ HΔ; cbn; eapply TermCastListNilRed.
      + now eapply ihA.
      + now eapply ihA'.
      + now eapply ihe.
      + now eapply ihA0.
      + now eapply ihAA0.
    - intros * _ ihA _ ihA' _ ihe _ ihA0 _ ihAA0 _ ihh _ ihtl Δ ρ HΔ; cbn; eapply TermCastListConsRed.
      + now eapply ihA.
      + now eapply ihA'.
      + now eapply ihe.
      + now eapply ihA0.
      + now eapply ihAA0.
      + now eapply ihh.
      + now eapply ihtl.
    - intros * _ ihA _ ihx _ ihy _ ihA' _ ihx' _ ihy' _ ihe _ ihA0 _ ihx0 _ ihy0 _ ihAA0 _ ihxx0 _ ihyy0
        _ ihp Δ ρ HΔ.
      rewrite <- wk_refl, wk_castIdProof; cbn; eapply TermCastIdReflRed.
      + now eapply ihA.
      + now eapply ihx.
      + now eapply ihy.
      + now eapply ihA'.
      + now eapply ihx'.
      + now eapply ihy'.
      + now eapply ihe.
      + now eapply ihA0.
      + now eapply ihx0.
      + now eapply ihy0.
      + now eapply ihAA0.
      + now eapply ihxx0.
      + now eapply ihyy0.
      + now eapply ihp.
    - intros * _ IHt ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHA ? ρ ?.
      now econstructor.
    - intros * _ IHt ? ρ ?.
      now econstructor.
    - intros * _ IHt _ IHt' ? ρ ?.
      now econstructor.
  Qed.

End TypingWk.

(** ** A first set of boundary conditions *)

(** These lemmas assert that various boundary conditions, ie that if a certain typing-like relation
holds, some of its components are themselves well-formed. For instance, if [Γ |- t ⤳* u : A] then
[Γ |- t : A ]. The tactic boundary automates usage of these lemmas. *)

(** We cannot prove yet that all boundaries are well-typed: this needs stability of typing
by substitution (c.f. SubstConsequences.v), which we get from the logical relation (even if that's provable "by hand").*)

Section Boundaries.
  Import DeclarativeTypingData.

  Definition boundary_ctx_ctx {Γ A} : [|- Γ,, A] -> [|- Γ].
  Proof.
    now inversion 1.
  Qed.

  Definition boundary_ctx_tip {Γ A} : [|- Γ,, A] -> [Γ |- A].
  Proof.
    now inversion 1.
  Qed.

  (** Graded fork: proved together, since [tNil A] has only the type premise [Γ |- A]. *)
  Lemma boundary_ty_tm_ctx :
    WfDeclInductionConcl (fun _ => True) (fun Γ _ => [|- Γ]) (fun Γ _ _ => [|- Γ])
      (fun _ _ _ => True) (fun _ _ _ _ => True).
  Proof.
    apply WfDeclInduction; intros; now eauto using boundary_ctx_ctx.
  Qed.

  Definition boundary_tm_ctx {Γ} {t A} :
      [ Γ |- t : A ] ->
      [ |- Γ ].
  Proof.
    apply boundary_ty_tm_ctx.
  Qed.

  Definition boundary_ty_ctx {Γ} {A} :
      [ Γ |- A ] ->
      [ |- Γ ].
  Proof.
    apply boundary_ty_tm_ctx.
  Qed.

  Definition boundary_tm_conv_ctx {Γ} {t u A} :
      [ Γ |- t ≅ u : A ] ->
      [ |- Γ ].
  Proof.
      induction 1 ; now eauto using boundary_tm_ctx, boundary_ty_ctx.
  Qed.

  Definition boundary_ty_conv_ctx {Γ} {A B} :
      [ Γ |- A ≅ B ] ->
      [ |- Γ ].
  Proof.
    induction 1 ; now eauto using boundary_ty_ctx, boundary_tm_conv_ctx.
  Qed.


  Definition boundary_red_l {Γ t u K} :
    [ Γ |- t ⤳* u ∈ K] ->
    match K with istype => [ Γ |- t ] | isterm A => [ Γ |- t : A ] end.
  Proof.
    destruct 1; assumption.
  Qed.

  Definition boundary_red_tm_l {Γ t u A} :
    [ Γ |- t ⤳* u : A] ->
    [ Γ |- t : A ].
  Proof.
    apply @boundary_red_l with (K := isterm A).
  Qed.

  Definition boundary_red_ty_l {Γ A B} :
    [ Γ |- A ⤳* B ] ->
    [ Γ |- A ].
  Proof.
    apply @boundary_red_l with (K := istype).
  Qed.

End Boundaries.

#[export] Hint Resolve
  boundary_ctx_ctx boundary_ctx_tip boundary_tm_ctx
  boundary_ty_ctx boundary_tm_conv_ctx boundary_ty_conv_ctx
  boundary_red_tm_l
  boundary_red_ty_l : boundary.


(** ** Typed reduction implies untyped reduction *)

Section TypeErasure.
  Import DeclarativeTypingData.

Lemma redtmdecl_red Γ t u A :
  [Γ |- t ⤳* u : A] ->
  [t ⤳* u].
Proof.
apply reddecl_red.
Qed.

Lemma redtydecl_red Γ A B :
  [Γ |- A ⤳* B] ->
  [A ⤳* B].
Proof.
apply reddecl_red.
Qed.

End TypeErasure.

(** ** Inclusion of the various reductions in conversion *)

Definition RedConvC {Γ} {t u : term} {K} :
    [Γ |- t ⤳* u ∈ K] ->
    match K with istype => [Γ |- t ≅ u] | isterm A => [Γ |- t ≅ u : A] end.
Proof.
apply reddecl_conv.
Qed.

Definition RedConvTeC {Γ} {t u A : term} :
    [Γ |- t ⤳* u : A] ->
    [Γ |- t ≅ u : A].
Proof.
apply @RedConvC with (K := isterm A).
Qed.

Definition RedConvTyC {Γ} {A B : term} :
    [Γ |- A ⤳* B] ->
    [Γ |- A ≅ B].
Proof.
apply @RedConvC with (K := istype).
Qed.

(** ** Weakenings of reduction *)

Lemma redtmdecl_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
  [|- Δ ] -> [Γ |- t ⤳* u : A] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩].
Proof.
  intros * ? []; split.
  - now apply typing_wk.
  - now apply credalg_wk.
  - now apply typing_wk.
Qed.

Lemma redtydecl_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
  [|- Δ ] -> [Γ |- A ⤳* B] -> [Δ |- A⟨ρ⟩ ⤳* B⟨ρ⟩].
Proof.
  intros * ? []; split.
  - now apply typing_wk.
  - now apply credalg_wk.
  - now apply typing_wk.
Qed.

(** ** Derived rules for multi-step reduction *)

Lemma redtmdecl_app {gr} Γ A B f f' t :
  [ Γ |- f ⤳* f' : tProd gr A B ] ->
  [ Γ |- t : A ] ->
  [ Γ |- tApp gr f t ⤳* tApp gr f' t : B[t..] ].
Proof.
  intros [] ?; split.
  + now econstructor.
  + now apply redalg_app.
  + econstructor; [tea|now apply TermRefl].
Qed.

Lemma redtmdecl_conv Γ t u A A' :
  [Γ |- t ⤳* u : A] ->
  [Γ |- A ≅ A'] ->
  [Γ |- t ⤳* u : A'].
Proof.
  intros [] ?; split.
  + now econstructor.
  + assumption.
  + now econstructor.
Qed.

Lemma redtydecl_term Γ A B :
  [ Γ |- A ⤳* B : U] -> [Γ |- A ⤳* B ].
Proof.
  intros []; split.
  + now constructor.
  + assumption.
  + now constructor.
Qed.

#[export] Instance RedTermTrans Γ A : Transitive (red_tm Γ A).
Proof.
  intros t u r [] []; split.
  + assumption.
  + now etransitivity.
  + now eapply TermTrans.
Qed.

#[export] Instance RedTypeTrans Γ : Transitive (red_ty Γ).
Proof.
  intros t u r [] []; split.
  + assumption.
  + now etransitivity.
  + now eapply TypeTrans.
Qed.

(** ** Bundling the properties together in an instance *)

(** Stage OB: typing of canonical forms at a convertible annotation. *)
Section ObsTyping.
  Import DeclarativeTypingData.

  Lemma decl_cons_conv {Γ A A0 h t} :
    [Γ |- A0] -> [Γ |- A ≅ A0] -> [Γ |- h : A] -> [Γ |- t : tList A] ->
    [Γ |- tCons A0 h t : tList A].
  Proof.
    intros hA0 hAA0 hh ht.
    eapply wfTermConv; [eapply wfTermCons|].
    - exact hA0.
    - now eapply wfTermConv.
    - eapply wfTermConv; tea; now constructor.
    - now eapply TypeSym, TypeListCong.
  Qed.

  Lemma decl_nil_conv {Γ A A0} :
    [Γ |- A0] -> [Γ |- A ≅ A0] -> [Γ |- tNil A0 : tList A].
  Proof.
    intros hA0 hAA0.
    eapply wfTermConv; [now eapply wfTermNil|].
    now eapply TypeSym, TypeListCong.
  Qed.

  Lemma decl_refl_conv {Γ A x y A0 x0 y0 p} :
    [Γ |- A] -> [Γ |- A0] -> [Γ |- x0 : A] -> [Γ |- y0 : A] ->
    [Γ |- A ≅ A0] -> [Γ |- x ≅ x0 : A] -> [Γ |- y ≅ y0 : A] ->
    [Γ |- p : tPrf (tEq A x y)] ->
    [Γ |- tRefl A0 x0 y0 p : tId A x y].
  Proof.
    intros hA hA0 hx0 hy0 hAA0 hxx0 hyy0 hp.
    eapply wfTermConv; [eapply wfTermRefl|].
    - exact hA0.
    - now eapply wfTermConv.
    - now eapply wfTermConv.
    - eapply wfTermConv; [exact hp|].
      now eapply TypePrfCong, TermEqCong.
    - now eapply TypeSym, TypeIdCong.
  Qed.

  Lemma decl_pairW_conv {Γ gr A B A0 B0 a b} :
    [Γ |- A0] -> [Γ,, A0 |- B0] -> [Γ |- tSigW gr A B ≅ tSigW gr A0 B0] ->
    [Γ |- a : A0] -> [Γ |- b : B0[a..]] ->
    [Γ |- tPairW gr A0 B0 a b : tSigW gr A B].
  Proof.
    intros hA0 hB0 hconv ha hb.
    eapply wfTermConv; [now eapply wfTermPairW|].
    now eapply TypeSym.
  Qed.

  Lemma decl_eqTy_conv {Γ A A' B B' e} :
    [Γ |- A] -> [Γ |- B] -> [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
    [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (tEqTy A' B')].
  Proof.
    intros hA hB hAA' hBB' he.
    eapply wfTermConv; [exact he|].
    now eapply TypePrfCong, TermEqTyCong.
  Qed.
End ObsTyping.

Module WeakDeclarativeTypingProperties.
  Export DeclarativeTypingData.

  Import WeakDeclarativeTypingData.

  #[export, refine] Instance WfCtxDeclProperties : WfContextProperties (ta := de) := {}.
  Proof.
    1-2: now constructor.
    all: boundary.
  Qed.

  #[export, refine] Instance WfTypeDeclProperties : WfTypeProperties (ta := de) := {}.
  Proof.
    all: try now econstructor.
    - intros.
      now eapply typing_wk.
  Qed.

  #[export, refine] Instance TypingDeclProperties : TypingProperties (ta := de) := {}.
  Proof.
    all: try (intros; now econstructor).
    - intros.
      now eapply typing_wk.
    - intros.
      econstructor ; tea.
      now apply TypeSym, RedConvTyC.
  Qed.

  #[export, refine] Instance ConvTypeDeclProperties : ConvTypeProperties (ta := de) := {}.
  Proof.
  - now econstructor.
  - intros.
    constructor ; red ; intros.
    all: now econstructor.
  - intros.
    now apply typing_wk.
  - intros.
    eapply TypeTrans ; [eapply TypeTrans | ..].
    2: eassumption.
    2: eapply TypeSym.
    all: now eapply RedConvTyC.
  - econstructor.
    now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - intros; eapply TypeRefl; now eapply wfTypeProp.
  Qed.

  #[export, refine] Instance ConvTermDeclProperties : ConvTermProperties (ta := de) := {}.
  Proof.
  - intros.
    constructor ; red ; intros.
    all: now econstructor.
  - intros.
    now econstructor.
  - intros.
    now eapply typing_wk.
  - intros.
    econstructor; [|tea].
    eapply TermTrans ; [eapply TermTrans |..].
    2: eassumption.
    2: eapply TermSym.
    all: now eapply RedConvTeC.
  - intros * ? H; apply H.
  - intros.
    now econstructor.
  - intros.
    now econstructor.
  - intros.
    eapply TermTrans; [|now eapply TermFunEta].
    eapply TermTrans; [now eapply TermSym, TermFunEta|].
    constructor; tea.
    all: now econstructor.
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now econstructor.
  - intros.
    eapply TermTrans; [|now constructor].
    eapply TermTrans; [eapply TermSym; now constructor|].
    constructor; tea; now apply TypeRefl.
  - now do 2 econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - intros; eapply TermPairWCong; tea; eapply TypeRefl; now econstructor.
  - now econstructor.
  - intros; eapply (TermNilCong (A' := A)); tea; now apply TypeRefl.
  - intros; eapply (TermConsCong (A' := A)); tea; now apply TypeRefl.
  - intros; now eapply TermPrfCong.
  - intros; now eapply TermPallCong.
  - intros; now eapply TermProofIrr.
  Qed.

  #[export, refine] Instance ConvNeuDeclProperties : ConvNeuProperties (ta := de) := {}.
  Proof.
  - split; red.
    + intros ?? []; split; tea; now econstructor.
    + intros ??? [] []; split; tea; now econstructor.
  - intros ????? [] ?; split; tea; now econstructor.
  - intros ??????? []; split.
    + now eapply whne_ren.
    + now eapply whne_ren.
    + now eapply typing_wk.
  - now intros ???? [].
  - intros ???; split; now econstructor.
  - intros ???????? [] ?; split; now econstructor.
  - intros ?????????????? [] ; split; now econstructor.
  - intros ?????? []; split; now econstructor.
  - intros ?????? [] ; split; now econstructor.
  - intros ?????? [] ; split; now econstructor.
  - intros * ??????? []; split; now econstructor.
  - intros * ??? [] ?; split; now econstructor.
  - intros * ????? []; split; now econstructor.
  - intros; split; [constructor|constructor|now eapply TermPAbsurdCong].
  (* Stage OB *)
  - intros * hA [] ha hb; split; [now apply whne_tEq|now apply whne_tEq|].
    eapply TermEqCong; tea; now constructor.
  - intros * [] hb; assert [|- Γ] by boundary.
    split; [now apply whne_tEqNatL|now apply whne_tEqNatL|].
    eapply TermEqCong; tea; now do 2 constructor.
  - intros * []; assert [|- Γ] by boundary.
    split; [now apply whne_tEqNatZeroR|now apply whne_tEqNatZeroR|].
    eapply TermEqCong; tea; now do 2 constructor.
  - intros * hm []; assert [|- Γ] by boundary.
    split; [now apply whne_tEqNatSuccR|now apply whne_tEqNatSuccR|].
    eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * hA hAA' [] hb.
    split; [now apply whne_tEqListL|now apply whne_tEqListL|].
    eapply TermEqCong; tea; now constructor.
  - intros * hA hAA' hn [].
    split; [now apply whne_tEqListNilR|now apply whne_tEqListNilR|].
    eapply TermEqCong; tea; now constructor.
  - intros * hA hAA' hc [].
    split; [now apply whne_tEqListConsR|now apply whne_tEqListConsR|].
    eapply TermEqCong; tea; now constructor.
  - intros * hA hB hAA' [] hb.
    split; [now apply whne_tEqSigWL|now apply whne_tEqSigWL|].
    eapply TermEqCong; tea; now constructor.
  - intros * hA hB hAA' hp [].
    split; [now apply whne_tEqSigWR|now apply whne_tEqSigWR|].
    eapply TermEqCong; tea; now constructor.
  - intros * hA hB [] hBB'.
    split; [now apply whne_tEqTyL|now apply whne_tEqTyL|].
    eapply TermEqTyCong; tea; now constructor.
  - intros * hhA hhA' hA hB hAA' [].
    split; [now apply whne_tEqTyR|now apply whne_tEqTyR|].
    eapply TermEqTyCong; tea; now constructor.
  - intros * hne hne' hA hB [] hBB' he he' [].
    split; tea.
    eapply TermCastCong; tea; now constructor.
  - intros * hhA hhA' hA hB hAA' [] he he' ht.
    split; [now apply whne_tCastR|now apply whne_tCastR|].
    eapply TermCastCong; tea; now constructor.
  - intros * hhA hhB hAB hhA' hhB' hAB' hA hB hAA' hBB' he he' ht.
    split; [now apply whne_tCastHead|now apply whne_tCastHead|].
    now eapply TermCastCong.
  - intros * hAB hCD hAA' hCC' he he' [].
    split; [apply whne_tCastSigW; tea; apply PeanoNat.Nat.eqb_refl
      |apply whne_tCastSigW; tea; apply PeanoNat.Nat.eqb_refl|].
    now eapply TermCastCong.
  - intros * hA hC hAA' hCC' he he' [].
    split; [now apply whne_tCastList|now apply whne_tCastList|].
    now eapply TermCastCong.
  - intros * hA hC hAA' hCC' he he' [].
    split; [now apply whne_tCastId|now apply whne_tCastId|].
    now eapply TermCastCong.
  - intros * hne hA hB hAB he ht [].
    split; tea.
    eapply TermTrans; [now eapply TermCastRefl|].
    now eapply TermConv.
  - intros * hne hA hB hAB he ht [].
    split; tea.
    eapply TermTrans; [now eapply TermConv|].
    eapply TermSym; now eapply TermCastRefl.
  Qed.

  #[export, refine] Instance RedTermDeclProperties : RedTermProperties (ta := de) := {}.
  Proof.
  - intros.
    now eapply redtmdecl_wk.
  - intros; now eapply redtmdecl_red.
  - intros. now eapply boundary_red_tm_l.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros; split.
    + repeat (econstructor; tea).
      now eapply boundary_tm_ctx.
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros; split.
    + repeat (econstructor; tea).
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros; now eapply redtmdecl_app.
  - intros * ??? [] ; split.
    + repeat (constructor; tea).
    + now eapply redalg_natElim.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros * ? []; split.
    + repeat (constructor; tea).
    + now eapply redalg_natEmpty.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split; refold.
    + econstructor; now constructor.
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros * [? r ?] ; split; refold.
    + now econstructor.
    + now apply redalg_fst.
    + now econstructor.
  - intros; split; refold.
    + econstructor; now constructor.
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros * [? r ?] ; split; refold.
    + now econstructor.
    + now apply redalg_snd.
    + now econstructor.
  - intros * hA hx hP hhr hy hA' hx' hy' hAA' hxx' hyy' hp; split; refold.
    + eapply wfTermIdElim; tea.
      now eapply decl_refl_conv.
    + eapply redalg_one_step; constructor.
    + now eapply TermIdElimRefl.
  - intros * ????? []; split; refold.
    + now econstructor.
    + now eapply redalg_idElim.
    + econstructor; tea; now (eapply TypeRefl + eapply TermRefl).
  - intros; split; refold.
    + eapply (wfTermProdRec (A := A) (B := B)); tea.
      econstructor; [now econstructor|].
      now eapply TypeSym.
    + eapply redalg_one_step; constructor.
    + now eapply (TermProdRecBeta (A := A) (B := B)).
  - intros * ??? [] ?; split; refold.
    + now econstructor.
    + now eapply redalg_prodRec.
    + econstructor; tea; first [now eapply TypeRefl|now eapply TermRefl].
  - intros; split; refold.
    + eapply wfTermListElim; tea.
      eapply wfTermConv; [now econstructor|].
      now eapply TypeSym, TypeListCong.
    + eapply redalg_one_step; constructor.
    + now eapply TermListElimNil.
  - intros; split; refold.
    + eapply wfTermListElim; tea.
      eapply wfTermConv; [eapply wfTermCons|]; tea.
      * now econstructor.
      * econstructor; tea; now constructor.
      * now eapply TypeSym, TypeListCong.
    + eapply redalg_one_step; constructor.
    + now eapply TermListElimCons.
  - intros * ???? []; split; refold.
    + now econstructor.
    + now eapply redalg_listElim.
    + econstructor; tea; first [now eapply TypeRefl|now eapply TermRefl].
  - intros; now eapply redtmdecl_conv.
  - intros; split.
    + assumption.
    + reflexivity.
    + now econstructor.
  (* Stage OB: [tEq] *)
  - intros * [] ha hb; split; refold.
    + now eapply wfTermEq.
    + now eapply redalg_eq.
    + eapply TermEqCong; tea; now eapply TermRefl.
  - intros * ha hb; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqUnivRed.
  - intros * ha hb; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqPropRed.
  - intros * hP ha hb; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqPrfRed.
  - intros * ha hb; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqEmptyRed.
  - intros * hA hx hy ha hb; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqIdRed.
  - intros * hA hB hf hg; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqPiRed.
  - intros * hA hB hu hv; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqSigRed.
  - intros * [] hb; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqNatL.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * []; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqNatZeroR.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now do 2 constructor].
  - intros * hm []; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqNatSuccR.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now do 2 constructor].
  - intros * hΓ; split; refold.
    + eapply wfTermEq; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqNatZZ.
  - intros * hn; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqNatZS.
  - intros * hm; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqNatSZ.
  - intros * hm hn; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermEq; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqNatSS.
  - intros * hA [] hb; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqListL.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * hA hn []; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqListNilR.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * hA hc []; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqListConsR.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * hA h1 h2; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqListNN.
  - intros * hA h1 h2; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqListNC.
  - intros * hA h1 h2; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermEqListCN.
  - intros * hA hA1 hAA1 hh ht hA2 hAA2 hh' ht'; split; refold.
    + eapply wfTermEq; [now constructor|now eapply decl_cons_conv|now eapply decl_cons_conv].
    + eapply redalg_one_step; constructor.
    + now eapply TermEqListCC.
  - intros * hA hB [] hb; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqSigWL.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * hA hB hp []; split; refold.
    + eapply wfTermEq; tea; now constructor.
    + now eapply redalg_eqSigWR.
    + eapply TermEqCong; tea; [now constructor|now do 2 constructor|now constructor].
  - intros * hA hB hA1 hB1 hA2 hB2 hc1 hc2 ha1 ha2 ha1' ha2' hb1 hb2 hb1' hb2'; split; refold.
    + eapply wfTermEq; [now constructor|now eapply decl_pairW_conv|now eapply decl_pairW_conv].
    + eapply redalg_one_step; constructor.
    + now eapply TermEqSigWRed.
  (* Stage OB: [tEqTy] *)
  - intros * [] hB; split; refold.
    + now eapply wfTermEqTy.
    + now eapply redalg_eqTyL.
    + eapply TermEqTyCong; tea; now constructor.
  - intros * hhA hA []; split; refold.
    + now eapply wfTermEqTy.
    + now eapply redalg_eqTyR.
    + eapply TermEqTyCong; tea; now constructor.
  - intros * hhA hhB hA hB; split; refold.
    + now eapply wfTermEqTy.
    + eapply redalg_one_step; now constructor.
    + now eapply TermEqTyRed.
  (* Stage OB: [tCast] *)
  - intros * [] hB he ht; split; refold.
    + now eapply wfTermCast.
    + now eapply redalg_castL.
    + eapply TermCastCong; tea; [now constructor| |now constructor].
      eapply (decl_eqTy_conv (A := A) (B := B)); tea; now constructor.
  - intros * hiA hA [] he ht; split; refold.
    + now eapply wfTermCast.
    + now eapply redalg_castR.
    + eapply TermCastCong; tea; [now constructor| |now constructor].
      eapply (decl_eqTy_conv (A := A) (B := B)); tea; now constructor.
  - intros * hneA hiB hA hB he []; split; refold.
    + now eapply wfTermCast.
    + now eapply redalg_castNe.
    + eapply TermCastCong; tea; now constructor.
  - intros * he ht; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + eapply TermCastRefl; tea; first [now constructor|now do 2 constructor].
  - intros * he ht; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + eapply TermCastRefl; tea; first [now constructor|now do 2 constructor].
  - intros * he ht; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + eapply TermCastRefl; tea; first [now constructor|now do 2 constructor].
  - intros * he ht; assert [|- Γ] by boundary; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + eapply TermCastRefl; tea; first [now constructor|now do 2 constructor].
  - intros * hP hQ he ht hr; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + eapply TermProofIrr; tea.
      eapply wfTermCast; tea; now constructor.
  - intros * hA hB hA' hB' he hf; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermCastPiRed.
  - intros * hA hB hA' hB' he ht; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + eapply redalg_one_step; constructor.
    + now eapply TermCastSigRed.
  - intros * hA hB hA' hB' he []; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + now eapply redalg_castSigW.
    + assert [Γ |- tSigW gr A B] by now constructor.
      assert [Γ |- tSigW gr A' B'] by now constructor.
      eapply TermCastCong; tea; now eapply TypeRefl.
  - intros * hA hB hA' hB' hA0 hB0 hc he ha hb ha0 hb0; split; refold.
    + eapply wfTermCast; [now constructor|now constructor|exact he|now eapply decl_pairW_conv].
    + eapply redalg_one_step; constructor.
    + now eapply TermCastSigWRed.
  - intros * hA hA' he []; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + now eapply redalg_castList.
    + assert [Γ |- tList A] by now constructor.
      assert [Γ |- tList A'] by now constructor.
      eapply TermCastCong; tea; now eapply TypeRefl.
  - intros * hA hA' he hA0 hAA0; split; refold.
    + eapply wfTermCast; [now constructor|now constructor|exact he|now eapply decl_nil_conv].
    + eapply redalg_one_step; constructor.
    + now eapply TermCastListNilRed.
  - intros * hA hA' he hA0 hAA0 hh htl; split; refold.
    + eapply wfTermCast; [now constructor|now constructor|exact he|now eapply decl_cons_conv].
    + eapply redalg_one_step; constructor.
    + now eapply TermCastListConsRed.
  - intros * hA hx hy hA' hx' hy' he []; split; refold.
    + eapply wfTermCast; tea; now constructor.
    + now eapply redalg_castId.
    + assert [Γ |- tId A x y] by now constructor.
      assert [Γ |- tId A' x' y'] by now constructor.
      eapply TermCastCong; tea; now eapply TypeRefl.
  - intros * hA hx hy hA' hx' hy' he hA0 hx0 hy0 hAA0 hxx0 hyy0 hp; split; refold.
    + eapply wfTermCast; [now constructor|now constructor|exact he|now eapply decl_refl_conv].
    + eapply redalg_one_step; constructor.
    + now eapply TermCastIdReflRed.
  Qed.

  #[export, refine] Instance RedTypeDeclProperties : RedTypeProperties (ta := de) := {}.
  Proof.
  - intros.
    now eapply redtydecl_wk.
  - intros; now eapply redtydecl_red.
  - intros. now eapply boundary_red_ty_l.
  - intros.
    now eapply redtydecl_term.
  - intros; split.
    + assumption.
    + reflexivity.
    + now constructor.
  Qed.

  #[export] Instance DeclarativeTypingProperties : GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End WeakDeclarativeTypingProperties.