(** * LogRel.TypingProperties.DeclarativeProperties: basic properties of declarative typing, showing it is an instance of generic typing. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.

Import DeclarativeTypingData.

(** ** Stability by weakening *)

Lemma shift_up_ren {Γ Δ t} (ρ : Δ ≤ Γ) : t⟨ρ⟩⟨↑⟩ = t⟨↑ >> up_ren ρ⟩.
Proof. now asimpl. Qed.

Section TypingWk.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩].
  Let PTm (Γ : context) (A t : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
  Let PTyEq (Γ : context) (A B : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ (ρ : Δ ≤ Γ), [|- Δ ] ->
    [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].

  (** Stage O: the shape side conditions are stable by weakening. *)
  Local Ltac shp := first
    [ now apply Shaped_ren | now apply ShapedU_ren
    | now apply Shaped_wk | now apply ShapedU_wk ].

  Theorem typing_wk : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    subst PCon PTy PTm PTyEq PTmEq.
    apply WfDeclInduction.
    - trivial.
    - trivial.
    - intros ? ? IH.
      now econstructor.
    - intros Γ gr A B HA IHA HB IHB Hgr Δ ρ HΔ.
      econstructor ; fold ren_term.
      1: now eapply IHA.
      2: exact Hgr.
      eapply IHB with (ρ := wk_up _ ρ).
      now constructor.
    - intros Γ gr A B B0 HA IHA HB IHB Hgr -> HB0 IHB0 Δ ρ HΔ.
      eapply (wfTypeProd0 (B0 := B0⟨ρ⟩)) ; fold ren_term.
      + now eapply IHA.
      + eapply IHB with (ρ := wk_up _ ρ).
        constructor; tea; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now eapply IHB0.
    - intros; now constructor.
    - intros; now constructor.
    - intros ??????? ih ** ; rewrite <- wk_sig.
      constructor; eauto.
      eapply ih; constructor; eauto.
    - intros Γ gr A B B0 HA IHA HB IHB Hgr -> HB0 IHB0 Δ ρ HΔ.
      eapply (wfTypeSig0 (B0 := B0⟨ρ⟩)) ; fold ren_term.
      + now eapply IHA.
      + eapply IHB with (ρ := wk_up _ ρ).
        constructor; tea; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now eapply IHB0.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      constructor; eauto.
    - intros * _ ihA _ ihB **; rewrite <- wk_sigW.
      constructor; eauto.
      eapply ihB; constructor; eauto.
    - intros Γ gr A B B0 HA IHA HB IHB Hgr -> HB0 IHB0 Δ ρ HΔ.
      eapply (wfTypeSigW0 (B0 := B0⟨ρ⟩)) ; fold ren_term.
      + now eapply IHA.
      + eapply IHB with (ρ := wk_up _ ρ).
        constructor; tea; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now eapply IHB0.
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
    - intros * _ IHA _ IHB Hgr ? ρ ?.
      cbn.
      econstructor.
      1: now eapply IHA.
      2: exact Hgr.
      eapply IHB with (ρ := wk_up _ ρ).
      econstructor ; tea.
      econstructor.
      now eapply IHA.
    - intros * _ IHA _ IHB Hgr -> _ IHB0 Δ ρ HΔ.
      cbn.
      eapply (wfTermProd0 (B0 := B0⟨ρ⟩)).
      + now eapply IHA.
      + eapply IHB with (ρ := wk_up _ ρ).
        econstructor ; tea.
        eapply wfTypeUniv.
        now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now eapply IHB0.
    - intros * _ IHA _ IHt Hgr ? ρ ?.
      econstructor.
      1: now eapply IHA.
      2: exact Hgr.
      eapply IHt with (ρ := wk_up _ ρ).
      econstructor ; tea.
      now eapply IHA.
    - intros * _ IHA _ IHt Hgr -> -> _ IHt0 Δ ρ HΔ.
      cbn.
      eapply (wfTermLam0 (B0 := B0⟨ρ⟩) (t0 := t0⟨ρ⟩)).
      + now eapply IHA.
      + eapply IHt with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHt0.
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
    - intros * ? ihP ? ihhz ? ihhs ? ihn HS **; cbn.
      erewrite subst_ren_wk_up; eapply wfTermNatElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
      * shp.
    - intros; now constructor.
    - intros * ? ihP ? ihe **; cbn.
      erewrite subst_ren_wk_up; eapply wfTermEmptyElim.
      * eapply ihP; econstructor; tea; now econstructor.
      * now eapply ihe.
    - intros ????? ih1 ? ih2 Hgr ** ; rewrite <- wk_sig; cbn.
      constructor.
      3: exact Hgr.
      1: now eapply ih1.
      eapply ih2 ; constructor; eauto.
      now constructor.
    - intros * _ IHA _ IHB Hgr -> _ IHB0 Δ ρ HΔ.
      cbn.
      eapply (wfTermSig0 (B0 := B0⟨ρ⟩)).
      + now eapply IHA.
      + eapply IHB with (ρ := wk_up _ ρ).
        econstructor ; tea.
        eapply wfTypeUniv.
        now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now eapply IHB0.
    - intros ??????? ihA ? ihB ? iha ? ihb **.
      rewrite <- wk_sig; rewrite <- wk_pair.
      constructor; eauto.
      1: eapply ihB; constructor; eauto.
      rewrite <- subst_ren_wk_up.
      now eapply ihb.
    - intros * _ ihA _ ihB _ iha _ ihb Hgr -> _ ihB0 Δ ρ HΔ.
      rewrite <- wk_sig, <- wk_pair.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      eapply (wfTermPair0 (B0 := B0⟨ρ⟩)).
      + now eapply ihA.
      + now eapply ihB.
      + now eapply iha.
      + rewrite <- subst_ren_wk_up; now eapply ihb.
      + exact Hgr.
      + apply wk_shift0.
      + now eapply ihB0.
    - intros; cbn; econstructor; eauto.
    - intros ?????? ih **.
      unshelve erewrite subst_ren_wk_up; tea.
      econstructor; now eapply ih.
    - intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id.
      constructor; eauto.
    - intros * _ IHA _ IHx **; rewrite <- wk_Id, <- wk_refl.
      constructor; eauto.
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
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - intros * _ ihA _ ihB Hgr **; rewrite <- wk_sigW; cbn.
      constructor.
      3: exact Hgr.
      1: now eapply ihA.
      eapply ihB; constructor; eauto.
      now constructor.
    - intros * _ IHA _ IHB Hgr -> _ IHB0 Δ ρ HΔ.
      cbn.
      eapply (wfTermSigW0 (B0 := B0⟨ρ⟩)).
      + now eapply IHA.
      + eapply IHB with (ρ := wk_up _ ρ).
        econstructor ; tea.
        eapply wfTypeUniv.
        now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now eapply IHB0.
    - intros * _ ihA _ ihB _ iha _ ihb **.
      rewrite <- wk_sigW, <- wk_pairW.
      constructor; eauto.
      1: eapply ihB; constructor; eauto.
      rewrite <- subst_ren_wk_up.
      now eapply ihb.
    - intros * _ ihA _ ihB _ iha _ ihb Hgr -> _ ihB0 Δ ρ HΔ.
      rewrite <- wk_sigW, <- wk_pairW.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      eapply (wfTermPairW0 (B0 := B0⟨ρ⟩)).
      + now eapply ihA.
      + now eapply ihB.
      + now eapply iha.
      + rewrite <- subst_ren_wk_up; now eapply ihb.
      + exact Hgr.
      + apply wk_shift0.
      + now eapply ihB0.
    - intros * _ ihA _ ihB _ ihC _ iht _ ihu _ ihSW HS Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tSigW gr A B)).
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; eauto).
      assert [Δ ,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩] by now eapply (ihB _ (wk_up _ ρ)).
      assert [|- Δ ,, tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩] by (constructor; tea; rewrite wk_sigW; now eapply ihSW).
      eapply (wfTermProdRec (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
      + now eapply ihA.
      + tea.
      + rewrite wk_sigW; eapply (ihC _ (wk_up _ ρ)); now rewrite <- wk_sigW.
      + rewrite wk_sigW; now eapply iht.
      + rewrite <- wk_prodRecMotive; eapply (ihu _ (wk_up _ (wk_up _ ρ))).
        now constructor.
      + rewrite wk_sigW; now eapply ihSW.
      + shp.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihA _ ihhd _ ihtl **; cbn; constructor; eauto.
    - intros * _ ihA _ ihP _ ihhn _ ihhc _ ihl HS Δ ρ HΔ.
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
      * shp.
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
    - intros * _ IHt _ IHAB ? ρ ?.
      econstructor.
      1: now eapply IHt.
      now eapply IHAB.
    - intros Γ gr A A' B B' _ IHA _ IHAA' _ IHBB' Hgr ? ρ ?.
      cbn.
      econstructor.
      4: exact Hgr.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
    - intros * _ IHA _ IHAB _ IHCD Hgr -> -> _ IHCD0 Δ ρ HΔ.
      cbn.
      eapply (TypePiCong0 (C0 := C0⟨ρ⟩) (D0 := D0⟨ρ⟩)).
      + now eapply IHA.
      + now eapply IHAB.
      + eapply IHCD with (ρ := wk_up _ ρ).
        econstructor; tea; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHCD0.
    - intros ??????????? ih **.
      do 2 rewrite <- wk_sig; constructor; eauto.
      eapply ih; constructor; eauto.
    - intros * _ IHA _ IHAB _ IHCD Hgr -> -> _ IHCD0 Δ ρ HΔ.
      cbn.
      eapply (TypeSigCong0 (C0 := C0⟨ρ⟩) (D0 := D0⟨ρ⟩)).
      + now eapply IHA.
      + now eapply IHAB.
      + eapply IHCD with (ρ := wk_up _ ρ).
        econstructor; tea; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHCD0.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2!wk_Id; constructor; eauto.
    - intros * ? ihA ? ihAB ? ihCD **; rewrite <- !wk_sigW.
      constructor; eauto.
      eapply ihCD; constructor; eauto.
    - intros * _ IHA _ IHAB _ IHCD Hgr -> -> _ IHCD0 Δ ρ HΔ.
      cbn.
      eapply (TypeSigWCong0 (C0 := C0⟨ρ⟩) (D0 := D0⟨ρ⟩)).
      + now eapply IHA.
      + now eapply IHAB.
      + eapply IHCD with (ρ := wk_up _ ρ).
        econstructor; tea; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHCD0.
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
    - intros Γ gr u t A B _ IHA _ IHt _ IHu Hgr ? ρ ?.
      cbn.
      eapply convtm_meta_conv.
      1: econstructor.
      + now eapply IHA.
      + eapply IHt with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
      + now eapply IHu.
      + exact Hgr.
      + now asimpl.
      + now asimpl.
    - intros * _ IHA _ IHt _ IHa Hgr -> -> _ IHt0 Δ ρ HΔ.
      cbn.
      eapply convtm_meta_conv.
      1: eapply (TermBRed0 (B0 := B0⟨ρ⟩) (t0 := t0⟨ρ⟩)).
      + now eapply IHA.
      + eapply IHt with (ρ := wk_up _ ρ).
        econstructor ; tea.
        now eapply IHA.
      + now eapply IHa.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHt0.
      + now bsimpl.
      + now bsimpl.
    - intros Γ gr A A' B B' _ IHA _ IHAA' _ IHBB' Hgr Δ ρ H.
      cbn.
      econstructor.
      4: exact Hgr.
      + now eapply IHA.
      + now eapply IHAA'.
      + eapply IHBB' with (ρ := wk_up _ ρ).
        pose (IHA _ ρ H).
        econstructor; tea; now econstructor.
    - intros * _ IHA _ IHAB _ IHCD Hgr -> -> _ IHCD0 Δ ρ HΔ.
      cbn.
      eapply (TermPiCong0 (C0 := C0⟨ρ⟩) (D0 := D0⟨ρ⟩)).
      + now eapply IHA.
      + now eapply IHAB.
      + eapply IHCD with (ρ := wk_up _ ρ).
        econstructor; tea; eapply wfTypeUniv; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHCD0.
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
    - intros * _ IHf _ IHa _ IHa' Hgr -> Δ ρ HΔ.
      cbn.
      eapply (TermAppIrr0 (A := A⟨ρ⟩) (B := B0⟨ρ⟩⟨↑⟩)).
      + rewrite wk_prod0. now eapply IHf.
      + now eapply IHa.
      + now eapply IHa'.
      + exact Hgr.
      + reflexivity.
    - intros * _ IHA _ IHA' _ IHA'' _ IHe Hgr ? ρ ?.
      cbn; econstructor; try easy; try exact Hgr.
      apply (IHe _ (wk_up _ ρ)).
      now constructor.
    - intros * _ IHf Hgr ? ρ ?.
      cbn.
      rewrite <- shift_upRen.
      eapply TermFunEta; [now apply IHf | exact Hgr].
    - intros * _ IHA _ IHf _ IHg _ IHe Hgr -> Δ ρ HΔ.
      rewrite <- wk_prod0.
      eapply (TermFunExt0 (B0 := B0⟨ρ⟩)).
      + now eapply IHA.
      + rewrite wk_prod0; now eapply IHf.
      + rewrite wk_prod0; now eapply IHg.
      + assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply IHA).
        rewrite <- !(wk_shift0 (A := A)).
        now eapply (IHe _ (wk_up A ρ)).
      + exact Hgr.
      + reflexivity.
    - intros * ? ih **; cbn; constructor; now apply ih.
    - intros * ? ihP ? ihhz ? ihhs ? ihn HS HS' **; cbn.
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
      * shp.
      * shp.
    - intros * ? ihP ? ihhz ? ihhs HS **.
      erewrite subst_ren_wk_up.
      eapply TermNatElimZero; fold ren_term.
      * eapply ihP; constructor; tea; now constructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * shp.
    - intros * ? ihP ? ihhz ? ihhs ? ihn HS **.
      erewrite subst_ren_wk_up.
      eapply TermNatElimSucc; fold ren_term.
      * eapply ihP; constructor; tea; now constructor.
      * eapply typing_meta_conv.
        1: now eapply ihhz.
        now bsimpl.
      * rewrite wk_elimSuccHypTy.
        now eapply ihhs.
      * now eapply ihn.
      * shp.
    - intros * ? ihP ? ihe **; cbn.
      erewrite subst_ren_wk_up.
      eapply TermEmptyElimCong.
      * eapply ihP; constructor; tea; now constructor.
      * now eapply ihe.
    - intros * ????? ih ** ; do 2 rewrite <- wk_sig.
      constructor; eauto.
      eapply ih; constructor; tea; constructor; eauto.
    - intros * _ IHA _ IHAB _ IHCD Hgr -> -> _ IHCD0 Δ ρ HΔ.
      cbn.
      eapply (TermSigCong0 (B0 := B0⟨ρ⟩) (B0' := B0'⟨ρ⟩)).
      + now eapply IHA.
      + now eapply IHAB.
      + eapply IHCD with (ρ := wk_up _ ρ).
        econstructor; tea; eapply wfTypeUniv; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHCD0.
    - intros * ? ihA₀ ? ihA ? ihA' ? ihB ? ihB' ? iha ? ihb Hgr Δ ρ **.
      rewrite <- wk_sig, <- !wk_pair.
      assert [|-[de] Δ,, A⟨ρ⟩] by now constructor.
      constructor; eauto.
      rewrite <- subst_ren_wk_up; now apply ihb.
    - intros * ? ihp Hgr Δ ρ **.
      rewrite <- wk_sig, <- wk_pair.
      constructor; [rewrite wk_sig; eauto | exact Hgr].
    - intros * _ IHp _ IHq _ IHs Hgr -> Δ ρ HΔ.
      rewrite <- wk_sig0.
      eapply (TermSigExt0 (B0 := B0⟨ρ⟩)).
      + rewrite wk_sig0; now eapply IHp.
      + rewrite wk_sig0; now eapply IHq.
      + now eapply IHs.
      + exact Hgr.
      + reflexivity.
    - intros * ? ih Hgr **. econstructor; [now eapply ih | exact Hgr].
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
    - intros * _ ihA _ ihB _ iha _ ihb Hgr -> _ ihB0 Δ ρ HΔ.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      cbn.
      eapply convtm_meta_conv.
      1: eapply (TermSndBeta0 (B0 := B0⟨ρ⟩)).
      + now eapply ihA.
      + now eapply (ihB _ (wk_up A ρ)).
      + now eapply iha.
      + eapply typing_meta_conv; [now eapply ihb|now bsimpl].
      + exact Hgr.
      + now bsimpl.
      + now eapply ihB0.
      + now bsimpl.
      + reflexivity.
    - intros * _ IHA _ IHx _ IHy **.
      rewrite <- 2! wk_Id; constructor; eauto.
    - intros * _ IHA _ IHx **.
      rewrite <- 2!wk_refl, <- wk_Id; constructor; eauto.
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
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - intros * _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHA' _ IHz _ IHAA' _ IHxy _ IHxz **.
      rewrite <- wk_idElim; erewrite subst_ren_wk_up2.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
      constructor; eauto.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply IHP; constructor; tea.
        rewrite <- wk_Id; constructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
    - intros * ????? ih ** ; rewrite <- !wk_sigW.
      constructor; eauto.
      eapply ih; constructor; tea; constructor; eauto.
    - intros * _ IHA _ IHAB _ IHCD Hgr -> -> _ IHCD0 Δ ρ HΔ.
      cbn.
      eapply (TermSigWCong0 (B0 := B0⟨ρ⟩) (B0' := B0'⟨ρ⟩)).
      + now eapply IHA.
      + now eapply IHAB.
      + eapply IHCD with (ρ := wk_up _ ρ).
        econstructor; tea; eapply wfTypeUniv; now eapply IHA.
      + exact Hgr.
      + now bsimpl.
      + now bsimpl.
      + now eapply IHCD0.
    - intros * _ ihA _ ihB _ ihA' _ ihB' _ ihA'' _ ihB'' _ ihc' _ ihc'' _ iha _ ihb _ iha1 _ ihb1 _ iha2 _ ihb2 Hgr Δ ρ HΔ.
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
      + exact Hgr.
    - intros * _ ihA _ ihB _ ihA' _ ihB' _ ihA'' _ ihB'' _ ihc' _ ihc'' _ ihbb _ iha1 _ ihb1 _ iha2 _ ihb2 Hgr -> -> -> _ ihB0 _ ihB0' _ ihB0'' Δ ρ HΔ.
      rewrite <- wk_sigW, <- !wk_pairW.
      assert [|-[de] Δ,, A⟨ρ⟩] by (constructor; tea; now eapply ihA).
      assert [|-[de] Δ,, A'⟨ρ⟩] by (constructor; tea; now eapply ihA').
      assert [|-[de] Δ,, A''⟨ρ⟩] by (constructor; tea; now eapply ihA'').
      eapply (TermPairWCong0 (B0 := B0⟨ρ⟩) (B0' := B0'⟨ρ⟩) (B0'' := B0''⟨ρ⟩)).
      + now eapply ihA.
      + now eapply (ihB _ (wk_up _ ρ)).
      + now eapply ihA'.
      + now eapply (ihB' _ (wk_up _ ρ)).
      + now eapply ihA''.
      + now eapply (ihB'' _ (wk_up _ ρ)).
      + rewrite 2!wk_sigW; now eapply ihc'.
      + rewrite 2!wk_sigW; now eapply ihc''.
      + rewrite <- subst_ren_wk_up; now apply ihbb.
      + now eapply iha1.
      + rewrite <- subst_ren_wk_up; now apply ihb1.
      + now eapply iha2.
      + rewrite <- subst_ren_wk_up; now apply ihb2.
      + exact Hgr.
      + apply wk_shift0.
      + apply wk_shift0.
      + apply wk_shift0.
      + now eapply ihB0.
      + now eapply ihB0'.
      + now eapply ihB0''.
    - intros * _ ihA _ ihB _ ihC _ iht _ ihu _ ihSW HS HS' Δ ρ HΔ.
      erewrite (subst_ren_wk_up (A := tSigW gr A B)).
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; eauto).
      assert [Δ ,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩] by now eapply (ihB _ (wk_up _ ρ)).
      assert [|- Δ ,, tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩] by (constructor; tea; rewrite wk_sigW; now eapply ihSW).
      eapply (TermProdRecCong (A := A⟨ρ⟩) (B := B⟨wk_up A ρ⟩)).
      + now eapply ihA.
      + tea.
      + rewrite wk_sigW; eapply (ihC _ (wk_up _ ρ)); now rewrite <- wk_sigW.
      + rewrite wk_sigW; now eapply iht.
      + rewrite <- wk_prodRecMotive; eapply (ihu _ (wk_up _ (wk_up _ ρ))).
        now constructor.
      + rewrite wk_sigW; now eapply ihSW.
      + shp.
      + shp.
    - intros * _ ihA _ ihB _ ihC _ ihA' _ ihB' _ ihAB _ iha _ ihb _ iha' _ ihb' _ ihu _ ihSW HS Δ ρ HΔ.
      erewrite (subst_ren_wk_up2 (A := B) (B := A)), (subst_ren_wk_up (A := tSigW gr A B)).
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; eauto).
      assert [Δ ,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩] by now eapply (ihB _ (wk_up _ ρ)).
      assert [|- Δ ,, tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩] by (constructor; tea; rewrite wk_sigW; now eapply ihSW).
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
      + rewrite wk_sigW; now eapply ihSW.
      + shp.
    - intros * _ ihA **; cbn; constructor; eauto.
    - intros * _ ihA _ ihA' _ ihA'' **; cbn; constructor; eauto.
    - intros * _ ihA _ ihA' _ ihA'' _ ihhd _ ihtl **; cbn; constructor; eauto.
    - intros * _ ihA _ ihAA' _ ihP _ ihhn _ ihhc _ ihl HS HS' Δ ρ HΔ.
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
      * shp.
      * shp.
    - intros * _ ihA _ ihP _ ihhn _ ihhc _ ihA' _ ihAA' HS Δ ρ HΔ.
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
      * shp.
    - intros * _ ihA _ ihP _ ihhn _ ihhc _ ihA' _ ihAA' _ ihhd _ ihtl HS Δ ρ HΔ.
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
      * shp.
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

(** ** Stage O: shifting by one, and the [Σʷ] type of a [prodrec] motive *)

Section StageOHelpers.
  Import DeclarativeTypingData.

  Lemma decl_ctx_ext {Γ A} : [Γ |- A] -> [|- Γ,, A].
  Proof.
    intros HA; constructor; [now eapply boundary_ty_ctx | exact HA].
  Qed.

  Lemma decl_shift_ty {Γ A B} : [Γ |- A] -> [Γ |- B] -> [Γ,, A |- B⟨↑⟩].
  Proof.
    intros HA HB; rewrite <- (wk1_ren_on Γ A B).
    eapply typing_wk; first [eassumption | now apply decl_ctx_ext].
  Qed.

  Lemma decl_shift_tm {Γ A t B} : [Γ |- A] -> [Γ |- t : B] -> [Γ,, A |- t⟨↑⟩ : B⟨↑⟩].
  Proof.
    intros HA Ht; rewrite <- (wk1_ren_on Γ A t), <- (wk1_ren_on Γ A B).
    eapply typing_wk; first [eassumption | now apply decl_ctx_ext].
  Qed.

  Lemma decl_shift_convty {Γ A B B'} : [Γ |- A] -> [Γ |- B ≅ B'] -> [Γ,, A |- B⟨↑⟩ ≅ B'⟨↑⟩].
  Proof.
    intros HA HB; rewrite <- (wk1_ren_on Γ A B), <- (wk1_ren_on Γ A B').
    eapply typing_wk; first [eassumption | now apply decl_ctx_ext].
  Qed.

  Lemma decl_shift_convtm {Γ A t t' B} :
    [Γ |- A] -> [Γ |- t ≅ t' : B] -> [Γ,, A |- t⟨↑⟩ ≅ t'⟨↑⟩ : B⟨↑⟩].
  Proof.
    intros HA Ht; rewrite <- (wk1_ren_on Γ A t), <- (wk1_ren_on Γ A t'), <- (wk1_ren_on Γ A B).
    eapply typing_wk; first [eassumption | now apply decl_ctx_ext].
  Qed.

  Lemma sigW_wf_motive {Γ gr A B C} : [Γ,, tSigW gr A B |- C] -> [Γ |- tSigW gr A B].
  Proof.
    intros H; eapply boundary_ctx_tip, boundary_ty_ctx; exact H.
  Qed.

  Lemma sigW_wf_motive_conv {Γ gr A B C C'} :
    [Γ,, tSigW gr A B |- C ≅ C'] -> [Γ |- tSigW gr A B].
  Proof.
    intros H; eapply boundary_ctx_tip, boundary_ty_conv_ctx; exact H.
  Qed.

End StageOHelpers.

(** ** Bundling the properties together in an instance *)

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
    1: intros; now eapply typing_wk.
    (* Stage O: the grade-0 formers. *)
    all: intros Γ gr A B HA HB Hgr;
      first [eapply (wfTypeProd0 (B0 := B)) | eapply (wfTypeSig0 (B0 := B))
        | eapply (wfTypeSigW0 (B0 := B))];
      tea; [now apply decl_shift_ty | reflexivity].
  Qed.

  #[export, refine] Instance TypingDeclProperties : TypingProperties (ta := de) := {}.
  Proof.
    all: try (intros; now econstructor).
    1: intros; now eapply typing_wk.
    (* ty_exp *)
    all: try (intros; econstructor ; tea; now apply TypeSym, RedConvTyC).
    (* Stage O: the grade-0 formers. *)
    all: try (intros Γ gr A B HA HB Hgr;
      first [eapply (wfTermProd0 (B0 := B)) | eapply (wfTermSig0 (B0 := B))
        | eapply (wfTermSigW0 (B0 := B))];
      tea; [eapply (decl_shift_tm (B := U)); [now apply wfTypeUniv|tea] | reflexivity]; fail).
    (* ty_lam0 *)
    all: try (intros Γ gr A B t HA Ht Hgr;
      eapply (wfTermLam0 (B0 := B) (t0 := t)); tea;
      [now apply decl_shift_tm | reflexivity | reflexivity]; fail).
    (* ty_pair0, ty_pairW0 *)
    all: try (intros Γ gr A B a b HA HB Ha Hb Hgr;
      first [eapply (wfTermPair0 (B0 := B)) | eapply (wfTermPairW0 (B0 := B))]; tea;
      [now apply decl_shift_ty | now rewrite shift_one_eq | reflexivity]; fail).
    (* ty_prodRec: the [Σʷ] type is the last entry of the motive's context. *)
    all: intros Γ r gr A B C t u HA HB HC Ht Hu Hs.
    eapply (wfTermProdRec (A := A) (B := B)); tea.
    now eapply sigW_wf_motive.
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
  - intros Γ gr A A' B B' HA HAA' HBB' Hgr.
    eapply (TypePiCong0 (C0 := B) (D0 := B')); tea;
      [now apply decl_shift_convty | reflexivity | reflexivity].
  - now econstructor.
  - intros Γ gr A A' B B' HA HAA' HBB' Hgr.
    eapply (TypeSigCong0 (C0 := B) (D0 := B')); tea;
      [now apply decl_shift_convty | reflexivity | reflexivity].
  - now econstructor.
  - now econstructor.
  - intros Γ gr A A' B B' HA HAA' HBB' Hgr.
    eapply (TypeSigWCong0 (C0 := B) (D0 := B')); tea;
      [now apply decl_shift_convty | reflexivity | reflexivity].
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
  - intros Γ gr A A' B B' HA HAA' HBB' Hgr.
    eapply (TermPiCong0 (C0 := B) (D0 := B')); tea; [|reflexivity|reflexivity].
    eapply (decl_shift_convtm (B := U)); [now apply wfTypeUniv|tea].
  - intros.
    now econstructor.
  - intros Γ gr A A' B B' HA HAA' HBB' Hgr.
    eapply (TermSigCong0 (B0 := B) (B0' := B')); tea; [|reflexivity|reflexivity].
    eapply (decl_shift_convtm (B := U)); [now apply wfTypeUniv|tea].
  - intros.
    eapply TermTrans; [|now eapply TermFunEta].
    eapply TermTrans; [now eapply TermSym, TermFunEta|].
    constructor; tea.
    all: now econstructor.
  - intros Γ gr f g A B HA HB Hf _ Hg _ He Hgr.
    now eapply (TermFunExt0 (B0 := B)).
  - now do 2 econstructor.
  - now do 2 econstructor.
  - now econstructor.
  - intros.
    eapply TermTrans; [|now constructor].
    eapply TermTrans; [eapply TermSym; now constructor|].
    constructor; tea; now apply TypeRefl.
  - intros Γ gr p p' A B HA HB Hp _ Hp' _ Hs Hgr.
    now eapply (TermSigExt0 (B0 := B)).
  - now do 2 econstructor.
  - now econstructor.
  - now econstructor.
  - now econstructor.
  - intros Γ gr A A' B B' HA HAA' HBB' Hgr.
    eapply (TermSigWCong0 (B0 := B) (B0' := B')); tea; [|reflexivity|reflexivity].
    eapply (decl_shift_convtm (B := U)); [now apply wfTypeUniv|tea].
  - intros; eapply TermPairWCong; tea; eapply TypeRefl; now econstructor.
  - intros Γ gr A A' B B' a a' b b' HA HB HA' HB' HAB Hbb Ha Hb Ha' Hb' Hgr.
    eapply (TermPairWCong0 (A := A) (B := B⟨↑⟩) (B0 := B) (B0' := B) (B0'' := B')); tea.
    all: try reflexivity.
    all: try (now apply decl_shift_ty).
    all: try (now rewrite shift_one_eq).
    eapply TypeRefl; eapply (wfTypeSigW0 (B0 := B)); tea; [now apply decl_shift_ty|reflexivity].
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
  - intros Γ gr f g t u A B [] Ht Hu Hgr; split.
    1,2: now econstructor.
    now eapply (TermAppIrr0 (B := B⟨↑⟩)).
  - intros ?????????????? [] ??; split; now econstructor.
  - intros ?????? []; split; now econstructor.
  - intros ?????? [] ?; split; now econstructor.
  - intros ?????? [] ; split; now econstructor.
  - intros * ??????? []; split; now econstructor.
  - intros Γ r gr A B C C' n n' u u' HA HB HC [] Hu Hs Hs'; split.
    1,2: now econstructor.
    eapply TermProdRecCong; tea.
    now eapply sigW_wf_motive_conv.
  - intros * ????? [] ??; split; now econstructor.
  - intros; split; [constructor|constructor|now eapply TermPAbsurdCong].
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
  - intros Γ gr A B t u HA Ht Hu Hgr; split.
    + rewrite <- (shift_one_eq B u).
      eapply wfTermApp; [|tea].
      eapply (wfTermLam0 (B0 := B) (t0 := t)); tea;
        [now apply decl_shift_tm | reflexivity | reflexivity].
    + eapply redalg_one_step.
      rewrite <- (shift_one_eq t u) at 2.
      constructor.
    + rewrite <- (shift_one_eq B u) at 1.
      rewrite <- (shift_one_eq t u) at 2.
      eapply (TermBRed0 (B0 := B) (t0 := t)); tea;
        [now apply decl_shift_tm | reflexivity | reflexivity].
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
  - intros * ??? [] ?; split.
    + repeat (constructor; tea).
    + now eapply redalg_natElim.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros * ? []; split.
    + repeat (constructor; tea).
    + now eapply redalg_natEmpty.
    + constructor; first [eassumption|now apply TermRefl|now apply TypeRefl].
  - intros; split; refold.
    + econstructor; [now constructor|tea].
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros * [? r ?] ?; split; refold.
    + now econstructor.
    + now apply redalg_fst.
    + now econstructor.
  - intros; split; refold.
    + econstructor; now constructor.
    + eapply redalg_one_step; constructor.
    + now constructor.
  - intros Γ gr A B a b HA HB Ha Hb Hgr; split; refold.
    all: assert (e : B = B⟨↑⟩[(tFst gr (tPair gr A B⟨↑⟩ a b))..]) by now rewrite shift_one_eq.
    + rewrite e at 1.
      eapply wfTermSnd, (wfTermPair0 (B0 := B)); tea;
        [now apply decl_shift_ty | now rewrite shift_one_eq | reflexivity].
    + eapply redalg_one_step; constructor.
    + rewrite e at 1.
      eapply (TermSndBeta0 (B0 := B)); tea;
        [now apply decl_shift_ty | now rewrite shift_one_eq | reflexivity].
  - intros * [? r ?] ; split; refold.
    + now econstructor.
    + now apply redalg_snd.
    + now econstructor.
  - intros **; split; refold.
    + econstructor; tea.
      econstructor.
      1: econstructor; tea; now econstructor.
      econstructor.
      1: now econstructor.
      1,2: econstructor; tea.
      1: now econstructor.
      eapply TermTrans; tea; now econstructor.
    + eapply redalg_one_step; constructor.
    + now econstructor.
  - intros * ????? []; split; refold.
    + now econstructor.
    + now eapply redalg_idElim.
    + econstructor; tea; now (eapply TypeRefl + eapply TermRefl).
  - intros; split; refold.
    + eapply (wfTermProdRec (A := A) (B := B)); tea.
      2: now eapply sigW_wf_motive.
      econstructor; [now econstructor|].
      now eapply TypeSym.
    + eapply redalg_one_step; constructor.
    + eapply (TermProdRecBeta (A := A) (B := B)); tea.
      now eapply sigW_wf_motive.
  - intros Γ r gr A B C A' B' a b u HA HB HC HA' HB' Hconv Ha Hb Ha' Hb' Hu Hs Hgr;
      split; refold.
    + eapply (wfTermProdRec (A := A) (B := B⟨↑⟩)); tea.
      1: now apply decl_shift_ty.
      2: now eapply sigW_wf_motive.
      eapply wfTermConv; [eapply (wfTermPairW0 (B0 := B')); tea|].
      1: now apply decl_shift_ty.
      1: now rewrite shift_one_eq.
      1: reflexivity.
      now eapply TypeSym.
    + eapply redalg_one_step; constructor.
    + eapply (TermProdRecBeta (A := A) (B := B⟨↑⟩)); tea.
      all: try (now apply decl_shift_ty).
      all: try (now rewrite shift_one_eq).
      now eapply sigW_wf_motive.
  - intros Γ r gr A B C t t' u HA HB HC [] Hu Hs; split; refold.
    + eapply (wfTermProdRec (A := A) (B := B)); tea.
      now eapply sigW_wf_motive.
    + now eapply redalg_prodRec.
    + eapply (TermProdRecCong (A := A) (B := B)); tea.
      all: first [now eapply TypeRefl|now eapply TermRefl|now eapply sigW_wf_motive].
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
  - intros * ???? [] ?; split; refold.
    + now econstructor.
    + now eapply redalg_listElim.
    + econstructor; tea; first [now eapply TypeRefl|now eapply TermRefl].
  - intros; now eapply redtmdecl_conv.
  - intros; split.
    + assumption.
    + reflexivity.
    + now econstructor.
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