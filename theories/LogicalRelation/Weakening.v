From Stdlib Require Import ssrbool CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Escape Irrelevance Symmetry Transitivity.
From Equations Require Import Equations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.



Section Weakenings.
  Context `{GenericTypingProperties}.

  Record kripke@{i j k l} {Γ l A B} {RAB : [LogRel@{i j k l} l | Γ ||- A ≅ B]} := {
    wkRed : forall {Δ} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [LogRel@{i j k l} l | Δ ||- A⟨ρ⟩ ≅ B⟨ρ⟩] ;
    wkRedTm : forall {Δ} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) {t u},
      [Γ ||-<l> t ≅ u : _ | RAB] -> [Δ ||-<l> t⟨ρ⟩ ≅ u⟨ρ⟩ : _ | wkRed ρ wfΔ] ;
  }.
  Arguments kripke {_ _ _ _} _.

  Definition wkStmt@{i j k l} l := (forall Γ A B (R : [LogRel@{i j k l} l | Γ ||- A ≅ B]), kripke R).

  Lemma wkU {Γ Δ l A B} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) (h : [Γ ||-U<l> A ≅ B]) : [Δ ||-U<l> A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. destruct h; econstructor; tea; change U with U⟨ρ⟩; gen_typing. Defined.

  Lemma wkURedTerm {Γ Δ l t} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) :
    URedTm l Γ t -> URedTm l Δ t⟨ρ⟩.
  Proof.
    intros [te]. exists te⟨ρ⟩; change U with U⟨ρ⟩.
    - gen_typing.
    - apply isType_ren; assumption.
  Defined.

  Lemma wkLRU {l}
    (ih : forall l', l' << l -> wkStmt l')
    {Γ A B} {h : [Γ ||-U<l> A ≅ B]} : kripke (LRU_ h).
  Proof.
    unshelve econstructor.
    1: intros; now eapply LRU_, wkU.
    cbn; intros * [??? ?%redTyRecFwd]; unshelve econstructor.
    1,2: now eapply wkURedTerm.
    1: cbn; change U with U⟨ρ⟩; gtyping.
    eapply redTyRecBwd.
    eapply ih; cbn; tea.
    apply URedTy.lt.
  Qed.


  Lemma wkPoly {Γ l shp shp' pos pos' Δ}  (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    PolyRed Γ l shp shp' pos pos' ->
    PolyRed Δ l shp⟨ρ⟩ shp'⟨ρ⟩ pos⟨wk_up shp ρ⟩ pos'⟨wk_up shp' ρ⟩.
  Proof.
    intros []; opector.
    - intros ? ρ' ?; rewrite 2!wk_comp_ren_on; now eapply shpRed.
    - intros ? a b ρ' **; rewrite <-2!wk_up_ren_subst.
      unshelve eapply posRed; tea; eapply irrLREq; tea; now rewrite wk_comp_ren_on.
  Qed.

  Lemma wkParamTy {T Γ A g shp pos Δ} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (wkT : forall g A B, (T g A B)⟨ρ⟩ = T g A⟨ρ⟩ B⟨wk_up A ρ⟩) :
    ParamRedTyPack.ParamTy (T:=T) Γ A g shp pos -> ParamRedTyPack.ParamTy (T:=T) Δ A⟨ρ⟩ g shp⟨ρ⟩ pos⟨wk_up shp ρ⟩.
  Proof.
    intros []; econstructor.
    1: rewrite <- wkT; gtyping.
    1: gtyping.
    eapply wft_wk; tea; gtyping.
  Qed.

  Lemma wkParamRedTy {T Γ l A B Δ} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (wkT : forall g A B, (T g A B)⟨ρ⟩ = T g A⟨ρ⟩ B⟨wk_up A ρ⟩) :
    ParamRedTy T Γ l A B -> ParamRedTy T Δ l A⟨ρ⟩ B⟨ρ⟩.

  Proof.
    intros []; econstructor.
    1,2: now eapply wkParamTy.
    1: gtyping.
    1: rewrite <- 2!wkT; gtyping.
    1: now eapply wkPoly.
    assumption.
  Defined.

  Lemma wkΠ  {Γ Δ A B l} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΠA : [Γ ||-Π< l > A ≅ B]) :
    [Δ ||-Π< l > A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. eapply wkParamRedTy; tea; intros; now rewrite wk_prod. Defined.

  Lemma wkΣ  {Γ Δ A B l} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΣA : [Γ ||-Σ< l > A ≅ B]) :
    [Δ ||-Σ< l > A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. eapply wkParamRedTy; tea; intros; now rewrite wk_sig. Defined.

  Lemma wk_isLRFun {Γ l A B} (ΠA : [Γ ||-Π< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    isLRFun ΠA t -> isLRFun (wkΠ ρ wfΔ ΠA) t⟨ρ⟩.
  Proof.
    intros * [A' t' wtdom convtydom Ht|]; rewrite <-?wk_lam; first [lam_lrfun|constructor]; tea; refold.
    + now eapply wft_wk.
    + now eapply convty_wk.
    + intros Ξ a b ρ' wfΞ *; cbn.
      rewrite <-2!wk_up_ren_subst ; eapply irrLREq.
      1: now rewrite <-wk_up_ren_subst.
      unshelve eapply Ht; tea ; eapply irrLREq; tea; cbn; now rewrite wk_comp_ren_on.
    + cbn; rewrite wk_prod; now eapply convneu_wk.
  Qed.

  Lemma wkPiRedTerm {Γ l A B} (ΠA : [Γ ||-Π< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΠA' := wkΠ ρ wfΔ ΠA) :
    PiRedTm ΠA t -> PiRedTm ΠA' t⟨ρ⟩.
  Proof.
    intros [nf].
    exists (nf⟨ρ⟩); cbn; try change (tProd _ _ _) with ((outTyL ΠA)⟨ρ⟩).
    + now eapply redtmwf_wk.
    + now apply wk_isLRFun.
  Defined.

  Lemma wkLRΠ {Γ l A B} (ΠA : [Γ ||-Π< l > A ≅ B]) : kripke (LRPi' ΠA).
  Proof.
    unshelve econstructor.
    - intros; now apply LRPi', wkΠ.
    - cbn ; intros * []; unshelve econstructor.
      1,2: now apply wkPiRedTerm.
      1: cbn; rewrite wk_prod; now eapply convtm_wk.
    intros Ξ a b ρ' wfΞ hab; cbn; rewrite 2!wk_comp_ren_on.
    eapply irrLREq; [now rewrite <-wk_up_ren_subst| unshelve eapply eqApp; tea].
      eapply irrLREq; tea; cbn; now rewrite wk_comp_ren_on.
  Qed.

  Lemma wk_up_subst1 {Γ Δ F} t a (ρ : Γ ≤ Δ) : t⟨wk_up F ρ⟩[(a⟨ρ⟩)..] = t[a..]⟨ρ⟩.
  Proof. now bsimpl. Qed.

  Lemma wk_isLRPair {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    isLRPair ΣA t -> isLRPair (wkΣ ρ wfΔ ΣA) t⟨ρ⟩.
  Proof.
  intros * [A' B' a b wtydom convtydom wtycod convtycod Hfst Hsnd|]; first [pair_lrpair|unshelve econstructor]; tea; refold.
  all: try first [now eapply wft_wk| now eapply convty_wk].
  + refold; intros Ξ ρ' wfΞ.
    rewrite wk_comp_ren_on; eapply irrLREq; [|now unshelve eapply Hfst].
    cbn; now rewrite wk_comp_ren_on.
  + erewrite <- (wk_up_ren_on _ _ _ A'), wk_up_subst1.
    now eapply wft_wk.
  + cbn; erewrite <- (wk_up_ren_on _ _ _ A'), 2!wk_up_subst1.
    now eapply convty_wk.
  + refold; intros Ξ ρ' wfΞ.
    eapply irrLREq.
    2:rewrite wk_comp_ren_on ; now unshelve apply Hsnd.
    cbn; now rewrite <-wk_up_ren_subst, wk_comp_ren_on.
  + cbn; rewrite wk_sig; now eapply convneu_wk.
  Qed.

  Lemma wkSigRedTerm {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    SigRedTm ΣA t -> SigRedTm (wkΣ ρ wfΔ ΣA) t⟨ρ⟩.
  Proof.
    intros [nf].
    unshelve eexists (nf⟨ρ⟩); try (cbn; rewrite wk_sig).
    + now eapply redtmwf_wk.
    + apply wk_isLRPair; assumption.
  Defined.

  Lemma wkLRΣ {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) : kripke (LRSig' ΣA).
  Proof.
    unshelve econstructor.
    - intros; now apply LRSig', wkΣ.
    - cbn ; intros * []; unshelve econstructor.
      1,2: now apply wkSigRedTerm.
      2: cbn; rewrite wk_sig; now eapply convtm_wk.
      + intros Ξ ρ' wfΞ ; cbn; rewrite 2!wk_comp_ren_on.
        eapply irrLREq; [now rewrite wk_comp_ren_on| now unshelve eapply eqFst].
      + intros Ξ ρ' wfΞ ; cbn.
        eapply irrLREq.
        2: rewrite 2!wk_comp_ren_on; now unshelve eapply eqSnd.
        cbn; now rewrite <-wk_up_ren_subst, wk_comp_ren_on.
  Qed.

  Lemma wkΣw  {Γ Δ A B l} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΣA : [Γ ||-Σw< l > A ≅ B]) :
    [Δ ||-Σw< l > A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. eapply wkParamRedTy; tea; intros; now rewrite wk_sigW. Defined.

  Lemma wkNeNfEq {Γ Δ k k' A} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) :
    [Γ ||-NeNf k ≅ k' : A] -> [Δ ||-NeNf k⟨ρ⟩ ≅ k'⟨ρ⟩ : A⟨ρ⟩].
  Proof.
    intros []; constructor; gen_typing.
  Qed.

  Lemma wk_SigWPropEq {Γ l A B} (ΣA : [Γ ||-Σw< l > A ≅ B]) {t u Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    SigWPropEq ΣA t u -> SigWPropEq (wkΣw ρ wfΔ ΣA) t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [A0 A0' B0 B0' a a' b b' wA wB wa wb wA' wB' wa' wb' cv cv' Hfst Hsnd|].
    - rewrite <- 2!wk_pairW.
      assert [|- Δ,, A0⟨ρ⟩] by (eapply wfc_cons; tea; now eapply wft_wk).
      assert [|- Δ,, A0'⟨ρ⟩] by (eapply wfc_cons; tea; now eapply wft_wk).
      pairw_req; refold.
      all: try first [now eapply wft_wk | now eapply (wft_wk (wk_up _ ρ)) | now eapply ty_wk].
      + refold; intros Ξ ρ' wfΞ.
        rewrite 2!wk_comp_ren_on; eapply irrLREq; [|now unshelve eapply Hfst].
        cbn; now rewrite wk_comp_ren_on.
      + rewrite wk_up_subst1; now eapply ty_wk.
      + rewrite wk_up_subst1; now eapply ty_wk.
      + cbn; rewrite 2!wk_sigW; now eapply convty_wk.
      + cbn; rewrite 2!wk_sigW; now eapply convty_wk.
      + refold; intros Ξ ρ' wfΞ.
        eapply irrLREq.
        2:rewrite 2!wk_comp_ren_on ; now unshelve apply Hsnd.
        cbn; now rewrite <-wk_up_ren_subst, wk_comp_ren_on.
    - constructor; cbn; rewrite wk_sigW; now eapply wkNeNfEq.
  Qed.

  Lemma wkLRΣw {Γ l A B} (ΣA : [Γ ||-Σw< l > A ≅ B]) : kripke (LRSigW' ΣA).
  Proof.
    unshelve econstructor.
    - intros; now apply LRSigW', wkΣw.
    - cbn ; intros * [????? prop]; econstructor; cbn; rewrite ?wk_sigW.
      1,2: now eapply redtmwf_wk.
      1: now eapply convtm_wk.
      now eapply wk_SigWPropEq.
  Qed.

  (** ** Stage O: the grade-0 formers *)

  (** A grade-0 former [T g dom cod⟨↑⟩] weakens to [T g dom⟨ρ⟩ cod⟨ρ⟩⟨↑⟩]: its codomain
      weakens in the outer context. *)

  Lemma wkArr {Γ l shp shp' pos pos' Δ}  (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    ArrRed Γ l shp shp' pos pos' ->
    ArrRed Δ l shp⟨ρ⟩ shp'⟨ρ⟩ pos⟨ρ⟩ pos'⟨ρ⟩.
  Proof.
    intros []; opector.
    - intros ? ρ' ?; rewrite 2!wk_comp_ren_on; now eapply shpRed.
    - intros ? ρ' ?; rewrite 2!wk_comp_ren_on; now eapply posRed.
  Defined.

  Lemma wkParamTy0 {T Γ A g shp pos Δ} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (wkT : forall g A B0, (T g A B0⟨↑⟩)⟨ρ⟩ = T g A⟨ρ⟩ B0⟨ρ⟩⟨↑⟩) :
    ParamRedTyPack0.ParamTy0 (T:=T) Γ A g shp pos -> ParamRedTyPack0.ParamTy0 (T:=T) Δ A⟨ρ⟩ g shp⟨ρ⟩ pos⟨ρ⟩.
  Proof.
    intros []; econstructor.
    1: rewrite <- wkT; gtyping.
    1: gtyping.
    eapply wft_wk; tea.
  Qed.

  Lemma wkParamRedTy0 {T Γ l A B Δ} (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (wkT : forall g A B0, (T g A B0⟨↑⟩)⟨ρ⟩ = T g A⟨ρ⟩ B0⟨ρ⟩⟨↑⟩) :
    ParamRedTy0 T Γ l A B -> ParamRedTy0 T Δ l A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    intros []; econstructor.
    1,2: now eapply wkParamTy0.
    1: gtyping.
    1: rewrite <- 2!wkT; gtyping.
    1: now eapply wkArr.
    assumption.
  Defined.

  Lemma wkΠ0  {Γ Δ A B l} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΠA : [Γ ||-Π0< l > A ≅ B]) :
    [Δ ||-Π0< l > A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. eapply wkParamRedTy0; tea; intros; now rewrite <- wk_prod0. Defined.

  Lemma wkΣ0  {Γ Δ A B l} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΣA : [Γ ||-Σ0< l > A ≅ B]) :
    [Δ ||-Σ0< l > A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. eapply wkParamRedTy0; tea; intros; now rewrite <- wk_sig0. Defined.

  Lemma wkΣw0  {Γ Δ A B l} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΣA : [Γ ||-Σw0< l > A ≅ B]) :
    [Δ ||-Σw0< l > A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. eapply wkParamRedTy0; tea; intros; now rewrite <- wk_sigW0. Defined.

  Lemma wk_isLRFun0 {Γ l A B} (ΠA : [Γ ||-Π0< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    isLRFun0 ΠA t -> isLRFun0 (wkΠ0 ρ wfΔ ΠA) t⟨ρ⟩.
  Proof.
    intros * [A' t' wtdom convtydom Ht|]; rewrite <-?wk_lam; first [lam_lrfun0|constructor]; tea; refold.
    + now eapply wft_wk.
    + now eapply convty_wk.
    + intros Ξ a b ρ' wfΞ ha hb; cbn.
      rewrite <-2!wk_up_ren_subst ; eapply irrLREq.
      1: cbn; now rewrite wk_comp_ren_on.
      unshelve eapply Ht; tea ; eapply irrLREq; tea; cbn; now rewrite wk_comp_ren_on.
    + cbn; rewrite wk_prod0; now eapply convneu_wk.
  Qed.

  Lemma wkPiRedTerm0 {Γ l A B} (ΠA : [Γ ||-Π0< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (ΠA' := wkΠ0 ρ wfΔ ΠA) :
    PiRedTm0 ΠA t -> PiRedTm0 ΠA' t⟨ρ⟩.
  Proof.
    intros [nf].
    exists (nf⟨ρ⟩); cbn.
    + rewrite wk_prod0; now eapply redtmwf_wk.
    + now apply wk_isLRFun0.
  Defined.

  Lemma wkLRΠ0 {Γ l A B} (ΠA : [Γ ||-Π0< l > A ≅ B]) : kripke (LRPi0' ΠA).
  Proof.
    unshelve econstructor.
    - intros; now apply LRPi0', wkΠ0.
    - cbn ; intros * []; unshelve econstructor.
      1,2: now apply wkPiRedTerm0.
      1: cbn; rewrite wk_prod0; now eapply convtm_wk.
    intros Ξ a b ρ' wfΞ ha hb; cbn; rewrite 2!(wk_comp_ren_on (PiRedTmEq0.nf _)).
    eapply irrLREq; [cbn; now rewrite wk_comp_ren_on| unshelve eapply eqApp; tea].
    all: eapply irrLREq; tea; cbn; now rewrite wk_comp_ren_on.
  Qed.

  Lemma wk_isLRPair0 {Γ l A B} (ΣA : [Γ ||-Σ0< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    isLRPair0 ΣA t -> isLRPair0 (wkΣ0 ρ wfΔ ΣA) t⟨ρ⟩.
  Proof.
  intros * [A' B' a b wtydom convtydom wtyfst wtycod convtycod Hsnd|]; first [pair_lrpair0|unshelve econstructor]; tea; refold.
  + now eapply wft_wk.
  + now eapply convty_wk.
  + now eapply ty_wk.
  + erewrite <- (wk_up_ren_on _ _ _ A'), wk_up_subst1.
    now eapply wft_wk.
  + cbn; erewrite <- (wk_up_ren_on _ _ _ A'), wk_up_subst1.
    now eapply convty_wk.
  + refold; intros Ξ ρ' wfΞ.
    eapply irrLREq.
    2:rewrite wk_comp_ren_on ; now unshelve apply Hsnd.
    cbn; now rewrite wk_comp_ren_on.
  + cbn; rewrite wk_sig0; now eapply convneu_wk.
  Qed.

  Lemma wkSigRedTerm0 {Γ l A B} (ΣA : [Γ ||-Σ0< l > A ≅ B]) {t Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    SigRedTm0 ΣA t -> SigRedTm0 (wkΣ0 ρ wfΔ ΣA) t⟨ρ⟩.
  Proof.
    intros [nf].
    unshelve eexists (nf⟨ρ⟩); try (cbn; rewrite wk_sig0).
    + now eapply redtmwf_wk.
    + apply wk_isLRPair0; assumption.
  Defined.

  Lemma wkLRΣ0 {Γ l A B} (ΣA : [Γ ||-Σ0< l > A ≅ B]) : kripke (LRSig0' ΣA).
  Proof.
    unshelve econstructor.
    - intros; now apply LRSig0', wkΣ0.
    - cbn ; intros * []; unshelve econstructor.
      1,2: now apply wkSigRedTerm0.
      1: cbn; rewrite wk_sig0; now eapply convtm_wk.
      intros Ξ ρ' wfΞ ; cbn.
      eapply irrLREq.
      2: rewrite 2!(wk_comp_ren_on (SigRedTmEq0.nf _)); now unshelve eapply eqSnd.
      cbn; now rewrite wk_comp_ren_on.
  Qed.

  Lemma wk_SigWPropEq0 {Γ l A B} (ΣA : [Γ ||-Σw0< l > A ≅ B]) {t u Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    SigWPropEq0 ΣA t u -> SigWPropEq0 (wkΣw0 ρ wfΔ ΣA) t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [A0 A0' B0 B0' a a' b b' wA wB wa wb wA' wB' wa' wb' cv cv' HfstL HfstR Hsnd|].
    - rewrite <- 2!wk_pairW0.
      pairw_req0; refold.
      all: try first [now eapply wft_wk | now eapply ty_wk].
      + cbn; rewrite 2!wk_sigW0; now eapply convty_wk.
      + cbn; rewrite 2!wk_sigW0; now eapply convty_wk.
      + refold; intros Ξ ρ' wfΞ.
        rewrite wk_comp_ren_on; eapply irrLREq; [|now unshelve eapply HfstL].
        cbn; now rewrite wk_comp_ren_on.
      + refold; intros Ξ ρ' wfΞ.
        rewrite wk_comp_ren_on; eapply irrLREq; [|now unshelve eapply HfstR].
        cbn; now rewrite wk_comp_ren_on.
      + refold; intros Ξ ρ' wfΞ.
        eapply irrLREq.
        2:rewrite 2!wk_comp_ren_on ; now unshelve apply Hsnd.
        cbn; now rewrite wk_comp_ren_on.
    - constructor; cbn; rewrite wk_sigW0; now eapply wkNeNfEq.
  Qed.

  Lemma wkLRΣw0 {Γ l A B} (ΣA : [Γ ||-Σw0< l > A ≅ B]) : kripke (LRSigW0' ΣA).
  Proof.
    unshelve econstructor.
    - intros; now apply LRSigW0', wkΣw0.
    - cbn ; intros * [????? prop]; econstructor; cbn; rewrite ?wk_sigW0.
      1,2: now eapply redtmwf_wk.
      1: now eapply convtm_wk.
      now eapply wk_SigWPropEq0.
  Qed.

  Lemma wkNat {Γ A B Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) : [Γ ||-Nat A ≅ B] -> [Δ ||-Nat A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof.
    intros []; constructor.
    all: change tNat with tNat⟨ρ⟩; gtyping.
  Qed.

  Lemma wkEmpty {Γ A B Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) : [Γ ||-Empty A ≅ B] -> [Δ ||-Empty A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof.
    intros []; constructor; change tEmpty with tEmpty⟨ρ⟩; gtyping.
  Qed.

  Lemma wkId@{i j k l} {Γ l A B} (IA : IdRedTy@{i j k l} Γ l A B)
    (ih : kripke@{i j k l} IA.(IdRedTy.tyRed)) {Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    IdRedTy@{i j k l} Δ l A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    unshelve econstructor.
    8,9: erewrite wk_Id; eapply redtywf_wk; tea; apply IA.(IdRedTy.redL) + apply IA.(IdRedTy.redR).
    2: rewrite 2!wk_Id; eapply convty_wk; tea; eapply IA.(IdRedTy.eq).
    - now eapply ih.(wkRed).
    - eapply wkRedTm; now destruct IA.
    - eapply wkRedTm; now destruct IA.
    - apply perLRTm.
  Defined.

  Lemma wkList@{i j k l} {Γ l A B} (LA : ListRedTy@{i j k l} Γ l A B)
    (ih : kripke@{i j k l} LA.(ListRedTy.parRed)) {Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    ListRedTy@{i j k l} Δ l A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    unshelve refine {| ListRedTy.parL := (ListRedTy.parL LA)⟨ρ⟩ ; ListRedTy.parR := (ListRedTy.parR LA)⟨ρ⟩ ;
      ListRedTy.parRed := ih.(wkRed) ρ wfΔ |}.
    - erewrite wk_list; eapply redtywf_wk; tea; apply LA.(ListRedTy.redL).
    - erewrite wk_list; eapply redtywf_wk; tea; apply LA.(ListRedTy.redR).
    - rewrite 2!wk_list; eapply convty_wk; tea; eapply LA.(ListRedTy.eq).
  Defined.

  Lemma wkPropSort {Γ A B Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) : [Γ ||-Prop A ≅ B] -> [Δ ||-Prop A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof.
    intros []; constructor; change tProp with tProp⟨ρ⟩; gtyping.
  Qed.

  Lemma wkPrf {Γ A B Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) (PA : [Γ ||-Prf A ≅ B]) : [Δ ||-Prf A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof.
    destruct PA as [pL pR rL rR wL wR e].
    unshelve eapply (@Build_PrfRedTy _ _ _ _ _ _ _ _ pL⟨ρ⟩ pR⟨ρ⟩).
    - change (tPrf pL⟨ρ⟩) with (tPrf pL)⟨ρ⟩; now eapply redtywf_wk.
    - change (tPrf pR⟨ρ⟩) with (tPrf pR)⟨ρ⟩; now eapply redtywf_wk.
    - change tProp with tProp⟨ρ⟩; now eapply ty_wk.
    - change tProp with tProp⟨ρ⟩; now eapply ty_wk.
    - change tProp with tProp⟨ρ⟩; now eapply convtm_wk.
  Defined.

  Lemma wkLR_rec@{h i j k l} {l} (ih : forall l', l' << l -> wkStmt@{h i j k} l') :
    wkStmt@{i j k l} l.
  Proof.
    intros Γ A B RAB; revert ih; indLR RAB.
    - intros; now apply wkLRU.
    - intros [] _; unshelve econstructor.
      + intros; apply LRne_; econstructor.
        1,2: now eapply redtywf_wk.
        change U with U⟨ρ⟩; gtyping.
      + cbn; intros * []; cbn in *; econstructor; cbn.
        1,2: now eapply redtmwf_wk.
        gtyping.
    - intros; eapply wkLRΠ.
    - intros; unshelve econstructor.
      + intros; now eapply LRNat_, wkNat.
      + intros ???; cbn.
        set (G := _); enough (h : G × (forall t u, NatPropEq Γ t u -> NatPropEq Δ t⟨ρ⟩ u⟨ρ⟩)) by apply h.
        subst G; apply NatRedEqInduction.
        * intros; econstructor; tea; change tNat with tNat⟨ρ⟩; gen_typing.
        * constructor.
        * now constructor.
        * intros; constructor.
          change tNat with tNat⟨ρ⟩.
          now eapply wkNeNfEq.
    - intros; unshelve econstructor.
      + intros; now eapply LREmpty_, wkEmpty.
      + cbn; intros ????? []; econstructor; change tEmpty with tEmpty⟨ρ⟩.
        1,2: now eapply redtmwf_wk.
        now eapply wkNeNfEq.
    - intros; eapply wkLRΣ.
    - intros IA ihty ih; unshelve econstructor.
      + intros ; eapply LRId', wkId; eauto.
      + intros * [????? prop]; econstructor; cbn; rewrite ?wk_Id.
        1,2: now eapply redtmwf_wk.
        1: now eapply convtm_wk.
        destruct prop; constructor; refold; cbn; rewrite ?wk_Id.
        1-4: gtyping.
        1,2: now eapply convty_wk.
        5: now eapply wkNeNfEq.
        all: now eapply ihty.
    - intros; eapply wkLRΣw.
    - intros LA ihpar ih; unshelve econstructor.
      + intros ; eapply LRList', wkList; eauto.
      + intros Δ ρ wfΔ; cbn.
        set (G := _); enough (h : G × (forall t u, ListPropEq LA t u ->
          ListPropEq (wkList LA (ihpar ih) ρ wfΔ) t⟨ρ⟩ u⟨ρ⟩)) by apply h.
        subst G; apply ListRedEqInduction.
        * intros; econstructor; tea; cbn; rewrite ?wk_list.
          1,2: now eapply redtmwf_wk.
          now eapply convtm_wk.
        * intros; constructor; cbn.
          1,2: now eapply wft_wk.
          1,2: now eapply convty_wk.
        * intros; constructor; cbn; tea.
          1,2: now eapply wft_wk.
          1,2: now eapply convty_wk.
          now eapply (ihpar ih).
        * intros; constructor; cbn; rewrite wk_list.
          now eapply wkNeNfEq.
    - intros; unshelve econstructor.
      + intros; now eapply LRPropSort_, wkPropSort.
      + cbn; intros Δ ρ wfΔ t u [nfL nfR rL rR pL pR e sh]; exists nfL⟨ρ⟩ nfR⟨ρ⟩;
          change tProp with tProp⟨ρ⟩.
        1,2: now eapply redtmwf_wk.
        1,2: now eapply isProp_ren.
        1: now eapply convtm_wk.
        now eapply PropNfEq_wk.
    - intros PA _; unshelve econstructor.
      + intros; now eapply LRPrf_, wkPrf.
      + destruct PA as [pL pR rL rR wL wR e]; cbn; intros Δ ρ wfΔ t u [nfL nfR redl redr whl whr nel ner].
        exists nfL⟨ρ⟩ nfR⟨ρ⟩; unfold PrfRedTy.outTy in *; cbn in *.
        1,2: change (tPrf pL⟨ρ⟩) with (tPrf pL)⟨ρ⟩; now eapply redtmwf_wk.
        1,2: now eapply whnf_ren.
        all: intros ?%whne_ren; change (tPrf pL⟨ρ⟩) with (tPrf pL)⟨ρ⟩; eapply convneu_wk; tea;
          first [now apply nel | now apply ner].
    (* Stage O: the grade-0 formers *)
    - intros; eapply wkLRΠ0.
    - intros; eapply wkLRΣ0.
    - intros; eapply wkLRΣw0.
  Qed.

  Theorem wkLR0@{i j k l} : wkStmt@{i j k l} zero.
  Proof.
    eapply wkLR_rec; intros ? h; inversion h.
  Qed.

  Theorem wkLR@{h i j k l} {l}: wkStmt@{i j k l} l.
  Proof.
    intros; eapply wkLR_rec.
    intros ? h; inversion h. eapply wkLR0.
  Qed.


End Weakenings.
