(** * LogRel.Algorithmic.Strengthening: proof of the strengthening property for algorithmic conversions. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationDefinition.
From LogRel.Algorithmic Require Import Bundled.

Import DeclarativeTypingProperties AlgorithmicTypedConvData BundledTypingData.

(** ** Strengthening *)
(** Removing unused variables from a context preserves typing. *)

Section ConvStr.
  
  Let PTyEq (Γ : context) (A B : term) := forall Δ (ρ : Γ ≤ Δ) A' B',
    A = A'⟨ρ⟩ -> B = B'⟨ρ⟩ ->
    [Δ |-[al] A' ≅ B'].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ (ρ : Γ ≤ Δ) A' B',
    A = A'⟨ρ⟩ -> B = B'⟨ρ⟩ ->
    [Δ |-[al] A' ≅h B'].
  Let PNeEq (Γ : context) (A t u : term) := forall Δ (ρ : Γ ≤ Δ) t' u',
    t = t'⟨ρ⟩ -> u = u'⟨ρ⟩ ->
    ∑ A', A = A'⟨ρ⟩ × [Δ |-[al] t' ~ u' ▹ A'].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Δ (ρ : Γ ≤ Δ) t' u',
    t = t'⟨ρ⟩ -> u = u'⟨ρ⟩ ->
    ∑ A', A = A'⟨ρ⟩ × [Δ |-[al] t' ~h u' ▹ A'].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ (ρ : Γ ≤ Δ) t' u' A',
    A = A'⟨ρ⟩ -> t = t'⟨ρ⟩ -> u = u'⟨ρ⟩ ->
    [Δ |-[al] t' ≅ u' : A'].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ (ρ : Γ ≤ Δ) t' u' A',
    A = A'⟨ρ⟩ -> t = t'⟨ρ⟩ -> u = u'⟨ρ⟩ ->
    [Δ |-[al] t' ≅h u' : A'].

  #[local] Ltac push_renaming :=
    repeat match goal with
    | eq : _ = ?t⟨_⟩ |- _ =>
        destruct t ; cbn in * ; try solve [congruence] ;
        inversion eq ; subst ; clear eq
    end.

  Theorem algo_conv_str :
    AlgoConvInductionConcl PTyEq PTyRedEq
      PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    - intros * Hred Hred' ? IH * -> ->.
      eapply credalg_str in Hred as [? [->]], Hred' as [? [->]].
      econstructor ; tea.
      now eapply IH.
    - intros * ? IHA ? IHB ? **.
      push_renaming.
      econstructor.
      + now eapply IHA.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros ; push_renaming.
      econstructor.
    - intros ; push_renaming.
      now econstructor.
    - intros ; push_renaming.
      now econstructor.
    - intros * ? IHA ? IHB ? * ??.
      push_renaming.
      econstructor.
      + now eapply IHA.
      + now eapply IHB with (ρ := wk_up _ ρ).
    - intros * ? IHA ? IHa ? IHa' **.
      push_renaming.
      econstructor.
      + eapply IHA ; reflexivity.
      + eapply IHa ; reflexivity.
      + eapply IHa' ; reflexivity. 
    - intros * ? IHA ? IHB ? **.
      push_renaming.
      econstructor.
      + now eapply IHA.
      + now eapply IHB with(ρ := wk_up _ ρ).
    - intros * ? IHA **.
      push_renaming.
      econstructor.
      now eapply IHA.
    - intros * ?? ? IH ** ; subst.
      edestruct IH as [? [->]].
      1-2 : reflexivity.
      econstructor ; tea.
      all: now eapply whne_ren.
    - intros ; push_renaming.
      eapply typePropConvAlg.
    - intros * ? IHP **.
      push_renaming.
      eapply typePrfCongAlg.
      eapply IHP with (A' := tProp); reflexivity.
    - intros * Hin **.
      push_renaming.
      apply in_ctx_str in Hin as [? [-> ]].
      eexists ; split.
      1: reflexivity.
      eapply section_inj in H1 as ->.
      2: eapply section_wk.
      now econstructor.
    - intros * ? IHm ? IHt **.
      push_renaming.
      edestruct IHm as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split.
      2: econstructor ; tea.
      2: eapply IHt.
      2-4: reflexivity.
      now bsimpl.
    - intros * ? IHn ? IHP ? IHz ? IHs **.
      push_renaming.
      edestruct IHn as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split ; cycle -1.
      1: econstructor ; tea.
      + eapply IHP with (ρ := wk_up tNat ρ).
        all: reflexivity.
      + eapply IHz.
        2-3: reflexivity.
        now bsimpl.
      + eapply IHs.
        2-3: reflexivity.
        unfold elimSuccHypTy ; cbn.
        now bsimpl.
      + now bsimpl.
    - intros * ? IHn ? IHP **.
      push_renaming.
      edestruct IHn as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split ; cycle -1.
      1: econstructor ; tea.
      + eapply IHP with (ρ := wk_up tEmpty ρ).
        all: reflexivity.
      + now bsimpl.
    - intros * ? IHm **.
      push_renaming.
      edestruct IHm as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split.
      2: econstructor ; tea.
      reflexivity.
    - intros * ? IHm **.
      push_renaming.
      edestruct IHm as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split.
      2: econstructor ; tea.
      now bsimpl.
    - intros * ? IHn ? IHP ? IHe **.
      push_renaming.
      edestruct IHn as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split ; cycle -1.
      1: econstructor ; tea.
      + unshelve eapply IHP.
        * unshelve eexists.
          1: exact (_wk_up (_wk_up ρ)).
          evar (A : term) ; replace (tId _ _ _) with A ; subst A.
          1: do 2 eapply well_up ; eauto.
          now bsimpl.
        * reflexivity.
        * reflexivity.
      + eapply IHe.
        2-3: reflexivity.
        now bsimpl.
      + now bsimpl.
    - intros * ? IHn ? IHC ? IHu **.
      push_renaming.
      edestruct IHn as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split ; cycle -1.
      1: econstructor ; tea.
      + eapply IHC with (ρ := wk_up (tSigW _ _ _) ρ).
        all: reflexivity.
      + eapply IHu with (ρ := wk_up _ (wk_up _ ρ)).
        2-3: reflexivity.
        exact (eq_sym (wk_prodRecMotive ρ)).
      + now bsimpl.
    - intros * ? IHn ? IHP ? IHhn ? IHhc **.
      push_renaming.
      edestruct IHn as [? []].
      1-2: reflexivity.
      push_renaming.
      eexists ; split ; cycle -1.
      1: econstructor ; tea.
      + eapply IHP with (ρ := wk_up (tList _) ρ).
        all: reflexivity.
      + eapply IHhn.
        2-3: reflexivity.
        now bsimpl.
      + eapply IHhc.
        2-3: reflexivity.
        symmetry ; first [apply wk_elimConsHypTy | apply elimConsHypTy_ren].
      + now bsimpl.
    - intros * ? IHA **.
      push_renaming.
      eexists ; split ; [reflexivity|].
      eapply neuPAbsurdCongAlg.
      eapply IHA ; reflexivity.
    (* Stage OB: stuck equalities. *)
    - intros * wA wA' ? IHA ? IHa ? IHb **.
      push_renaming.
      edestruct IHA as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqCongAlg.
      1-2: now eapply whne_ren.
      + eassumption.
      + eapply IHa; reflexivity.
      + eapply IHb; reflexivity.
      + reflexivity.
    - intros * ? IHa ? IHb **.
      push_renaming.
      edestruct IHa as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqNatLAlg; [eassumption|eapply IHb; reflexivity].
      reflexivity.
    - intros * ? IHb **.
      push_renaming.
      edestruct IHb as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqNatZeroRAlg; eassumption.
      reflexivity.
    - intros * ? IHm ? IHb **.
      push_renaming.
      edestruct IHb as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqNatSuccRAlg; [eapply IHm; reflexivity|eassumption].
      reflexivity.
    - intros * ? IHA ? IHa ? IHb **.
      push_renaming.
      edestruct IHa as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqListLAlg; [eapply IHA; reflexivity|eassumption|eapply IHb; reflexivity].
      reflexivity.
    - intros * ? IHA ? IHb **.
      push_renaming.
      edestruct IHb as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqListNilRAlg; [eapply IHA; reflexivity|eassumption].
      reflexivity.
    - intros * ? IHA ? IHh ? IHt ? IHb **.
      push_renaming.
      edestruct IHb as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqListConsRAlg; [eapply IHA; reflexivity|eapply IHh; reflexivity
        |eapply IHt; reflexivity|eassumption].
      reflexivity.
    - intros * ? IHA ? IHB ? IHa ? IHb **.
      push_renaming.
      edestruct IHa as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuEqSigWLAlg.
      + eapply IHA; reflexivity.
      + eapply IHB with (ρ := wk_up _ ρ); reflexivity.
      + eassumption.
      + eapply IHb; reflexivity.
      + reflexivity.
    - intros * ? IHA ? IHB ? IHa1 ? IHa2 ? IHb **.
      push_renaming.
      edestruct IHb as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuEqSigWRAlg.
      + eapply IHA; reflexivity.
      + eapply IHB with (ρ := wk_up _ ρ); reflexivity.
      + eapply IHa1; reflexivity.
      + eapply IHa2.
        2-3: reflexivity.
        now bsimpl.
      + eassumption.
      + reflexivity.
    - intros * wA wA' ? IHA ? IHB **.
      push_renaming.
      edestruct IHA as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqTyLAlg.
      1-2: now eapply whne_ren.
      + eassumption.
      + eapply IHB; reflexivity.
      + reflexivity.
    - intros * hA hA' ? IHA wB wB' ? IHB **.
      push_renaming.
      edestruct IHB as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuEqTyRAlg; [now eapply isHeadType_ren|now eapply isHeadType_ren
        |eapply IHA; reflexivity|now eapply whne_ren|now eapply whne_ren|eassumption].
      reflexivity.
    (* Stage OB: stuck casts. *)
    - intros * wc wc' wA wA' ? IHA ? IHB ? IHt **.
      push_renaming.
      edestruct IHA as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      edestruct IHt as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuCastLAlg.
      1-4: now eapply whne_ren.
      + eassumption.
      + eapply IHB; reflexivity.
      + eassumption.
      + reflexivity.
    - intros * hA hA' ? IHA wB wB' ? IHB ? IHt **.
      push_renaming.
      edestruct IHB as [? [? ?]].
      1-2: reflexivity.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuCastRAlg; [now eapply isHeadType_ren|now eapply isHeadType_ren
        |eapply IHA; reflexivity|now eapply whne_ren|now eapply whne_ren|eassumption
        |eapply IHt; reflexivity].
      reflexivity.
    - intros * hA hB eAB hA' hB' eAB' ? IHA ? IHB ? IHt **.
      push_renaming.
      eexists; split; cycle 1.
      1: eapply neuCastHeadAlg; [now eapply isHeadType_ren|now eapply isHeadType_ren
        |now rewrite head_eqb_ren in eAB|now eapply isHeadType_ren|now eapply isHeadType_ren
        |now rewrite head_eqb_ren in eAB'|eapply IHA; reflexivity|eapply IHB; reflexivity
        |eapply IHt; reflexivity].
      reflexivity.
    - intros * ? IHS ? IHS' ? IHt **.
      push_renaming.
      edestruct IHt as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuCastSigWAlg; [eapply IHS; reflexivity|eapply IHS'; reflexivity|eassumption].
      reflexivity.
    - intros * ? IHS ? IHS' ? IHt **.
      push_renaming.
      edestruct IHt as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuCastListAlg; [eapply IHS; reflexivity|eapply IHS'; reflexivity|eassumption].
      reflexivity.
    - intros * ? IHS ? IHS' ? IHt **.
      push_renaming.
      edestruct IHt as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuCastIdAlg; [eapply IHS; reflexivity|eapply IHS'; reflexivity|eassumption].
      reflexivity.
    (* Stage OB: Cast-Refl on neutrals. *)
    - intros * wc ? IHAB ? IHt Δ ρ c' u' ec eu.
      subst u.
      push_renaming.
      edestruct IHt as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuCastReflLAlg; [now eapply whne_ren|eapply IHAB; reflexivity|eassumption].
      reflexivity.
    - intros * wc ? IHAB ? IHt Δ ρ u' c' eu ec.
      subst u.
      push_renaming.
      edestruct IHt as [? [-> ?]].
      1-2: reflexivity.
      eexists; split; cycle 1.
      1: eapply neuCastReflRAlg; [now eapply whne_ren|eapply IHAB; reflexivity|eassumption].
      reflexivity.
    - intros * ? IH red ** ; subst.
      edestruct IH as [? []].
      1-2: reflexivity.
      subst.
      eapply credalg_str in red as [? [-> ]].
      eexists ; split ; [reflexivity|..].
      econstructor ; tea.
      now eapply whnf_ren.
    - intros * red red' red'' ? IH * -> -> ->.
      eapply credalg_str in red as [? [->]], red' as [? [->]], red'' as [? [->]].
      now econstructor.
    - intros * ? IHA ? IHB **.
      push_renaming.
      econstructor.
      + eapply IHA ; reflexivity.
      + eapply IHB with (ρ := wk_up _ ρ).
        all: reflexivity.
    - intros ; push_renaming.
      econstructor.
    - intros ; push_renaming.
      econstructor.
    - intros * ? IH **.
      push_renaming.
      econstructor.
      eapply IH.
      all: reflexivity.
    - intros ; push_renaming.
      econstructor.
    - intros * ?? ? IH **.
      subst.
      push_renaming.
      econstructor.
      1-2: now eapply whnf_ren.
      eapply IH with (ρ := wk_up _ ρ).
      all: now bsimpl.
    - intros * ? IHA ? IHB **.
      push_renaming.
      econstructor.
      + eapply IHA ; reflexivity.
      + eapply IHB with (ρ := wk_up _ ρ).
        all: reflexivity.
    - intros * ?? ? IHf ? IHs **.
      subst.
      push_renaming.
      econstructor.
      1-2: now eapply whnf_ren.
      + eapply IHf ; reflexivity.
      + eapply IHs.
        2-3: reflexivity.
        now bsimpl.
    - intros * ? IHA ? IHa ? IHa' **.
      push_renaming.
      econstructor.
      + eapply IHA ; reflexivity.
      + eapply IHa ; reflexivity.
      + eapply IHa' ; reflexivity.
    - intros **.
      push_renaming.
      now econstructor.
    - intros * ? IHA ? IHB **.
      push_renaming.
      econstructor.
      + eapply IHA ; reflexivity.
      + eapply IHB with (ρ := wk_up _ ρ).
        all: reflexivity.
    - intros * ? IHa ? IHb **.
      push_renaming.
      econstructor.
      + eapply IHa ; reflexivity.
      + eapply IHb.
        2-3: reflexivity.
        now bsimpl.
    - intros * ? IHA **.
      push_renaming.
      econstructor.
      eapply IHA ; reflexivity.
    - intros **.
      push_renaming.
      now econstructor.
    - intros * ? IHh ? IHt **.
      push_renaming.
      econstructor.
      + eapply IHh ; reflexivity.
      + eapply IHt ; reflexivity.
    - intros * ? IH **.
      subst.
      edestruct IH as [? [-> ]].
      1-2: reflexivity.
      econstructor ; tea.
      now eapply isPosType_ren.
    - intros * ? IHP **.
      push_renaming.
      eapply termPrfCongAlg.
      eapply IHP with (A' := tProp); reflexivity.
    - intros * ? IHA ? IHB **.
      push_renaming.
      eapply termPallCongAlg.
      + eapply IHA ; reflexivity.
      + eapply IHB with (ρ := wk_up _ ρ) (A' := tProp).
        all: reflexivity.
    - intros * wt wu ft IHt fu IHu * eA -> ->.
      push_renaming.
      assert (∑ T', whne t' -> [Δ |-[al] t' ~ t' ▹ T']) as [T' HT'].
      { assert (whnf t') as wt' by now eapply whnf_ren.
        eapply whnf_can_whne in wt' as [hc|hn].
        - exists t'; intros hn; exfalso; now eapply can_whne_exclusive.
        - edestruct IHt as [A0 [_ ?]]; [now eapply whne_ren|reflexivity|reflexivity|].
          now exists A0. }
      assert (∑ U', whne u' -> [Δ |-[al] u' ~ u' ▹ U']) as [U' HU'].
      { assert (whnf u') as wu' by now eapply whnf_ren.
        eapply whnf_can_whne in wu' as [hc|hn].
        - exists u'; intros hn; exfalso; now eapply can_whne_exclusive.
        - edestruct IHu as [A0 [_ ?]]; [now eapply whne_ren|reflexivity|reflexivity|].
          now exists A0. }
      eapply termPrfIrrAlg; tea.
      all: now eapply whnf_ren.
  Qed.

End ConvStr.


(** ** Strengthening of untyped conversion *)
(** This will be useful in the coming implication, when we get an induction hypothesis
  that is weakened because of η-expansions. *)

  Section UConvStr.
  
  Let PEq (A B : term) := forall Γ Δ (ρ : Γ ≤ Δ) A' B',
    A = A'⟨ρ⟩ -> B = B'⟨ρ⟩ ->
    [A' ≅ B'].
  Let PRedEq (A B : term) := forall Γ Δ (ρ : Γ ≤ Δ) A' B',
    A = A'⟨ρ⟩ -> B = B'⟨ρ⟩ ->
    [A' ≅h B'].
  Let PNeEq (t u : term) := forall Γ Δ (ρ : Γ ≤ Δ) t' u',
    t = t'⟨ρ⟩ -> u = u'⟨ρ⟩ ->
    [t' ~ u'].

  #[local] Ltac push_renaming :=
    repeat match goal with
    | eq : _ = ?t⟨_⟩ |- _ =>
        destruct t ; cbn in * ; try solve [congruence] ;
        inversion eq ; subst ; clear eq
    end.

  Theorem algo_uconv_str :
    UAlgoConvInductionConcl PEq PRedEq PNeEq.
  Proof.
    subst PEq PRedEq PNeEq.
    apply UAlgoConvInduction.
    - intros * Hred Hred' ? IH * -> ->.
      eapply credalg_str in Hred as [? [->]] , Hred' as [? [->]].
      now econstructor.
    - solve [intros ; push_renaming ; now econstructor].
    - intros * ? IHA ? IHB ? **.
      push_renaming.
      econstructor.
      + now eapply IHA.
      + now unshelve eapply IHB with(ρ := wk_up _ ρ).
    - solve [intros ; push_renaming ; now econstructor].
    - solve [intros ; push_renaming ; now econstructor].
    - intros * ? IH ** ; push_renaming ; econstructor ; now eapply IH.
    - solve [intros ; push_renaming ; now econstructor].
    - intros * ? IH ** ; push_renaming ; econstructor ; now
        unshelve eapply IH with (ρ := wk_up _ ρ).
    - intros * ?? IH ** ; subst ; push_renaming ; econstructor.
      + now eapply whne_ren.
      + unshelve eapply IH with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
    - intros * ?? IH ** ; subst ; push_renaming ; econstructor.
      + now eapply whne_ren.
      + unshelve eapply IH with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
    - intros * ? IHA ? IHB ** ; push_renaming ; econstructor.
      + now eapply IHA.
      + unshelve eapply IHB with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
    - intros * ? IHf ? IHs ** ; push_renaming ; econstructor.
      + now eapply IHf.
      + now eapply IHs.
    - intros * ?? IHf ? IHs ** ; subst ; push_renaming ; econstructor.
      + now eapply whne_ren.
      + now eapply IHf.
      + now eapply IHs.
    - intros * ?? IHf ? IHs ** ; subst ; push_renaming ; econstructor.
      + now eapply whne_ren.
      + now eapply IHf.
      + now eapply IHs.
    - intros * ? IHA ? IHa ? IHa' ** ; push_renaming ; econstructor.
      + now eapply IHA.
      + now eapply IHa.
      + now eapply IHa'.
    - solve [intros ; push_renaming ; now econstructor].
    - intros * ? IHA ? IHB ** ; push_renaming ; econstructor.
      + now eapply IHA.
      + unshelve eapply IHB with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
    - intros * ? IHa ? IHb ** ; push_renaming ; econstructor.
      + now eapply IHa.
      + now eapply IHb.
    - intros * ? IHA ** ; push_renaming ; econstructor.
      now eapply IHA.
    - solve [intros ; push_renaming ; now econstructor].
    - intros * ? IHa ? IHb ** ; push_renaming ; econstructor.
      + now eapply IHa.
      + now eapply IHb.
    - intros * ? IH ** ; subst.
      econstructor.
      now eapply IH.
    - intros ; push_renaming ; eapply PropReflUAlg.
    - intros * ? IH ** ; push_renaming ; eapply PrfCongUAlg ; now eapply IH.
    - intros * ? IHA ? IHB ** ; push_renaming ; eapply PallCongUAlg.
      + now eapply IHA.
      + unshelve eapply IHB with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
    - intros * ht hu ** ; subst ; eapply PrfHeadUAlg ; eapply isPrfHead_ren ; eassumption.
    - intros ; push_renaming.
      eapply section_inj in H1 as ->.
      2: eapply section_wk.
      now econstructor.
    - intros * ? IH ? IH' ** ; push_renaming.
      econstructor.
      + now eapply IH.
      + now eapply IH'.
    - intros * ? IHn ? IHP ? IHz ? IHs ** ; push_renaming.
      econstructor.
      + now eapply IHn.
      + unshelve eapply IHP with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
      + now eapply IHz.
      + now eapply IHs.
    - intros * ? IHn ? IHP ** ; push_renaming.
      econstructor.
      + now eapply IHn.
      + unshelve eapply IHP with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
    - intros * ? IH ** ; push_renaming.
      econstructor.
      now eapply IH.
    - intros * ? IH ** ; push_renaming.
      econstructor.
      now eapply IH.
    - intros * ? IHn ? IHP ? IHr ** ; push_renaming.
      econstructor.
      + now eapply IHn.
      + unshelve eapply IHP with (ρ := wk_up _ (wk_up _ ρ)).
        1-2: assumption.
        all: now bsimpl.
      + now eapply IHr.
    - intros * ? IHn ? IHC ? IHu ** ; push_renaming.
      econstructor.
      + now eapply IHn.
      + unshelve eapply IHC with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
      + unshelve eapply IHu with (ρ := wk_up _ (wk_up _ ρ)).
        1-2: assumption.
        all: now bsimpl.
    - intros * ? IHn ? IHP ? IHhn ? IHhc ** ; push_renaming.
      econstructor.
      + now eapply IHn.
      + unshelve eapply IHP with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
      + now eapply IHhn.
      + now eapply IHhc.
    - intros * ? IHA ** ; push_renaming.
      eapply PAbsurdCongUAlg.
      now eapply IHA.
    (* Stage OB: stuck equalities. *)
    - intros * wA wA' ? IHA ? IHa ? IHb ** ; push_renaming.
      eapply EqCongUAlg; [now eapply whne_ren|now eapply whne_ren|now eapply IHA
        |now eapply IHa|now eapply IHb].
    - intros * ? IHa ? IHb ** ; push_renaming.
      eapply EqNatLUAlg; [now eapply IHa|now eapply IHb].
    - intros * ? IHb ** ; push_renaming.
      eapply EqNatZeroRUAlg; now eapply IHb.
    - intros * ? IHm ? IHb ** ; push_renaming.
      eapply EqNatSuccRUAlg; [now eapply IHm|now eapply IHb].
    - intros * ? IHA ? IHa ? IHb ** ; push_renaming.
      eapply EqListLUAlg; [now eapply IHA|now eapply IHa|now eapply IHb].
    - intros * ? IHA ? IHb ** ; push_renaming.
      eapply EqListNilRUAlg; [now eapply IHA|now eapply IHb].
    - intros * ? IHA ? IHh ? IHt ? IHb ** ; push_renaming.
      eapply EqListConsRUAlg; [now eapply IHA|now eapply IHh|now eapply IHt|now eapply IHb].
    - intros * ? IHA ? IHB ? IHa ? IHb ** ; push_renaming.
      eapply EqSigWLUAlg.
      + now eapply IHA.
      + unshelve eapply IHB with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
      + now eapply IHa.
      + now eapply IHb.
    - intros * ? IHA ? IHB ? IHa1 ? IHa2 ? IHb ** ; push_renaming.
      eapply EqSigWRUAlg.
      + now eapply IHA.
      + unshelve eapply IHB with (ρ := wk_up _ ρ).
        1: assumption.
        all: now bsimpl.
      + now eapply IHa1.
      + now eapply IHa2.
      + now eapply IHb.
    - intros * wA wA' ? IHA ? IHB ** ; push_renaming.
      eapply EqTyLUAlg; [now eapply whne_ren|now eapply whne_ren|now eapply IHA|now eapply IHB].
    - intros * hA hA' ? IHA wB wB' ? IHB ** ; push_renaming.
      eapply EqTyRUAlg; [now eapply isHeadType_ren|now eapply isHeadType_ren|now eapply IHA
        |now eapply whne_ren|now eapply whne_ren|now eapply IHB].
    (* Stage OB: stuck casts. *)
    - intros * wc wc' wA wA' ? IHA ? IHB ? IHt ** ; push_renaming.
      eapply CastLUAlg; [now eapply whne_ren|now eapply whne_ren|now eapply whne_ren
        |now eapply whne_ren|now eapply IHA|now eapply IHB|now eapply IHt].
    - intros * hA hA' ? IHA wB wB' ? IHB ? IHt ** ; push_renaming.
      eapply CastRUAlg; [now eapply isHeadType_ren|now eapply isHeadType_ren|now eapply IHA
        |now eapply whne_ren|now eapply whne_ren|now eapply IHB|now eapply IHt].
    - intros * hA hB eAB hA' hB' eAB' ? IHA ? IHB ? IHt ** ; push_renaming.
      eapply CastHeadUAlg; [now eapply isHeadType_ren|now eapply isHeadType_ren
        |now rewrite head_eqb_ren in eAB|now eapply isHeadType_ren|now eapply isHeadType_ren
        |now rewrite head_eqb_ren in eAB'|now eapply IHA|now eapply IHB|now eapply IHt].
    - intros * ? IHS ? IHS' ? IHt ** ; push_renaming.
      eapply CastSigWUAlg; [now eapply IHS|now eapply IHS'|now eapply IHt].
    - intros * ? IHS ? IHS' ? IHt ** ; push_renaming.
      eapply CastListUAlg; [now eapply IHS|now eapply IHS'|now eapply IHt].
    - intros * ? IHS ? IHS' ? IHt ** ; push_renaming.
      eapply CastIdUAlg; [now eapply IHS|now eapply IHS'|now eapply IHt].
    (* Stage OB: Cast-Refl on neutrals. *)
    - intros * wc ? IHAB ? IHt Γ0 Δ ρ c' u' ec eu.
      subst u; push_renaming.
      eapply CastReflLUAlg; [now eapply whne_ren|now eapply IHAB|now eapply IHt].
    - intros * wc ? IHAB ? IHt Γ0 Δ ρ u' c' eu ec.
      subst u; push_renaming.
      eapply CastReflRUAlg; [now eapply whne_ren|now eapply IHAB|now eapply IHt].
  Qed.

End UConvStr.