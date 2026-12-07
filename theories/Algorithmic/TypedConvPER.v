(** * LogRel.TypedConvPER: algorithmic conversion is symmetric and transitive. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationDefinition.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties.

Import DeclarativeTypingProperties AlgorithmicTypedConvData BundledTypingData.

#[local] Ltac sym_isType :=
  eapply type_isType; [boundary|];
  match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => now eapply algo_conv_wh in H as [] end.
#[local] Ltac sym_prop_refl :=
  eapply TypeRefl; eapply wfTypeProp; eapply boundary_ctx_conv_l; eassumption.

(** ** Symmetry *)

Section Symmetry.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] B ≅ A].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] B ≅h A].
  Let PNeEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    ∑ A', [Δ |-[al] u ~ t ▹ A'] × [Δ |-[de] A ≅ A'].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    ∑ A', [Δ |-[al] u ~h t ▹ A'] × [Δ |-[de] A ≅ A'].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] u ≅ t : A].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] u ≅h t : A].

  Theorem algo_conv_sym :
  BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction.
    - intros.
      econstructor.
      all: intuition eauto.
    - intros * ? IHA ? IHB  **.
      econstructor.
      1: now intuition eauto.
      eapply IHB.
      econstructor ; tea.
      eapply IHA.
    - now econstructor.
    - intros.
      now econstructor.
    - intros.
      now econstructor.
    - intros * ? ihA ? ihB **.
      econstructor.
      1: now eapply ihA.
      eapply ihB.
      econstructor; tea.
      now eapply ihA.
    - intros * ? ihA ? [ihx] ? [ihy] [[]%id_ty_inv []%id_ty_inv] * ?.
      econstructor.
      + now eapply ihA.
      + eapply algo_conv_conv.
        * eapply ihx; tea.
        * now eapply conv_ctx_refl_r.
        * pose proof H as ?%algo_conv_sound;try boundary.
          now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          now symmetry.
        * now eapply stability.
      + eapply algo_conv_conv.
        * eapply ihy; tea.
        * now eapply conv_ctx_refl_r.
        * pose proof H as ?%algo_conv_sound;try boundary.
          now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          now symmetry.
        * now eapply stability.
    - intros * ? ihA ? ihB **.
      econstructor.
      1: now eapply ihA.
      eapply ihB.
      econstructor; tea.
      now eapply ihA.
    - intros * ? ihA **.
      econstructor.
      now eapply ihA.
    - intros * ?? ? IHM  **.
      edestruct IHM as [[U' [IHM' HconvM]] ?] ; tea.
      now econstructor.
    - intros; eapply typePropConvAlg.
    - intros * ? [ihP _] _ Δ HΔ.
      eapply typePrfCongAlg.
      now eapply ihP.
    - intros * HΓ **.
      eapply in_ctx_conv_l in HΓ as [? []] ; tea.
      eexists ; split.
      1: now econstructor.
      now eapply stability.
    - intros * ? IHm ? [IHt Hwft]  **.
      edestruct IHm as [[? [IHm' (?&?&[->])%conv_prod_l]] ?] ; tea ; clear IHm.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in IHm' as [].
      }
      eexists ; split.
      + econstructor.
        1: eassumption.
        eapply algo_conv_conv.
        * now eapply IHt.
        * now eapply conv_ctx_refl_r.
        * now symmetry.
        * eapply stability.
          2: now symmetry.
          boundary.
        * eapply stability.
          2: now symmetry.
          boundary.
      + eapply typing_subst1 ; tea.
        econstructor.
        2: now symmetry.
        eapply stability ; tea.
        now symmetry.
    - intros * ? IHn ? IHP ? IHz ? IHs **.
      edestruct IHn as [[? [IHn' ->%conv_nat_l]] ?] ; tea ; clear IHn.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in IHn' as [].
      }
      eexists ; split.
      1: econstructor ; tea.
      + eapply IHP.
        econstructor ; tea.
        econstructor.
        boundary.
      + eapply algo_conv_conv.
        * now eapply IHz.
        * now eapply conv_ctx_refl_r.
        * eapply stability.
          2: now symmetry.
          eapply typing_subst1.
          2: eapply IHP.
          do 2 econstructor.
          boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHz.
          now boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHz.
          now boundary.
      + eapply algo_conv_conv.
        * now eapply IHs.
        * now eapply conv_ctx_refl_r.
        * eapply stability.
          2: now symmetry.
          destruct IHP.
          eapply elimSuccHypTy_conv ; tea.
          all: now boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHs.
          boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHs.
          boundary.
      + eapply (typing_subst1 _).
        * eapply stability.
          1: now apply conv_neu_sound.
          now symmetry.
        * eapply stability.
          1: now eapply IHP.
          symmetry.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
    - intros * ? IHe ? IHP **.
      edestruct IHe as [[? [IHe' ->%conv_empty_l]] ?] ; tea ; clear IHe.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in IHe' as [].
      }
      eexists ; split.
      1: econstructor ; tea.
      + eapply IHP.
        econstructor ; tea.
        do 2 econstructor.
        boundary.
      + eapply (typing_subst1 _).
        * eapply stability.
          1: now apply conv_neu_sound.
          now symmetry.
        * eapply stability.
          1: now eapply IHP.
          symmetry.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
    - intros * ? [ih ?] **.
      edestruct ih as [? [hconv (?&?&[])%conv_sig_l]]; tea; subst.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in hconv as [].
      }
      eexists; split.
      1: now econstructor.
      now symmetry.
    - intros * ? [ih ?] **.
      edestruct ih as [? [hconv (?&?&[])%conv_sig_l]]; tea; subst.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in hconv as [].
      }
      eexists; split.
      1: now econstructor.
      eapply typing_subst1; tea.
      econstructor.
      eapply stability.
      1: now apply conv_neu_sound.
      now symmetry.
    - intros * ? [ihe ?] ? [ihP] ? [ihhr] [hm hn] * ?.
      edestruct ihe as [? [[hconv hconv']%dup]] ; tea; subst.
      destruct hm as [? [? [? [[->] ]]%termGen']%dup].
      destruct hn as [? [? [? [[->] ]]%termGen']%dup].
      eapply algo_conv_sound in hconv' as []%conv_neu_typing_unique.
      2-3: now eexists ; eapply stability.
      epose proof (idElimConv (e := e) (e' := e')) as (?&?&?&[]) ; tea.
      1-2: eexists ; eapply stability ; tea ; now symmetry.
      1: now symmetry.
      now eapply algo_conv_wh in hconv as [].
      subst.
      eassert [(Δ,, A'),, tId A'⟨wk1 A'⟩ x'⟨wk1 A'⟩ (tRel 0) |-[ al ] P' ≅ P].
      {
        eapply ihP.
        eapply idElimMotiveCtxConv; tea.
        * now symmetry.
        * now symmetry.
        * symmetry ; now econstructor.
      }
      eexists; split.
      1: econstructor; tea.
      + eapply algo_conv_conv.
        * now eapply ihhr.
        * now eapply conv_ctx_refl_r.
        * eapply typing_subst2; tea.
          1: boundary.
          all: cycle -1.
          -- eapply stability ; tea.
             eapply idElimMotiveCtxConv ; tea.
             all: econstructor.
             all: boundary.
          -- eapply convtm_meta_conv.
             1: eapply obs_reflAt_conv.
             8: reflexivity.
             5-6: eassumption.
             5: cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq; reflexivity.
             1-3: boundary.
             eapply wfTermConv; refold; [boundary|eassumption].
        * eapply stability; [| now symmetry]; now boundary.
        * eapply stability; [| now symmetry]; now boundary.
      + eapply stability; tea;[| now symmetry].
        eapply typing_subst2; tea.
        1: boundary.
        1: now eapply stability.
        cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq; tea.
        econstructor; tea.
        1: now apply conv_neu_sound.
        symmetry.
        eapply stability ; tea.
        now econstructor.
    - intros * ? [ih hnn] ? [ihC hC] ? [ihu hu] [hm hn] Δ HΔ.
      assert [Γ,, tSigW gr A B |-[de] C] by boundary.
      assert [|-[de] Γ,, tSigW gr A B] by boundary.
      assert [Γ |-[de] tSigW gr A B] as [HA HB]%dup by boundary.
      eapply sigW_ty_inv in HB as [HA' HB].
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ih as [T [hT eT]]; tea.
      pose proof eT as [A0 [B0 [-> eA eB]]]%conv_sigW_l.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in hT as [].
      }
      assert [Δ |-[de] A] by (eapply stability; tea).
      assert [Δ |-[de] A0] by boundary.
      assert [|-[de] Γ,, A ≅ Δ,, A] by (eapply conv_ccons; tea; now eapply TypeRefl).
      assert [|-[de] Δ,, A ≅ Γ,, A] by now symmetry.
      assert [Δ,, A |-[de] B] by (eapply stability; tea).
      assert [Δ,, A |-[de] B0] by boundary.
      assert [|-[de] Δ,, A0 ≅ Δ,, A] by (eapply conv_ccons; [eapply ctx_refl; boundary| now eapply TypeSym]).
      assert [Δ,, A0 |-[de] B0] by (eapply stability; tea).
      assert [Γ |-[de] tSigW gr A B ≅ tSigW gr A0 B0] by (eapply stability; tea).
      assert [Δ |-[de] tSigW gr A0 B0 ≅ tSigW gr A B] by now eapply TypeSym.
      assert [Γ |-[de] A ≅ A0] by (eapply stability; tea).
      assert [Γ,, A |-[de] B ≅ B0] by (eapply stability; tea).
      assert [|-[de] Γ,, tSigW gr A B ≅ Δ,, tSigW gr A0 B0] by now eapply conv_ccons.
      assert [|-[de] Γ,, A,, B ≅ Δ,, A0,, B0] by (eapply conv_ccons; [eapply conv_ccons|]; tea).
      assert [|-[de] Δ,, A0,, B0 ≅ Γ,, A,, B] as HΔAB by now symmetry.
      assert [|-[de] Δ,, tSigW gr A0 B0 ≅ Γ,, tSigW gr A B] by now symmetry.
      assert [Δ,, tSigW gr A0 B0 |-[de] C' ≅ C] by (eapply stability; [now eapply TypeSym|]; tea).
      assert [Γ |-[de] n ≅ n' : tSigW gr A B] by now eapply conv_neu_sound.
      eexists; split.
      1: eapply (neuProdRecCong (A := A0) (B := B0)); tea.
      + now eapply ihC.
      + eapply algo_conv_conv.
        * now eapply ihu.
        * eapply ctx_refl; boundary.
        * eapply TypeSym, prodRecMotive_conv_annot; tea.
        * eapply stability; [|exact HΔAB]; boundary.
        * eapply stability; [|exact HΔAB]; boundary.
      + eapply stability; [|exact HΔ'].
        now eapply typing_subst1.
    - intros * ? [ih hnn] ? [ihP hP] ? [ihhn hhn] ? [ihhc hhc] [hm hm'] Δ HΔ.
      destruct (listElim_neu_annot Γ A A' A'' P P' hn hn' hc hc' n n' hnn (hm, hm'))
        as [eA'' eAA' HA HP HP' Hhn Hhn' Hhc Hhc'].
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      assert [Γ |-[de] tList A ≅ tList A'] by now constructor.
      assert [|-[de] Γ,, tList A ≅ Δ,, tList A'] by now eapply conv_ccons.
      assert [Γ |-[de] n ≅ n' : tList A] by (eapply TermConv; [now eapply conv_neu_sound|]; now constructor).
      assert [Γ |-[de] P[(tNil A)..] ≅ P'[(tNil A')..]].
      {
        eapply typing_subst1; [|exact hP].
        eapply TermNilCong; tea. now eapply TypeRefl.
      }
      assert [Γ |-[de] elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' P']
        by now eapply elimConsHypTy_conv.
      edestruct ih as [T [hT eT]]; tea.
      pose proof eT as [A0 [-> eA0]]%conv_list_l.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in hT as [].
      }
      eexists; split.
      1: eapply (neuListElimCong (A'' := A0)); tea.
      + now eapply ihP.
      + eapply algo_conv_conv.
        * now eapply ihhn.
        * eapply ctx_refl; boundary.
        * now eapply stability.
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply algo_conv_conv.
        * now eapply ihhc.
        * eapply ctx_refl; boundary.
        * now eapply stability.
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply stability; [|exact HΔ'].
        now eapply typing_subst1.
    - intros * ? [ihA hA] _ Δ HΔ.
      eexists; split.
      1: eapply neuPAbsurdCongAlg; now eapply ihA.
      eapply stability; [exact hA|now symmetry].
    (* Stage OB: stuck equalities and casts. *)
    - intros * wA wA' ? [ihA dA] ? [iha da] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      assert [Γ |-[de] A ≅ A'] as eAA' by (eapply convUniv; now eapply conv_neu_sound).
      edestruct ihA as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_univ_l; tea.
      eexists; split.
      1: eapply neuEqCongAlg; [exact wA'|exact wA|exact hT| |].
      3: sym_prop_refl.
      + eapply algo_conv_conv; [now eapply iha|now eapply conv_ctx_refl_r|..].
        * eapply stability; [exact eAA'|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply algo_conv_conv; [now eapply ihb|now eapply conv_ctx_refl_r|..].
        * eapply stability; [exact eAA'|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
    - intros * ? [iha da] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct iha as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_nat_l; tea.
      eexists; split; [eapply neuEqNatLAlg; [exact hT|now eapply ihb]|sym_prop_refl].
    - intros * ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihb as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_nat_l; tea.
      eexists; split; [now eapply neuEqNatZeroRAlg|sym_prop_refl].
    - intros * ? [ihm dm] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihb as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_nat_l; tea.
      eexists; split; [eapply neuEqNatSuccRAlg; [now eapply ihm|exact hT]|sym_prop_refl].
    - intros * ? [ihA dA] ? [iha da] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct iha as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as [Ax [-> _]]%conv_list_l; tea.
      eexists; split.
      1: eapply neuEqListLAlg; [now eapply ihA|exact hT|].
      2: sym_prop_refl.
      eapply algo_conv_conv; [now eapply ihb|now eapply conv_ctx_refl_r|..].
      + eapply stability; [|exact HΔ']; now eapply TypeListCong.
      + eapply stability; [|exact HΔ']; boundary.
      + eapply stability; [|exact HΔ']; boundary.
    - intros * ? [ihA dA] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihb as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as [Ax [-> _]]%conv_list_l; tea.
      eexists; split; [eapply neuEqListNilRAlg; [now eapply ihA|exact hT]|sym_prop_refl].
    - intros * ? [ihA dA] ? [ihh dh] ? [iht dt] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihb as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as [Ax [-> _]]%conv_list_l; tea.
      eexists; split.
      1: eapply neuEqListConsRAlg; [now eapply ihA| | |exact hT].
      3: sym_prop_refl.
      + eapply algo_conv_conv; [now eapply ihh|now eapply conv_ctx_refl_r|..].
        * eapply stability; [exact dA|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply algo_conv_conv; [now eapply iht|now eapply conv_ctx_refl_r|..].
        * eapply stability; [|exact HΔ']; now eapply TypeListCong.
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
    - intros * ? [ihA dA] ? [ihB dB] ? [iha da] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      assert [Γ |-[de] A] by boundary.
      assert [|-[de] Γ,, A ≅ Δ,, A'] by (eapply conv_ccons; tea).
      edestruct iha as [Tx [hT eT]]; tea.
      eexists; split.
      1: eapply neuEqSigWLAlg; [now eapply ihA|now eapply ihB|exact hT|].
      2: sym_prop_refl.
      eapply algo_conv_conv; [now eapply ihb|now eapply conv_ctx_refl_r|..].
      + eapply stability; [|exact HΔ']; now eapply TypeSigWCong.
      + eapply stability; [|exact HΔ']; boundary.
      + eapply stability; [|exact HΔ']; boundary.
    - intros * ? [ihA dA] ? [ihB dB] ? [iha1 da1] ? [iha2 da2] ? [ihb db] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      assert [Γ |-[de] A] by boundary.
      assert [|-[de] Γ,, A ≅ Δ,, A'] by (eapply conv_ccons; tea).
      assert [Γ |-[de] B[a1..] ≅ B'[a1'..]] by (eapply typing_subst1; tea).
      edestruct ihb as [Tx [hT eT]]; tea.
      eexists; split.
      1: eapply neuEqSigWRAlg; [now eapply ihA|now eapply ihB| | |exact hT].
      3: sym_prop_refl.
      + eapply algo_conv_conv; [now eapply iha1|now eapply conv_ctx_refl_r|..].
        * eapply stability; [exact dA|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply algo_conv_conv; [now eapply iha2|now eapply conv_ctx_refl_r|..].
        * eapply stability; [eassumption|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
    - intros * wA wA' ? [ihA dA] ? [ihB dB] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihA as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_univ_l; tea.
      eexists; split; [eapply neuEqTyLAlg; [exact wA'|exact wA|exact hT|now eapply ihB]|sym_prop_refl].
    - intros * hA hA' ? [ihA dA] wB wB' ? [ihB dB] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihB as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_univ_l; tea.
      eexists; split.
      1: eapply neuEqTyRAlg; [exact hA'|exact hA|now eapply ihA|exact wB'|exact wB|exact hT].
      sym_prop_refl.
    - intros * w w' wA wA' ? [ihA dA] ? [ihB dB] ? [iht dt] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihA as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_univ_l; tea.
      edestruct iht as [Tx' [hT' eT']]; tea.
      eexists; split.
      1: eapply neuCastLAlg; [exact w'|exact w|exact wA'|exact wA|exact hT|now eapply ihB|exact hT'].
      eapply stability; [exact dB|exact HΔ'].
    - intros * hA hA' ? [ihA dA] wB wB' ? [ihB dB] ? [iht dt] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct ihB as [Tx [hT eT]]; tea.
      assert (isType Tx) by sym_isType.
      pose proof eT as ->%conv_univ_l; tea.
      eexists; split.
      1: eapply neuCastRAlg; [exact hA'|exact hA|now eapply ihA|exact wB'|exact wB|exact hT|].
      + eapply algo_conv_conv; [now eapply iht|now eapply conv_ctx_refl_r|..].
        * eapply stability; [exact dA|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply stability; [|exact HΔ']; eapply convUniv; now eapply conv_neu_sound.
    - intros * hA hB eAB hA' hB' eA'B' ? [ihA dA] ? [ihB dB] ? [iht dt] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      eexists; split.
      1: eapply neuCastHeadAlg; [exact hA'|exact hB'|exact eA'B'|exact hA|exact hB|exact eAB
        |now eapply ihA|now eapply ihB|].
      + eapply algo_conv_conv; [now eapply iht|now eapply conv_ctx_refl_r|..].
        * eapply stability; [exact dA|exact HΔ'].
        * eapply stability; [|exact HΔ']; boundary.
        * eapply stability; [|exact HΔ']; boundary.
      + eapply stability; [exact dB|exact HΔ'].
    - intros * ? [ihA dA] ? [ihC dC] ? [iht dt] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct iht as [Tx [hT eT]]; tea.
      eexists; split.
      1: eapply neuCastSigWAlg; [now eapply ihA|now eapply ihC|exact hT].
      eapply stability; [exact dC|exact HΔ'].
    - intros * ? [ihA dA] ? [ihC dC] ? [iht dt] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct iht as [Tx [hT eT]]; tea.
      eexists; split.
      1: eapply neuCastListAlg; [now eapply ihA|now eapply ihC|exact hT].
      eapply stability; [exact dC|exact HΔ'].
    - intros * ? [ihA dA] ? [ihC dC] ? [iht dt] _ Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      edestruct iht as [Tx [hT eT]]; tea.
      eexists; split.
      1: eapply neuCastIdAlg; [now eapply ihA|now eapply ihC|exact hT].
      eapply stability; [exact dC|exact HΔ'].
    - intros * w hAB [ihAB dAB] ? [iht dt] [hm hn] Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      pose proof hm as [? (?&[-> HA HB ? Ht]&?)%termGen'].
      edestruct iht as [Tx' [hT' eT']]; tea.
      pose proof dt as [_ hu _]%conv_neu_typing_unique.
      eexists; split.
      1: eapply neuCastReflRAlg; [exact w|eapply algo_conv_ty_ctx; tea|exact hT'].
      eapply TypeTrans; [|exact eT'].
      eapply stability; [|exact HΔ'].
      eapply TypeTrans; [eapply TypeSym; exact dAB|].
      eapply TypeSym; now eapply hu.
    - intros * w hAB [ihAB dAB] ? [iht dt] [hm hn] Δ HΔ.
      assert [|-[de] Δ ≅ Γ] as HΔ' by now symmetry.
      pose proof hn as [? (?&[-> HA HB ? Ht]&?)%termGen'].
      edestruct iht as [Tx' [hT' eT']]; tea.
      pose proof dt as [_ _ hu]%conv_neu_typing_unique.
      eexists; split.
      1: eapply neuCastReflLAlg; [exact w|eapply algo_conv_ty_ctx; tea|exact hT'].
      eapply stability; [|exact HΔ'].
      eapply TypeTrans; [now eapply hu|exact dAB].
    - intros * ? IHm  **.
      edestruct IHm as [[A'' [IHm' Hconv]] ?] ; tea ; clear IHm.
      assert [Δ |-[de] A' ≅ A''] as Hconv'.
      {
        etransitivity ; tea.
        symmetry.
        eapply RedConvTyC, subject_reduction_type ; tea.
        eapply stability.
        2: now symmetry.
        boundary.
      }
      pose proof Hconv' as [? []]%red_ty_complete_l.
      2: now eapply type_isType ; boundary.
      eexists ; split.
      + econstructor.
        * eassumption.
        * now eapply redty_red.
        * gen_typing.
      + etransitivity ; tea.
        now eapply RedConvTyC.
    - intros.
      econstructor.
      all: intuition eauto.
    - intros * ? IHA ? IHB **.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      econstructor ; tea.
      now econstructor ; intuition eauto.
    - now econstructor.
    - now econstructor.
    - intros * ? IH **.
      econstructor.
      now eapply IH.
    - now econstructor.
    - intros * ? ? ? IH [Hf] **.
      econstructor.
      1-2: assumption.
      eapply IH.
      econstructor ; tea.
      eapply boundary, prod_ty_inv in Hf as [].
      now econstructor.
    - intros * ? ihA ? ihB ? ihSig **.
      econstructor.
      1: now eapply ihA.
      eapply ihB; econstructor; tea.
      econstructor; now eapply ihA.
    - intros * ??? [ihFst] ? [ihSnd] [ihp ihq] **.
      econstructor; tea.
      1: now eapply ihFst.
      assert [Δ |-[ de ] B[(tFst gr p)..] ≅ B[(tFst gr q)..]]. 1:{
        eapply stability; [|now symmetry].
        eapply typing_subst1; tea.
        eapply boundary, sig_ty_inv in ihp as [].
        now econstructor.
      }
      eapply algo_conv_conv.
      * eapply ihSnd; tea.
      * eapply ctx_refl; now boundary.
      * tea.
      * eapply wfTermConv; refold.
        1: eapply stability.
        2,3: now symmetry.
        now econstructor.
      * eapply stability; [now econstructor| now symmetry].
    - intros * ? [ihA] ? [ihx] ? [ihy] [[? [[->]]]%termGen' [? [[->]]]%termGen'] * ?.
      econstructor.
      + now eapply ihA.
      + eapply algo_conv_conv.
        * eapply ihx; tea.
        * now eapply conv_ctx_refl_r.
        * constructor.
          pose proof H as ?%algo_conv_sound;try boundary.
          now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          symmetry; now econstructor.
        * now eapply stability.
      + eapply algo_conv_conv.
        * eapply ihy; tea.
        * now eapply conv_ctx_refl_r.
        * pose proof H as ?%algo_conv_sound;try boundary.
          econstructor; now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          econstructor; now symmetry.
        * now eapply stability.
    - econstructor.
    - intros * ? ihA ? ihB ? ihSig **.
      econstructor.
      1: now eapply ihA.
      eapply ihB; econstructor; tea.
      econstructor; now eapply ihA.
    - intros * ? [iha ha] ? [ihb hb] [hp hq] Δ HΔ.
      econstructor.
      1: now eapply iha.
      assert [Γ |-[de] tSigW gr A B] as [? HB]%sigW_ty_inv by boundary.
      assert [Δ |-[ de ] B[a..] ≅ B[a'..]].
      1:{
        eapply stability; [|now symmetry].
        eapply typing_subst1; tea.
        now eapply TypeRefl.
      }
      eapply algo_conv_conv.
      * now eapply ihb.
      * eapply ctx_refl; now boundary.
      * eassumption.
      * eapply stability; [|now symmetry]; boundary.
      * eapply stability; [|now symmetry]; boundary.
    - intros * ? ihA ? **.
      econstructor.
      now eapply ihA.
    - intros **.
      now econstructor.
    - intros * ? [ihh hh] ? [iht ht] [] Δ HΔ.
      econstructor.
      + now eapply ihh.
      + now eapply iht.
    - intros * ? IH  **.
      edestruct IH as [[? []] ?] ; tea.
      now econstructor.
    - intros * ? [ihP _] _ Δ HΔ.
      eapply termPrfCongAlg.
      now eapply ihP.
    - intros * ? [ihA hA] ? [ihB hB] _ Δ HΔ.
      eapply termPallCongAlg.
      1: now eapply ihA.
      eapply ihB.
      econstructor; tea.
    - intros * wt wu ft IHt fu IHu _ Δ HΔ.
      assert (∑ T', whne u -> [Δ |-[al] u ~ u ▹ T']) as [T' HT'].
      { eapply whnf_can_whne in wu as [hc|hn] ; [|edestruct (fst (IHu hn)) as [A0 [? _]] ; tea].
        - exists u; intros hn; exfalso; now eapply can_whne_exclusive.
        - now exists A0. }
      assert (∑ U', whne t -> [Δ |-[al] t ~ t ▹ U']) as [U' HU'].
      { eapply whnf_can_whne in wt as [hc|hn] ; [|edestruct (fst (IHt hn)) as [A0 [? _]] ; tea].
        - exists t; intros hn; exfalso; now eapply can_whne_exclusive.
        - now exists A0. }
      now eapply termPrfIrrAlg.
  Qed.

End Symmetry.

(** ** Transitivity *)

(** Stage OB: with Cast-Refl ([neuCastReflLAlg], [neuCastReflRAlg]) the usual proof of
  transitivity (induction on the first derivation, inversion of the second) breaks down: a
  Cast-Refl derivation [X ~ tCast A B e t] (from [A ≅ B] and [X ~ t]) followed by a cast
  congruence [tCast A B e t ~ tCast A' B' e' t'] needs [A' ≅ B'], that is the chain
  [A' ≅ A ≅ B ≅ B'], and only [A ≅ B] is a subderivation of the first derivation.  We therefore
  show transitivity in a two-sided form: from [X ≅ A], [A ≅ B] and [B ≅ Y], get [X ≅ Y], by
  induction on the middle derivation and inversion of the two outer ones (with well-founded
  induction on [X] and [Y] for Cast-Refl in the outer derivations).  The usual statement follows
  with left reflexivity ([algo_conv_lrefl]). *)

Lemma tr3_wf (P : term -> term -> Type) :
  (forall X Y, (forall X', term_subterm X' X -> forall Y', P X' Y') ->
    (forall Y', term_subterm Y' Y -> P X Y') -> P X Y) ->
  forall X Y, P X Y.
Proof.
  intros H X.
  pattern X; apply (well_founded_induction_type well_founded_term_subterm); clear X.
  intros X IHX Y.
  pattern Y; apply (well_founded_induction_type well_founded_term_subterm); clear Y.
  intros Y IHY.
  exact (H X Y IHX IHY).
Qed.

Section TransitivityAux.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Lemma tyconv_inv Γ A B : [Γ |-[al] A ≅ B] ->
    ∑ A' B', [× [A ⤳* A'], [B ⤳* B'] & [Γ |-[al] A' ≅h B']].
  Proof.
    intros h; inversion h; subst; do 2 eexists; split; eassumption.
  Qed.

  Lemma tmconv_inv Γ A t u : [Γ |-[al] t ≅ u : A] ->
    ∑ A' t' u', [× [A ⤳* A'], [t ⤳* t'], [u ⤳* u'] & [Γ |-[al] t' ≅h u' : A']].
  Proof.
    intros h; inversion h; subst; do 3 eexists; split; eassumption.
  Qed.

  Lemma nered_inv Γ A m n : [Γ |-[al] m ~h n ▹ A] ->
    ∑ A0, [× [Γ |-[al] m ~ n ▹ A0], [A0 ⤳* A] & whnf A].
  Proof.
    intros h; inversion h; subst; eexists; split; eassumption.
  Qed.

  Lemma tyred_whnf Γ A B : [Γ |-[al] A ≅h B] -> whnf A × whnf B.
  Proof.
    intros h; apply algo_conv_wh in h as []; split; now eapply isType_whnf.
  Qed.

  Lemma tmred_whnf Γ A t u : [Γ |-[al] t ≅h u : A] -> [× whnf t, whnf u & isType A].
  Proof.
    intros h; now apply algo_conv_wh in h.
  Qed.

  Lemma ne_whne Γ A m n : [Γ |-[al] m ~ n ▹ A] -> whne m × whne n.
  Proof.
    intros h; now apply algo_conv_wh in h.
  Qed.

  Lemma neh_whne Γ A m n : [Γ |-[al] m ~h n ▹ A] -> [× whne m, whne n & whnf A].
  Proof.
    intros h; now apply algo_conv_wh in h.
  Qed.

  Lemma head_whnf A : isHeadType A -> whnf A.
  Proof.
    intros []; now constructor.
  Qed.

  Lemma ty_of_ne Γ M N T : whne M -> whne N -> [Γ |-[al] M ~ N ▹ T] -> [Γ |-[al] M ≅ N].
  Proof.
    intros; econstructor; [reflexivity|reflexivity|].
    now eapply typeNeuConvAlg.
  Qed.

  Lemma ty_of_neh Γ M N T : [Γ |-[al] M ~h N ▹ T] -> [Γ |-[al] M ≅ N].
  Proof.
    intros h; pose proof h as [wM wN _]%neh_whne.
    apply nered_inv in h as (?&[h _ _]).
    now eapply ty_of_ne.
  Qed.

  (** A conversion with a neutral type is a neutral comparison after reduction of the other
    side. *)
  Lemma ne_of_ty_l Γ M B : whne M -> [Γ |-[al] M ≅ B] ->
    ∑ B' T, [× [B ⤳* B'], whne B' & [Γ |-[al] M ~ B' ▹ T]].
  Proof.
    intros wM h.
    apply tyconv_inv in h as (M'&B'&[rM rB h]).
    apply red_whnf in rM as <-; [|now apply whnf_whne].
    inversion h; subst; try solve [inversion wM].
    do 2 eexists; split; eassumption.
  Qed.

  Lemma ne_of_ty_r Γ M B : whne M -> [Γ |-[al] B ≅ M] ->
    ∑ B' T, [× [B ⤳* B'], whne B' & [Γ |-[al] B' ~ M ▹ T]].
  Proof.
    intros wM h.
    apply tyconv_inv in h as (B'&M'&[rB rM h]).
    apply red_whnf in rM as <-; [|now apply whnf_whne].
    inversion h; subst; try solve [inversion wM].
    do 2 eexists; split; eassumption.
  Qed.

  (** A head type is never convertible to a neutral, nor to a head type with another head. *)
  Lemma tyconv_head_whne Γ A B : isHeadType A -> whne B -> [Γ |-[al] A ≅ B] -> False.
  Proof.
    intros hA wB h.
    apply tyconv_inv in h as (A'&B'&[rA rB h]).
    apply red_whnf in rA as <-; [|now apply head_whnf].
    apply red_whnf in rB as <-; [|now apply whnf_whne].
    inversion h; subst; try solve [inversion wB].
    eapply isHeadType_whne; eassumption.
  Qed.

  Lemma tyconv_head_neq Γ A B : isHeadType A -> isHeadType B -> head_eqb A B = false ->
    [Γ |-[al] A ≅ B] -> False.
  Proof.
    intros hA hB e h.
    apply tyconv_inv in h as (A'&B'&[rA rB h]).
    apply red_whnf in rA as <-; [|now apply head_whnf].
    apply red_whnf in rB as <-; [|now apply head_whnf].
    inversion h; subst; cbn in e; try discriminate.
    all: try (rewrite PeanoNat.Nat.eqb_refl in e; discriminate).
    eapply isHeadType_whne; eassumption.
  Qed.

  Lemma ctx_sym {Γ Δ} : [|-[de] Γ ≅ Δ] -> [|-[de] Δ ≅ Γ].
  Proof.
    intros; now symmetry.
  Qed.

  Lemma ctx_tr {Γ Δ1 Δ2} : [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] -> [|-[de] Δ1 ≅ Δ2].
  Proof.
    intros; etransitivity; [symmetry|]; eassumption.
  Qed.

  Lemma ctx_wf_l {Γ Δ} : [|-[de] Γ ≅ Δ] -> [|-[de] Γ].
  Proof.
    apply boundary_ctx_conv_l.
  Qed.

  Lemma ctx_wf_r {Γ Δ} : [|-[de] Γ ≅ Δ] -> [|-[de] Δ].
  Proof.
    intros; now eapply boundary_ctx_conv_l, ctx_sym.
  Qed.

  Lemma ccons_refl {Γ Δ A} : [|-[de] Γ ≅ Δ] -> [Γ |-[de] A] -> [|-[de] Γ,, A ≅ Δ,, A].
  Proof.
    intros; eapply conv_ccons; tea; now eapply TypeRefl.
  Qed.

  Lemma stab_ty {Γ Δ A} : [|-[de] Γ ≅ Δ] -> [Γ |-[de] A] -> [Δ |-[de] A].
  Proof.
    intros; eapply stability; tea; now symmetry.
  Qed.

  Lemma stab_tm {Γ Δ t A} : [|-[de] Γ ≅ Δ] -> [Γ |-[de] t : A] -> [Δ |-[de] t : A].
  Proof.
    intros; eapply stability; tea; now symmetry.
  Qed.

  Lemma stab_tyconv {Γ Δ A B} : [|-[de] Γ ≅ Δ] -> [Γ |-[de] A ≅ B] -> [Δ |-[de] A ≅ B].
  Proof.
    intros; eapply stability; tea; now symmetry.
  Qed.

  Lemma stab_tmconv {Γ Δ t u A} : [|-[de] Γ ≅ Δ] -> [Γ |-[de] t ≅ u : A] -> [Δ |-[de] t ≅ u : A].
  Proof.
    intros; eapply stability; tea; now symmetry.
  Qed.

  Lemma stab_wt {Γ Δ t} : [|-[de] Γ ≅ Δ] -> well_typed (ta := de) Γ t -> well_typed (ta := de) Δ t.
  Proof.
    intros ? [T hT]; exists T; now eapply stab_tm.
  Qed.

  Lemma sound_ty {Γ A B} : [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[al] A ≅ B] -> [Γ |-[de] A ≅ B].
  Proof.
    intros ?? h; eapply algo_conv_sound in h; [exact h|..]; tea.
  Qed.

  Lemma sound_tyh {Γ A B} : [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[al] A ≅h B] -> [Γ |-[de] A ≅ B].
  Proof.
    intros ?? h; eapply algo_conv_sound in h; [exact h|..]; tea.
  Qed.

  Lemma sound_tm {Γ A t u} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [Γ |-[al] t ≅ u : A] ->
    [Γ |-[de] t ≅ u : A].
  Proof.
    intros ?? h; eapply algo_conv_sound in h; [exact h|..]; tea.
  Qed.

  Lemma sound_tmh {Γ A t u} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [Γ |-[al] t ≅h u : A] ->
    [Γ |-[de] t ≅ u : A].
  Proof.
    intros ?? h; eapply algo_conv_sound in h; [exact h|..]; tea.
  Qed.

  Lemma sound_ne {Γ A m n} : well_typed (ta := de) Γ m -> well_typed (ta := de) Γ n ->
    [Γ |-[al] m ~ n ▹ A] -> [Γ |-[de] m ~ n : A].
  Proof.
    intros ?? h; eapply algo_conv_sound in h; [exact h|..]; tea.
  Qed.

  Lemma sound_neh {Γ A m n} : well_typed (ta := de) Γ m -> well_typed (ta := de) Γ n ->
    [Γ |-[al] m ~h n ▹ A] -> [Γ |-[de] m ~ n : A].
  Proof.
    intros ?? h; eapply algo_conv_sound in h; [exact h|..]; tea.
  Qed.

  (** Symmetry of type conversion, without the bundle. *)
  Lemma algo_ty_sym Γ A B : [Γ |-[de] A] -> [Γ |-[de] B] -> [Γ |-[al] A ≅ B] -> [Γ |-[al] B ≅ A].
  Proof.
    intros hA hB h.
    assert [Γ |-[bn] A ≅ B] as hb by (split; tea; boundary).
    eapply algo_conv_sym in hb; [exact hb|].
    eapply ctx_refl; boundary.
  Qed.

  (** The type of the left (right) side of a declarative neutral comparison is its type. *)
  Lemma ne_ty_l {Γ T m n T'} : [Γ |-[de] m ~ n : T] -> [Γ |-[de] m : T'] -> [Γ |-[de] T ≅ T'].
  Proof.
    intros [_ h _]%conv_neu_typing_unique; apply h.
  Qed.

  Lemma ne_ty_r {Γ T m n T'} : [Γ |-[de] m ~ n : T] -> [Γ |-[de] n : T'] -> [Γ |-[de] T ≅ T'].
  Proof.
    intros [_ _ h]%conv_neu_typing_unique; apply h.
  Qed.

  Lemma ne_tm_l {Γ T m n} : [Γ |-[de] m ~ n : T] -> [Γ |-[de] m : T].
  Proof.
    intros [h _ _]%conv_neu_typing_unique; boundary.
  Qed.

  Lemma ne_tm_r {Γ T m n} : [Γ |-[de] m ~ n : T] -> [Γ |-[de] n : T].
  Proof.
    intros [h _ _]%conv_neu_typing_unique; boundary.
  Qed.

  (** [X ~ m], [m ~ n] (the derivation we do induction on) and [n ~ Y] give [X ~ Y]. The outer
    derivations live in contexts convertible to that of the middle one. *)
  Definition ne_tr3 (Γ : context) (m n X Y : term) : Type := forall Δ1 Δ2 T1 T2,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    well_typed (ta := de) Δ1 X -> well_typed (ta := de) Δ2 Y ->
    [Δ1 |-[al] X ~ m ▹ T1] -> [Δ2 |-[al] n ~ Y ▹ T2] ->
    [Δ1 |-[al] X ~ Y ▹ T1].

  Lemma ne_tr3_red Γ m n : (forall X Y, ne_tr3 Γ m n X Y) ->
    forall Δ1 Δ2 T1 T2 X Y,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    well_typed (ta := de) Δ1 X -> well_typed (ta := de) Δ2 Y ->
    [Δ1 |-[al] X ~h m ▹ T1] -> [Δ2 |-[al] n ~h Y ▹ T2] ->
    [Δ1 |-[al] X ~h Y ▹ T1].
  Proof.
    intros H * HΓ1 HΓ2 wX wY l r.
    apply nered_inv in l as (T1'&[l rT1 wT1]).
    apply nered_inv in r as (T2'&[r _ _]).
    econstructor; [|exact rT1|exact wT1].
    eapply H; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l|exact r].
  Qed.

  (** Cast-Refl in the outer derivations, by well-founded induction on the outer terms. *)
  Lemma tr3_reflL Γ m n A0 B0 e0 t0 Y Δ1 Δ2 T0 T2 :
    (forall X', term_subterm X' (tCast A0 B0 e0 t0) -> forall Y', ne_tr3 Γ m n X' Y') ->
    [Δ1 |-[al] t0 ~ m ▹ T0] -> [Δ2 |-[al] n ~ Y ▹ T2] ->
    whne (tCast A0 B0 e0 t0) -> [Δ1 |-[al] A0 ≅ B0] ->
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    well_typed (ta := de) Δ1 (tCast A0 B0 e0 t0) -> well_typed (ta := de) Δ2 Y ->
    [Δ1 |-[al] tCast A0 B0 e0 t0 ~ Y ▹ B0].
  Proof.
    intros IHX l r w hAB HΓ1 HΓ2 wX wY.
    eapply neuCastReflLAlg; [exact w|exact hAB|].
    destruct (obs_cast_wt1 _ _ _ _ _ wX) as [_ _ _ ht].
    eapply (IHX t0); [eauto with subterm_relation|exact HΓ1|exact HΓ2| |exact wY|exact l|exact r].
    now eexists.
  Qed.

  Lemma tr3_reflR Γ m n X A0 B0 e0 t0 Δ1 Δ2 T1 T0 :
    (forall Y', term_subterm Y' (tCast A0 B0 e0 t0) -> ne_tr3 Γ m n X Y') ->
    [Δ1 |-[al] X ~ m ▹ T1] -> [Δ2 |-[al] n ~ t0 ▹ T0] ->
    whne (tCast A0 B0 e0 t0) -> [Δ2 |-[al] A0 ≅ B0] ->
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    well_typed (ta := de) Δ1 X -> well_typed (ta := de) Δ2 (tCast A0 B0 e0 t0) ->
    [Δ1 |-[al] X ~ tCast A0 B0 e0 t0 ▹ T1].
  Proof.
    intros IHY l r w hAB HΓ1 HΓ2 wX wY.
    destruct (obs_cast_wt1 _ _ _ _ _ wY) as [hA hB _ ht].
    eapply neuCastReflRAlg; [exact w| |].
    - eapply algo_conv_ty_ctx; [exact hAB| |exact hA|exact hB].
      exact (ctx_tr HΓ1 HΓ2).
    - eapply (IHY t0); [eauto with subterm_relation|exact HΓ1|exact HΓ2|exact wX| |exact l|exact r].
      now eexists.
  Qed.

  (** Reduction on either side of an algorithmic type conversion can be prepended. *)
  Lemma ty_expand_l Γ A A' B : [A ⤳* A'] -> [Γ |-[al] A' ≅ B] -> [Γ |-[al] A ≅ B].
  Proof.
    intros rA h; apply tyconv_inv in h as (A''&B'&[rA' rB h]).
    econstructor; [etransitivity; [exact rA|exact rA']|exact rB|exact h].
  Qed.

  Lemma ty_expand_r Γ A B B' : [B ⤳* B'] -> [Γ |-[al] A ≅ B'] -> [Γ |-[al] A ≅ B].
  Proof.
    intros rB h; apply tyconv_inv in h as (A'&B''&[rA rB' h]).
    econstructor; [exact rA|etransitivity; [exact rB|exact rB']|exact h].
  Qed.

  (** Chains through a stuck cast whose source type is neutral (rule [neuCastLAlg]), when one
    outer derivation is Cast-Refl.  [A ≅ B] on the left and [A' ~ A1] on the right give
    [A1 ≅ B]; [A0 ~ A] on the left and [A' ≅ B'] on the right give [B' ≅ A0]. *)
  Lemma castL_ty_l Γ A A' A1 B Δ1 Δ2 :
    (forall X Y, ne_tr3 Γ A A' X Y) ->
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] -> whne A ->
    [Δ1 |-[de] A] -> [Δ1 |-[de] B] -> [Δ2 |-[de] A1] ->
    [Δ1 |-[al] A ≅ B] -> [Δ2 |-[al] A' ~h A1 ▹ U] -> [Δ1 |-[al] A1 ≅ B].
  Proof.
    intros ih HΓ1 HΓ2 wA hA hB hA1 lAB rA.
    pose proof (algo_ty_sym _ _ _ hA hB lAB) as lBA.
    destruct (ne_of_ty_r _ _ _ wA lBA) as (Bn&T&[rBn wBn lBn]).
    pose proof (neh_whne _ _ _ _ rA) as [_ wA1 _].
    apply nered_inv in rA as (T'&[rA' _ _]).
    pose proof (subject_reduction_raw_ty _ _ _ rBn hB) as hBn.
    assert [Δ1 |-[al] Bn ~ A1 ▹ T] as h.
    { eapply ih; [exact HΓ1|exact HΓ2| | |exact lBn|exact rA'].
      all: eexists; eapply neutral_ty_inv; eassumption. }
    eapply algo_ty_sym; [exact hB|exact (stab_ty (ctx_tr HΓ2 HΓ1) hA1)|].
    exact (ty_expand_l _ _ _ _ rBn (ty_of_ne _ _ _ _ wBn wA1 h)).
  Qed.

  Lemma castL_ty_r Γ A A' A0 B' Δ1 Δ2 :
    (forall X Y, ne_tr3 Γ A A' X Y) ->
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] -> whne A' ->
    [Δ1 |-[de] A0] -> [Δ2 |-[de] B'] ->
    [Δ1 |-[al] A0 ~h A ▹ U] -> [Δ2 |-[al] A' ≅ B'] -> [Δ2 |-[al] B' ≅ A0].
  Proof.
    intros ih HΓ1 HΓ2 wA' hA0 hB' lA rAB.
    destruct (ne_of_ty_l _ _ _ wA' rAB) as (Bn&T&[rBn wBn rBn']).
    pose proof (neh_whne _ _ _ _ lA) as [wA0 _ _].
    apply nered_inv in lA as (T'&[lA' _ _]).
    pose proof (subject_reduction_raw_ty _ _ _ rBn hB') as hBn.
    assert [Δ1 |-[al] A0 ~ Bn ▹ T'] as h.
    { eapply ih; [exact HΓ1|exact HΓ2| | |exact lA'|exact rBn'].
      all: eexists; eapply neutral_ty_inv; eassumption. }
    pose proof (ty_expand_r _ _ _ _ rBn (ty_of_ne _ _ _ _ wA0 wBn h)) as e1.
    pose proof (stab_ty (ctx_tr HΓ2 HΓ1) hB') as hB'1.
    pose proof (algo_conv_ty_ctx _ _ _ _ e1 (ctx_tr HΓ2 HΓ1) hA0 hB'1) as e2.
    eapply algo_ty_sym; [exact (stab_ty (ctx_tr HΓ1 HΓ2) hA0)|exact hB'|exact e2].
  Qed.

  (** Transitivity through a type conversion, unfolded (as in the induction below). *)
  Definition ty_tr3 (Γ : context) (A B : term) : Type := forall Δ1 Δ2 X Y,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] -> [Δ1 |-[de] X] -> [Δ2 |-[de] Y] ->
    [Δ1 |-[al] X ≅ A] -> [Δ2 |-[al] B ≅ Y] -> [Δ1 |-[al] X ≅ Y].

  (** The same chains for casts compared through both types ([neuCastSigWAlg] and the like). *)
  Lemma cast_ty_l Γ A A' C C' A1 C1 Δ1 Δ2 :
    ty_tr3 Γ A A' -> ty_tr3 Γ C C' ->
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    [Δ1 |-[de] A] -> [Δ1 |-[de] C] -> [Δ2 |-[de] A1] -> [Δ2 |-[de] C1] ->
    [Δ1 |-[al] A ≅ C] -> [Δ2 |-[al] A' ≅ A1] -> [Δ2 |-[al] C' ≅ C1] -> [Δ1 |-[al] A1 ≅ C1].
  Proof.
    intros ihA ihC HΓ1 HΓ2 hA hC hA1 hC1 lAC rA rC.
    pose proof (algo_ty_sym _ _ _ hA hC lAC) as lCA.
    pose proof (ihA Δ1 Δ2 C A1 HΓ1 HΓ2 hC hA1 lCA rA) as e1.
    pose proof (stab_ty (ctx_tr HΓ2 HΓ1) hA1) as hA1'.
    exact (ihC Δ1 Δ2 A1 C1 HΓ1 HΓ2 hA1' hC1 (algo_ty_sym _ _ _ hC hA1' e1) rC).
  Qed.

  Lemma cast_ty_r Γ A A' C C' A0 C0 Δ1 Δ2 :
    ty_tr3 Γ A A' -> ty_tr3 Γ C C' ->
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    [Δ1 |-[de] A0] -> [Δ1 |-[de] C0] -> [Δ2 |-[de] A'] -> [Δ2 |-[de] C'] ->
    [Δ1 |-[al] A0 ≅ A] -> [Δ1 |-[al] C0 ≅ C] -> [Δ2 |-[al] A' ≅ C'] -> [Δ1 |-[al] A0 ≅ C0].
  Proof.
    intros ihA ihC HΓ1 HΓ2 hA0 hC0 hA' hC' lA lC rAC.
    pose proof (algo_ty_sym _ _ _ hA' hC' rAC) as rCA.
    pose proof (ihC Δ1 Δ2 C0 A' HΓ1 HΓ2 hC0 hA' lC rCA) as e1.
    pose proof (stab_ty (ctx_tr HΓ2 HΓ1) hA') as hA'1.
    pose proof (algo_conv_ty_ctx _ _ _ _ e1 (ctx_tr HΓ2 HΓ1) hC0 hA'1) as e2.
    pose proof (stab_ty (ctx_tr HΓ1 HΓ2) hC0) as hC02.
    exact (ihA Δ1 Δ2 A0 C0 HΓ1 HΓ2 hA0 hC02 lA (algo_ty_sym _ _ _ hC02 hA' e2)).
  Qed.

  Lemma red_tyconv {Γ A A' B B'} : [A ⤳* A'] -> [B ⤳* B'] -> [Γ |-[de] A ≅ B] ->
    [Γ |-[de] A' ≅ B'].
  Proof.
    intros rA rB h.
    etransitivity; [|etransitivity; [exact h|]].
    - symmetry; eapply RedConvTyC, subject_reduction_type; tea; boundary.
    - eapply RedConvTyC, subject_reduction_type; tea; boundary.
  Qed.

  (** Context conversion of an algorithmic neutral comparison (from [algo_conv_conv]). *)
  Lemma ne_ctx {Γ Γ' A t u} : [Γ |-[al] t ~ u ▹ A] -> [|-[de] Γ' ≅ Γ] ->
    well_typed (ta := de) Γ t -> well_typed (ta := de) Γ u -> ∑ A', [Γ' |-[al] t ~ u ▹ A'].
  Proof.
    intros h HΓ wt wu.
    pose proof algo_conv_conv as [_ [_ [Hne _]]].
    destruct (Hne _ _ _ _ h _ HΓ wt wu) as [A' [h' _]].
    now exists A'.
  Qed.

End TransitivityAux.

Section Transitivity.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := forall Δ1 Δ2 X Y,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    [Δ1 |-[de] X] -> [Δ2 |-[de] Y] ->
    [Δ1 |-[al] X ≅ A] -> [Δ2 |-[al] B ≅ Y] ->
    [Δ1 |-[al] X ≅ Y].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ1 Δ2 X Y,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    [Δ1 |-[de] X] -> [Δ2 |-[de] Y] ->
    [Δ1 |-[al] X ≅h A] -> [Δ2 |-[al] B ≅h Y] ->
    [Δ1 |-[al] X ≅h Y].
  (** Neutral comparisons at a reduced type are handled through the comparison they wrap, so
    that Cast-Refl (which compares neutrals at an unreduced type) composes with them. *)
  Let PNeEq (Γ : context) (A m n : term) := forall X Y, ne_tr3 Γ m n X Y.
  Let PNeRedEq (Γ : context) (A m n : term) := forall X Y, ne_tr3 Γ m n X Y.
  Let PTmEq (Γ : context) (A t u : term) := forall Δ1 Δ2 A1 A2 X Y,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    [Δ1 |-[de] A ≅ A1] -> [Δ2 |-[de] A ≅ A2] ->
    [Δ1 |-[de] X : A1] -> [Δ2 |-[de] Y : A2] ->
    [Δ1 |-[al] X ≅ t : A1] -> [Δ2 |-[al] u ≅ Y : A2] ->
    [Δ1 |-[al] X ≅ Y : A1].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ1 Δ2 A1 A2 X Y,
    [|-[de] Γ ≅ Δ1] -> [|-[de] Γ ≅ Δ2] ->
    [Δ1 |-[de] A ≅ A1] -> [Δ2 |-[de] A ≅ A2] ->
    [Δ1 |-[de] X : A1] -> [Δ2 |-[de] Y : A2] ->
    [Δ1 |-[al] X ≅h t : A1] -> [Δ2 |-[al] u ≅h Y : A2] ->
    [Δ1 |-[al] X ≅h Y : A1].

  #[local] Ltac tr_refl IHX IHY :=
    first [ solve [eapply tr3_reflL; [exact IHX|..]; eassumption]
          | solve [eapply tr3_reflR; [exact IHY|..]; eassumption] ].

  #[local] Ltac tr_contra :=
    solve [ exfalso; match goal with
    | H : whne _ |- _ => solve [inversion H]
    | H : isHeadType ?A, H' : whne ?A |- _ => exact (isHeadType_whne H H')
    | H : [_ |-[al] _ ~ _ ▹ _] |- _ =>
        let e := fresh "e" in let e' := fresh "e" in
        destruct (ne_whne _ _ _ _ H) as [e e']; solve [inversion e | inversion e']
    | H : [_ |-[al] _ ~h _ ▹ _] |- _ =>
        let e := fresh "e" in let e' := fresh "e" in
        destruct (neh_whne _ _ _ _ H) as [e e' _]; solve [inversion e | inversion e']
    | H : head_eqb _ _ = false |- _ =>
        cbn in H; first [discriminate | rewrite PeanoNat.Nat.eqb_refl in H; discriminate]
    | H : [_ |-[al] ?A ≅ ?B], hA : isHeadType ?A, wB : whne ?B |- _ =>
        exact (tyconv_head_whne _ _ _ hA wB H)
    | H : [_ |-[al] ?A ≅ ?B], hA : isHeadType ?A, hB : isHeadType ?B,
        e : head_eqb ?A ?B = false |- _ =>
        exact (tyconv_head_neq _ _ _ hA hB e H)
    | H : isPosType _ |- _ =>
        solve [inversion H; subst; match goal with w : whne _ |- _ => solve [inversion w] end]
    | H : isPosType ?P, e : [_ |-[de] ?P ≅ ?B] |- _ =>
        let e' := fresh "e" in pose proof e as e';
        destruct H; unshelve eapply ty_conv_inj in e'; try solve [constructor; assumption];
        cbn in e'; exact e'
    end ].

  #[local] Ltac tr_inv0 l :=
    inversion l; subst; clear l; refold; try tr_contra.

  #[local] Ltac tr_inv l IHX IHY :=
    inversion l; subst; refold; try tr_refl IHX IHY; try tr_contra.

  #[local] Ltac premof L h H := pose proof h as H; eapply L in H; tea.

  #[local] Ltac tr_prop_refl :=
    eapply TypeRefl; eapply wfTypeProp; eapply boundary_ctx_conv_l, ctx_sym; eassumption.

  Theorem algo_conv_tr3 :
    BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction.
    (* typeConvRed *)
    - intros * rA rB q' [ih _] [hA hB] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      apply tyconv_inv in l as (X'&A''&[rX rA' l']).
      apply tyconv_inv in r as (B''&Y'&[rB' rY r']).
      pose proof (tyred_whnf _ _ _ q') as [wA' wB'].
      assert (A'' = A') as ->.
      { eapply whred_det; tea. now apply tyred_whnf in l' as []. }
      assert (B'' = B') as ->.
      { eapply whred_det; tea. now apply tyred_whnf in r' as []. }
      econstructor; [exact rX|exact rY|].
      eapply (ih Δ1 Δ2); tea.
      all: now eapply subject_reduction_raw_ty.
    (* typePiCongAlg *)
    - intros * qA [ihA hAA'] qB [ihB _] [hP hP'] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      destruct (prod_ty_inv _ _ _ hX) as [hXA hXB], (prod_ty_inv _ _ _ hY) as [hYA hYB],
        (prod_ty_inv _ _ _ hP) as [hA hB], (prod_ty_inv _ _ _ hP') as [hA' hB'].
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      pose proof (sound_ty hXA (stab_ty HΓ1 hA) lA) as eXA.
      pose proof (sound_ty (stab_ty HΓ2 hA') hYA rA) as eYA.
      eapply typePiCongAlg.
      + eapply (ihA Δ1 Δ2); tea.
      + eapply ihB; [| |exact hXB| |eassumption|eassumption].
        * eapply conv_ccons; [exact HΓ1|].
          eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), eXA.
        * eapply conv_ccons; [exact HΓ2|exact hAA'].
        * eapply stability; [exact hYB|].
          eapply conv_ccons; [eapply ctx_refl; boundary|exact eYA].
    (* typeUnivConvAlg *)
    - intros * _ Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typeUnivConvAlg.
    (* typeNatConvAlg *)
    - intros * _ Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typeNatConvAlg.
    (* typeEmptyConvAlg *)
    - intros * _ Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typeEmptyConvAlg.
    (* typeSigCongAlg *)
    - intros * qA [ihA hAA'] qB [ihB _] [hP hP'] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      destruct (sig_ty_inv _ _ _ hX) as [hXA hXB], (sig_ty_inv _ _ _ hY) as [hYA hYB],
        (sig_ty_inv _ _ _ hP) as [hA hB], (sig_ty_inv _ _ _ hP') as [hA' hB'].
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      pose proof (sound_ty hXA (stab_ty HΓ1 hA) lA) as eXA.
      pose proof (sound_ty (stab_ty HΓ2 hA') hYA rA) as eYA.
      eapply typeSigCongAlg.
      + eapply (ihA Δ1 Δ2); tea.
      + eapply ihB; [| |exact hXB| |eassumption|eassumption].
        * eapply conv_ccons; [exact HΓ1|].
          eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), eXA.
        * eapply conv_ccons; [exact HΓ2|exact hAA'].
        * eapply stability; [exact hYB|].
          eapply conv_ccons; [eapply ctx_refl; boundary|exact eYA].
    (* typeIdCongAlg *)
    - intros * qA [ihA hAA'] qx [ihx hxx'] qy [ihy hyy'] [hI hI'] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      destruct (id_ty_inv _ _ _ _ hX) as [hXA hxx hxy], (id_ty_inv _ _ _ _ hY) as [hYA hyx hyy],
        (id_ty_inv _ _ _ _ hI) as [hA hx hy], (id_ty_inv _ _ _ _ hI') as [hA' hx' hy'].
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      pose proof (sound_ty hXA (stab_ty HΓ1 hA) lA) as eXA.
      pose proof (sound_ty (stab_ty HΓ2 hA') hYA rA) as eYA.
      eapply typeIdCongAlg.
      + eapply (ihA Δ1 Δ2); tea.
      + eapply (ihx Δ1 Δ2); [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
        * now eapply TypeSym.
        * now eapply (stab_tyconv HΓ2).
        * exact hxx.
        * eapply wfTermConv; [exact hyx|now eapply TypeSym].
      + eapply (ihy Δ1 Δ2); [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
        * now eapply TypeSym.
        * now eapply (stab_tyconv HΓ2).
        * exact hxy.
        * eapply wfTermConv; [exact hyy|now eapply TypeSym].
    (* typeSigWCongAlg *)
    - intros * qA [ihA hAA'] qB [ihB _] [hP hP'] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      destruct (sigW_ty_inv _ _ _ hX) as [hXA hXB], (sigW_ty_inv _ _ _ hY) as [hYA hYB],
        (sigW_ty_inv _ _ _ hP) as [hA hB], (sigW_ty_inv _ _ _ hP') as [hA' hB'].
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      pose proof (sound_ty hXA (stab_ty HΓ1 hA) lA) as eXA.
      pose proof (sound_ty (stab_ty HΓ2 hA') hYA rA) as eYA.
      eapply typeSigWCongAlg.
      + eapply (ihA Δ1 Δ2); tea.
      + eapply ihB; [| |exact hXB| |eassumption|eassumption].
        * eapply conv_ccons; [exact HΓ1|].
          eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), eXA.
        * eapply conv_ccons; [exact HΓ2|exact hAA'].
        * eapply stability; [exact hYB|].
          eapply conv_ccons; [eapply ctx_refl; boundary|exact eYA].
    (* typeListCongAlg *)
    - intros * qA [ihA hAA'] [hL hL'] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typeListCongAlg.
      eapply (ihA Δ1 Δ2); tea.
      all: now eapply list_ty_inv.
    (* typeNeuConvAlg *)
    - intros * wM wN qMN [ihMN hMN] [hM hN] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typeNeuConvAlg; tea.
      eapply ihMN; [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
      all: eexists; now eapply neutral_ty_inv.
    (* typePropConvAlg *)
    - intros * _ Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typePropConvAlg.
    (* typePrfCongAlg *)
    - intros * qP [ihP _] [hP hP'] Δ1 Δ2 X Y HΓ1 HΓ2 hX hY l r.
      tr_inv0 l.
      tr_inv0 r.
      eapply typePrfCongAlg.
      eapply (ihP Δ1 Δ2); [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
      1,2: tr_prop_refl.
      all: now eapply obs_prf_ty_inv.
    (* neuVarConvAlg *)
    - intros * Hin [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      eapply neuVarConvAlg; eassumption.
    (* neuAppCongAlg *)
    - intros * qm [ihm hm] qt [iht ht] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h m ▹ _] |- _ => rename h into l0 end.
      match goal with h : [Δ2 |-[al] n ~h _ ▹ _] |- _ => rename h into r0 end.
      pose proof (neuAppCongAlg_prem0 _ _ _ _ _ (wX, stab_wt HΓ1 wm)) as [wX0 wm1].
      pose proof (neuAppCongAlg_prem0 _ _ _ _ _ (stab_wt HΓ2 wn, wY)) as [wn2 wY0].
      pose proof (sound_neh wX0 wm1 l0) as sl0.
      pose proof (sound_neh wn2 wY0 r0) as sr0.
      eapply neuAppCongAlg.
      1: eapply ne_tr3_red; [exact ihm|exact HΓ1|exact HΓ2|exact wX0|exact wY0|exact l0|exact r0].
      eapply (iht Δ1 Δ2); [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
      + exact (fst (prod_ty_inj _ _ _ _ _ (ne_ty_r sl0 (stab_tm HΓ1 (ne_tm_l hm))))).
      + exact (fst (prod_ty_inj _ _ _ _ _ (ne_ty_l sr0 (stab_tm HΓ2 (ne_tm_r hm))))).
      + exact (fst (neuAppCongAlg_prem1 _ _ _ _ _ _ _ sl0 (wX, stab_wt HΓ1 wm))).
      + exact (snd (neuAppCongAlg_prem1 _ _ _ _ _ _ _ sr0 (stab_wt HΓ2 wn, wY))).
    (* neuNatElimCong *)
    - intros * qn [ihn dn] qP [ihP dP] qz [ihz dz] qs [ihs ds] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h n ▹ tNat] |- _ => rename h into ln end.
      match goal with h : [Δ2 |-[al] n' ~h _ ▹ tNat] |- _ => rename h into rn end.
      match goal with h : [Δ1,, tNat |-[al] _ ≅ P] |- _ => rename h into lP end.
      match goal with h : [Δ2,, tNat |-[al] P' ≅ _] |- _ => rename h into rP end.
      match goal with h : [Δ1 |-[al] _ ≅ hz : _] |- _ => rename h into lz end.
      match goal with h : [Δ2 |-[al] hz' ≅ _ : _] |- _ => rename h into rz end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2;
        pose proof (ctx_wf_l HΓ1) as wΓ.
      premof @neuNatElimCong_prem0 pl pl0; premof @neuNatElimCong_prem0 pr pr0.
      pose proof (sound_neh (fst pl0) (snd pl0) ln) as sln.
      pose proof (sound_neh (fst pr0) (snd pr0) rn) as srn.
      premof @neuNatElimCong_prem1 pl pl1; premof @neuNatElimCong_prem1 pr pr1.
      pose proof (sound_ty (fst pl1) (snd pl1) lP) as slP.
      pose proof (sound_ty (fst pr1) (snd pr1) rP) as srP.
      premof @neuNatElimCong_prem2 pl pl2; premof @neuNatElimCong_prem2 pr pr2.
      pose proof (sound_tm (fst pl2) (snd pl2) lz) as slz.
      pose proof (sound_tm (fst pr2) (snd pr2) rz) as srz.
      premof @neuNatElimCong_prem3 pl pl3; premof @neuNatElimCong_prem3 pr pr3.
      assert [|-[de] Γ,, tNat ≅ Δ2,, tNat] as HΓ2N by (eapply ccons_refl; [exact HΓ2|now econstructor]).
      pose proof (stab_tyconv HΓ2N dP) as dP2.
      eapply neuNatElimCong.
      + eapply ne_tr3_red; [exact ihn|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact ln|exact rn].
      + eapply ihP; [| |exact (fst pl1)|exact (snd pr1)|exact lP|exact rP].
        * eapply ccons_refl; [exact HΓ1|now econstructor].
        * exact HΓ2N.
      + eapply (ihz Δ1 Δ2); [exact HΓ1|exact HΓ2|..|exact lz|exact rz].
        * eapply TypeSym, typing_subst1; [|exact slP]. eapply TermRefl; now econstructor.
        * eapply typing_subst1; [|exact dP2]. eapply TermRefl; now econstructor.
        * exact (fst pl2).
        * exact (snd pr2).
      + eapply (ihs Δ1 Δ2); [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
        * eapply TypeSym, elimSuccHypTy_conv; [exact wΔ1|exact (fst pl1)|exact slP].
        * eapply elimSuccHypTy_conv; [exact wΔ2|boundary|exact dP2].
        * exact (fst pl3).
        * exact (snd pr3).
    (* neuEmptyElimCong *)
    - intros * qe [ihe dqe] qP [ihP dP] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h e ▹ tEmpty] |- _ => rename h into le end.
      match goal with h : [Δ2 |-[al] e' ~h _ ▹ tEmpty] |- _ => rename h into re end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      premof @neuEmptyElimCong_prem0 pl pl0; premof @neuEmptyElimCong_prem0 pr pr0.
      pose proof (sound_neh (fst pl0) (snd pl0) le) as sle.
      pose proof (sound_neh (fst pr0) (snd pr0) re) as sre.
      premof @neuEmptyElimCong_prem1 pl pl1; premof @neuEmptyElimCong_prem1 pr pr1.
      eapply neuEmptyElimCong.
      + eapply ne_tr3_red; [exact ihe|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact le|exact re].
      + eapply ihP; [| |exact (fst pl1)|exact (snd pr1)|eassumption|eassumption].
        * eapply ccons_refl; [exact HΓ1|econstructor; now eapply ctx_wf_l].
        * eapply ccons_refl; [exact HΓ2|econstructor; now eapply ctx_wf_l].
    (* neuFstCongAlg *)
    - intros * qm [ihm dm] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      premof @neuFstCongAlg_prem0 pl pl0; premof @neuFstCongAlg_prem0 pr pr0.
      eapply neuFstCongAlg.
      eapply ne_tr3_red; [exact ihm|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|eassumption|eassumption].
    (* neuSndCongAlg *)
    - intros * qm [ihm dm] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      premof @neuSndCongAlg_prem0 pl pl0; premof @neuSndCongAlg_prem0 pr pr0.
      eapply neuSndCongAlg.
      eapply ne_tr3_red; [exact ihm|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|eassumption|eassumption].
    (* neuIdElimCong *)
    - intros * qe [ihe dqe] qP [ihP dP] qhr [ihhr dhr] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h e ▹ _] |- _ => rename h into le end.
      match goal with h : [Δ2 |-[al] e' ~h _ ▹ _] |- _ => rename h into re end.
      match goal with h : [_ |-[al] _ ≅ P] |- _ => rename h into lP end.
      match goal with h : [_ |-[al] P' ≅ _] |- _ => rename h into rP end.
      match goal with h : [Δ1 |-[al] _ ≅ hr : _] |- _ => rename h into lhr end.
      match goal with h : [Δ2 |-[al] hr' ≅ _ : _] |- _ => rename h into rhr end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2;
        pose proof (ctx_wf_l HΓ1) as wΓ.
      premof @neuIdElimCong_prem0 pl pl0; premof @neuIdElimCong_prem0 pr pr0.
      pose proof (sound_neh (fst pl0) (snd pl0) le) as sle.
      pose proof (sound_neh (fst pr0) (snd pr0) re) as sre.
      premof @neuIdElimCong_prem1 pl pl1; premof @neuIdElimCong_prem1 pr pr1.
      pose proof (sound_ty (fst pl1) (snd pl1) lP) as slP.
      pose proof (sound_ty (fst pr1) (snd pr1) rP) as srP.
      premof @neuIdElimCong_prem2 pl pl2; premof @neuIdElimCong_prem2 pr pr2.
      (* the annotations, from the types of the scrutinees *)
      pose proof sle as [_ ul1 ul2]%conv_neu_typing_unique.
      pose proof sre as [_ ur1 ur2]%conv_neu_typing_unique.
      pose proof dqe as [_ uq1 uq2]%conv_neu_typing_unique.
      epose proof (idElimConv (fst pl) (snd pl) ul1 ul2) as (?&?&?&[_ eA1 _ _ ex1 _ _ _ _ _]).
      1: eapply TypeRefl; refold; boundary.
      1: now constructor.
      epose proof (idElimConv (fst pr) (snd pr) ur1 ur2) as (?&?&?&[_ eA2 _ _ ex2 _ _ _ _ _]).
      1: eapply TypeRefl; refold; boundary.
      1: now constructor.
      epose proof (idElimConv wm wn uq1 uq2) as (?&?&?&[_ eAq _ _ exq _ _ _ _ _]).
      1: eapply TypeRefl; refold; boundary.
      1: now constructor.
      pose proof (stab_tyconv HΓ2 eAq) as eAq2.
      pose proof (stab_tmconv HΓ2 exq) as exq2.
      assert [|-[de] (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)
        ≅ (Δ2,, A),, tId A⟨@wk1 Δ2 A⟩ x⟨@wk1 Δ2 A⟩ (tRel 0)] as HΓ2P.
      { eapply idElimMotiveCtxConv; [exact (ctx_sym HΓ2)|..].
        - eapply TypeRefl, boundary_ty_conv_l; exact eAq2.
        - eapply TermRefl, boundary_tm_conv_l; exact exq2. }
      pose proof (stab_tyconv HΓ2P dP) as dP2.
      eapply neuIdElimCong.
      + eapply ne_tr3_red; [exact ihe|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact le|exact re].
      + eapply ihP; [| |exact (fst pl1)|exact (snd pr1)|exact lP|exact rP].
        * eapply idElimMotiveCtxConv; [exact (ctx_sym HΓ1)|exact eA1|exact ex1].
        * eapply idElimMotiveCtxConv; [exact (ctx_sym HΓ2)|now eapply TypeSym|].
          eapply TermConv; [now eapply TermSym|exact eAq2].
      + eapply (ihhr Δ1 Δ2); [exact HΓ1|exact HΓ2|..|exact lhr|exact rhr].
        * eapply TypeSym, typing_subst2; [exact wΔ1|exact ex1| |exact slP].
          cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
          eapply obs_reflAt_conv; [eapply boundary_ty_conv_l, eA1|eapply boundary_ty_conv_r, eA1
            |eapply boundary_tm_conv_l, ex1|eapply wfTermConv; [eapply boundary_tm_conv_r, ex1|exact eA1]
            |exact eA1|exact ex1].
        * eapply typing_subst2; [exact wΔ2|exact exq2| |exact dP2].
          cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
          eapply obs_reflAt_conv; [eapply boundary_ty_conv_l, eAq2|eapply boundary_ty_conv_r, eAq2
            |eapply boundary_tm_conv_l, exq2|eapply wfTermConv; [eapply boundary_tm_conv_r, exq2|exact eAq2]
            |exact eAq2|exact exq2].
        * exact (fst pl2).
        * exact (snd pr2).
    (* neuProdRecCong *)
    - intros * qn [ihn dqn] qC [ihC dC] qu [ihu du] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l rd.
      tr_inv l IHX IHY.
      tr_inv rd IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h n ▹ _] |- _ => rename h into ln end.
      match goal with h : [Δ2 |-[al] n' ~h _ ▹ _] |- _ => rename h into rn end.
      match goal with h : [_ |-[al] _ ≅ C] |- _ => rename h into lC end.
      match goal with h : [_ |-[al] C' ≅ _] |- _ => rename h into rC end.
      match goal with h : [_ |-[al] _ ≅ u : _] |- _ => rename h into lu end.
      match goal with h : [_ |-[al] u' ≅ _ : _] |- _ => rename h into ru end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2;
        pose proof (ctx_wf_l HΓ1) as wΓ.
      premof @neuProdRecCong_prem0 pl pl0; premof @neuProdRecCong_prem0 pr pr0.
      pose proof (sound_neh (fst pl0) (snd pl0) ln) as sln.
      pose proof (sound_neh (fst pr0) (snd pr0) rn) as srn.
      premof @neuProdRecCong_prem1 pl pl1; premof @neuProdRecCong_prem1 pr pr1.
      pose proof (sound_ty (fst pl1) (snd pl1) lC) as slC.
      pose proof (sound_ty (fst pr1) (snd pr1) rC) as srC.
      premof @neuProdRecCong_prem2 pl pl2; premof @neuProdRecCong_prem2 pr pr2.
      (* the types of the scrutinees *)
      pose proof (ne_ty_r sln (stab_tm HΓ1 (ne_tm_l dqn))) as eS1.
      pose proof (ne_ty_l srn (stab_tm HΓ2 (ne_tm_r dqn))) as eS2.
      pose proof (TypeSym (stab_tyconv (ctx_sym HΓ1) eS1)) as eS1Γ.
      pose proof (TypeSym (stab_tyconv (ctx_sym HΓ2) eS2)) as eS2Γ.
      pose proof (sigW_ty_inj _ _ _ _ _ eS1Γ) as [eA1 eB1].
      pose proof (sigW_ty_inj _ _ _ _ _ eS2Γ) as [eA2 eB2].
      assert [|-[de] Γ,, tSigW gr A B ≅ Δ1,, tSigW gr A0 B0] as HC1 by now eapply conv_ccons.
      assert [|-[de] Γ,, tSigW gr A B ≅ Δ2,, tSigW gr A1 B1] as HC2 by now eapply conv_ccons.
      pose proof (stab_tyconv HC2 dC) as dC2.
      assert [Γ |-[de] tSigW gr A B] as [hA hB]%sigW_ty_inv by boundary.
      eapply neuProdRecCong.
      + eapply ne_tr3_red; [exact ihn|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact ln|exact rn].
      + eapply ihC; [exact HC1|exact HC2|exact (fst pl1)|exact (snd pr1)|exact lC|exact rC].
      + eapply (ihu (Δ1,, _,, _) (Δ2,, _,, _)); [| |..|exact lu|exact ru].
        * eapply conv_ccons; [now eapply conv_ccons|exact eB1].
        * eapply conv_ccons; [now eapply conv_ccons|exact eB2].
        * assert [Δ1 |-[de] tSigW gr A0 B0] as [hA0 hB0]%sigW_ty_inv by boundary.
          eapply TypeSym, prodRecMotive_conv_annot; [exact hA0|exact hB0| | |exact eS1|exact slC].
          1: exact (stab_ty HΓ1 hA).
          eapply stability; [exact hB|].
          eapply ccons_refl; [exact (ctx_sym HΓ1)|exact (stab_ty HΓ1 hA)].
        * assert [Δ2 |-[de] tSigW gr A1 B1] as [hA1 hB1]%sigW_ty_inv by boundary.
          eapply TypeSym, prodRecMotive_conv_annot; [exact hA1|exact hB1| | |exact eS2|now eapply TypeSym].
          1: exact (stab_ty HΓ2 hA).
          eapply stability; [exact hB|].
          eapply ccons_refl; [exact (ctx_sym HΓ2)|exact (stab_ty HΓ2 hA)].
        * exact (fst pl2).
        * exact (snd pr2).
    (* neuListElimCong *)
    - intros * qn [ihn dqn] qP [ihP dP] qhn [ihhn dhn] qhc [ihhc dhc] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h n ▹ _] |- _ => rename h into ln end.
      match goal with h : [Δ2 |-[al] n' ~h _ ▹ _] |- _ => rename h into rn end.
      match goal with h : [_ |-[al] _ ≅ P] |- _ => rename h into lP end.
      match goal with h : [_ |-[al] P' ≅ _] |- _ => rename h into rP end.
      match goal with h : [_ |-[al] _ ≅ hn : _] |- _ => rename h into lhn end.
      match goal with h : [_ |-[al] hn' ≅ _ : _] |- _ => rename h into rhn end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2;
        pose proof (ctx_wf_l HΓ1) as wΓ.
      premof @neuListElimCong_prem0 pl pl0; premof @neuListElimCong_prem0 pr pr0.
      pose proof (sound_neh (fst pl0) (snd pl0) ln) as sln.
      pose proof (sound_neh (fst pr0) (snd pr0) rn) as srn.
      premof @neuListElimCong_prem1 pl pl1; premof @neuListElimCong_prem1 pr pr1.
      pose proof (sound_ty (fst pl1) (snd pl1) lP) as slP.
      pose proof (sound_ty (fst pr1) (snd pr1) rP) as srP.
      premof @neuListElimCong_prem2 pl pl2; premof @neuListElimCong_prem2 pr pr2.
      pose proof (sound_tm (fst pl2) (snd pl2) lhn) as slhn.
      pose proof (sound_tm (fst pr2) (snd pr2) rhn) as srhn.
      premof @neuListElimCong_prem3 pl pl3; premof @neuListElimCong_prem3 pr pr3.
      premof @listElim_neu_annot pl anl; premof @listElim_neu_annot (wm, wn) aq.
      destruct anl as [_ eAl hXA _ _ _ _ _ _], aq as [_ eAq hA _ _ _ _ _ _].
      pose proof (stab_tyconv HΓ2 eAq) as eAq2.
      assert [|-[de] Γ,, tList A ≅ Δ1,, tList A0] as HP1.
      { eapply conv_ccons; [exact HΓ1|]. eapply TypeListCong, TypeSym.
        exact (stab_tyconv (ctx_sym HΓ1) eAl). }
      assert [|-[de] Γ,, tList A ≅ Δ2,, tList A'] as HP2.
      { eapply conv_ccons; [exact HΓ2|]. now eapply TypeListCong. }
      assert [|-[de] Γ,, tList A ≅ Δ2,, tList A] as HP2'.
      { eapply ccons_refl; [exact HΓ2|]. now econstructor. }
      pose proof (stab_tyconv HP2' dP) as dP2.
      pose proof (stab_ty HΓ2 hA) as hA2.
      eapply neuListElimCong.
      + eapply ne_tr3_red; [exact ihn|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact ln|exact rn].
      + eapply ihP; [exact HP1|exact HP2|exact (fst pl1)|exact (snd pr1)|exact lP|exact rP].
      + eapply (ihhn Δ1 Δ2); [exact HΓ1|exact HΓ2|..|exact lhn|exact rhn].
        * eapply TypeSym, typing_subst1; [|exact slP].
          eapply TermNilCong; [exact hXA|now eapply TypeRefl|exact eAl].
        * eapply typing_subst1; [|exact dP2].
          eapply TermNilCong; [exact hA2|now eapply TypeRefl|exact eAq2].
        * exact (fst pl2).
        * exact (snd pr2).
      + eapply (ihhc Δ1 Δ2); [exact HΓ1|exact HΓ2|..|eassumption|eassumption].
        * eapply TypeSym, elimConsHypTy_conv; [exact hXA|exact eAl|exact (fst pl1)|exact slP].
        * eapply elimConsHypTy_conv; [exact hA2|exact eAq2|boundary|exact dP2].
        * exact (fst pl3).
        * exact (snd pr3).
    (* neuPAbsurdCongAlg *)
    - intros * qA [ihA dA] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      premof @neuPAbsurdCongAlg_prem0 pl pl0; premof @neuPAbsurdCongAlg_prem0 pr pr0.
      eapply neuPAbsurdCongAlg.
      eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|eassumption|eassumption].
    (* neuEqCongAlg *)
    - intros * wA wA' qA [ihA dA] qa [iha da] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h A ▹ U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ~h _ ▹ U] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ≅ a : _] |- _ => rename h into la end.
      match goal with h : [Δ2 |-[al] a' ≅ _ : _] |- _ => rename h into ra end.
      match goal with h : [Δ1 |-[al] _ ≅ b : _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ≅ _ : _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      premof @neuEqCongAlg_prem2 pl pl2; premof @neuEqCongAlg_prem2 pr pr2.
      pose proof (sound_neh (fst pl2) (snd pl2) lA) as slA.
      pose proof (sound_neh (fst pr2) (snd pr2) rA) as srA.
      premof @neuEqCongAlg_prem3 pl pl3; premof @neuEqCongAlg_prem3 pr pr3.
      pose proof (sound_tm (fst pl3) (snd pl3) la) as sla.
      pose proof (sound_tm (fst pr3) (snd pr3) ra) as sra.
      premof @neuEqCongAlg_prem4 pl pl4; premof @neuEqCongAlg_prem4 pr pr4.
      pose proof (stab_tyconv HΓ2 (obs_neu_ty_conv _ _ _ dA)) as eA2.
      pose proof (TypeSym (obs_neu_ty_conv _ _ _ slA)) as eA1.
      eapply neuEqCongAlg; [eassumption|eassumption| | |].
      + eapply ne_tr3_red; [exact ihA|exact HΓ1|exact HΓ2|exact (fst pl2)|exact (snd pr2)|exact lA|exact rA].
      + eapply (iha Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1|exact eA2|exact (fst pl3)|exact (snd pr3)|exact la|exact ra].
      + eapply (ihb Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1|exact eA2|exact (fst pl4)|exact (snd pr4)|exact lb|exact rb].
    (* neuEqNatLAlg *)
    - intros * qa [iha da] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h a ▹ _] |- _ => rename h into la end.
      match goal with h : [Δ2 |-[al] a' ~h _ ▹ _] |- _ => rename h into ra end.
      match goal with h : [Δ1 |-[al] _ ≅ b : _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ≅ _ : _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      pose proof (obs_eq_wt_left _ _ _ _ _ _ _ pl) as pl0.
      pose proof (obs_eq_wt_left _ _ _ _ _ _ _ pr) as pr0.
      pose proof (sound_neh (fst pl0) (snd pl0) la) as sla.
      pose proof (sound_neh (fst pr0) (snd pr0) ra) as sra.
      premof @neuEqNatLAlg_prem1 pl pl1; premof @neuEqNatLAlg_prem1 pr pr1.
      eapply neuEqNatLAlg.
      + eapply ne_tr3_red; [exact iha|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact la|exact ra].
      + eapply (ihb Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl1)|exact (snd pr1)|exact lb|exact rb].
        all: eapply TypeRefl; now econstructor.
    (* neuEqNatZeroRAlg *)
    - intros * qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h b ▹ _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ~h _ ▹ _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_eq_wt_right (X := unit) _ _ _ _ _ _ _ pl tt) as pl0.
      pose proof (obs_eq_wt_right (X := unit) _ _ _ _ _ _ _ pr tt) as pr0.
      eapply neuEqNatZeroRAlg.
      eapply ne_tr3_red; [exact ihb|exact HΓ1|exact HΓ2|exact (fst pl0)|exact (snd pr0)|exact lb|exact rb].
    (* neuEqNatSuccRAlg *)
    - intros * qm [ihm dm] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ m : _] |- _ => rename h into lm end.
      match goal with h : [Δ2 |-[al] m' ≅ _ : _] |- _ => rename h into rm end.
      match goal with h : [Δ1 |-[al] _ ~h b ▹ _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ~h _ ▹ _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      pose proof (neuEqNatSuccRAlg_prem0 _ _ _ _ _ pl) as pl0.
      pose proof (neuEqNatSuccRAlg_prem0 _ _ _ _ _ pr) as pr0.
      pose proof (obs_eq_wt_right (X := unit) _ _ _ _ _ _ _ pl tt) as pl1.
      pose proof (obs_eq_wt_right (X := unit) _ _ _ _ _ _ _ pr tt) as pr1.
      eapply neuEqNatSuccRAlg.
      + eapply (ihm Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl0)|exact (snd pr0)|exact lm|exact rm].
        all: eapply TypeRefl; now econstructor.
      + eapply ne_tr3_red; [exact ihb|exact HΓ1|exact HΓ2|exact (fst pl1)|exact (snd pr1)|exact lb|exact rb].
    (* neuEqListLAlg *)
    - intros * qA [ihA dA] qa [iha da] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ~h a ▹ _] |- _ => rename h into la end.
      match goal with h : [Δ2 |-[al] a' ~h _ ▹ _] |- _ => rename h into ra end.
      match goal with h : [Δ1 |-[al] _ ≅ b : _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ≅ _ : _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_eqList_wt_ty _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_eqList_wt_ty _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      premof @neuEqListLAlg_prem1 pl pl1; premof @neuEqListLAlg_prem1 pr pr1.
      pose proof (sound_neh (fst pl1) (snd pl1) la) as sla.
      pose proof (sound_neh (fst pr1) (snd pr1) ra) as sra.
      premof @neuEqListLAlg_prem2 pl pl2; premof @neuEqListLAlg_prem2 pr pr2.
      eapply neuEqListLAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply ne_tr3_red; [exact iha|exact HΓ1|exact HΓ2|exact (fst pl1)|exact (snd pr1)|exact la|exact ra].
      + eapply (ihb Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl2)|exact (snd pr2)|exact lb|exact rb].
        * eapply TypeListCong, TypeSym, slA.
        * eapply TypeListCong, (stab_tyconv HΓ2), dA.
    (* neuEqListNilRAlg *)
    - intros * qA [ihA dA] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ~h b ▹ _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ~h _ ▹ _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_eqList_wt_ty _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_eqList_wt_ty _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      premof @neuEqListNilRAlg_prem1 pl pl1; premof @neuEqListNilRAlg_prem1 pr pr1.
      eapply neuEqListNilRAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply ne_tr3_red; [exact ihb|exact HΓ1|exact HΓ2|exact (fst pl1)|exact (snd pr1)|exact lb|exact rb].
    (* neuEqListConsRAlg *)
    - intros * qA [ihA dA] qh [ihh dh] qt [iht dt] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ≅ h : _] |- _ => rename h into lh end.
      match goal with h : [Δ2 |-[al] h' ≅ _ : _] |- _ => rename h into rh end.
      match goal with h : [Δ1 |-[al] _ ≅ t : _] |- _ => rename h into lt end.
      match goal with h : [Δ2 |-[al] t' ≅ _ : _] |- _ => rename h into rt end.
      match goal with h : [Δ1 |-[al] _ ~h b ▹ _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ~h _ ▹ _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_eqList_wt_ty _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_eqList_wt_ty _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      premof @neuEqListConsRAlg_prem1 pl pl1; premof @neuEqListConsRAlg_prem1 pr pr1.
      pose proof (sound_tm (fst pl1) (snd pl1) lh) as slh.
      pose proof (sound_tm (fst pr1) (snd pr1) rh) as srh.
      premof @neuEqListConsRAlg_prem2 pl pl2; premof @neuEqListConsRAlg_prem2 pr pr2.
      pose proof (sound_tm (fst pl2) (snd pl2) lt) as slt.
      pose proof (sound_tm (fst pr2) (snd pr2) rt) as srt.
      premof @neuEqListConsRAlg_prem3 pl pl3; premof @neuEqListConsRAlg_prem3 pr pr3.
      pose proof (stab_tyconv HΓ2 dA) as eA2.
      pose proof (TypeSym slA) as eA1.
      eapply neuEqListConsRAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply (ihh Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1|exact eA2|exact (fst pl1)|exact (snd pr1)|exact lh|exact rh].
      + eapply (iht Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl2)|exact (snd pr2)|exact lt|exact rt].
        * now eapply TypeListCong.
        * now eapply TypeListCong.
      + eapply ne_tr3_red; [exact ihb|exact HΓ1|exact HΓ2|exact (fst pl3)|exact (snd pr3)|exact lb|exact rb].
    (* neuEqSigWLAlg *)
    - intros * qA [ihA dA] qB [ihB dB] qa [iha da] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [_ |-[al] _ ≅ B] |- _ => rename h into lB end.
      match goal with h : [_ |-[al] B' ≅ _] |- _ => rename h into rB end.
      match goal with h : [Δ1 |-[al] _ ~h a ▹ _] |- _ => rename h into la end.
      match goal with h : [Δ2 |-[al] a' ~h _ ▹ _] |- _ => rename h into ra end.
      match goal with h : [Δ1 |-[al] _ ≅ b : _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ≅ _ : _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_eqSigW_wt_ty _ _ _ _ _ _ _ _ _ (wm, wn)) as [hA hA'].
      pose proof (obs_eqSigW_wt_ty _ _ _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_eqSigW_wt_ty _ _ _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      premof @obs_eqSigW_wt_ty1 pl plB; premof @obs_eqSigW_wt_ty1 pr prB.
      pose proof (sound_ty (fst plB) (snd plB) lB) as slB.
      pose proof (sound_ty (fst prB) (snd prB) rB) as srB.
      premof @neuEqSigWLAlg_prem2 pl pl2; premof @neuEqSigWLAlg_prem2 pr pr2.
      pose proof (sound_neh (fst pl2) (snd pl2) la) as sla.
      pose proof (sound_neh (fst pr2) (snd pr2) ra) as sra.
      premof @neuEqSigWLAlg_prem3 pl pl3; premof @neuEqSigWLAlg_prem3 pr pr3.
      pose proof (stab_tyconv (ccons_refl HΓ2 hA) dB) as eB2.
      eapply neuEqSigWLAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply ihB; [| |exact (fst plB)|exact (snd prB)|exact lB|exact rB].
        * eapply conv_ccons; [exact HΓ1|]. eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), slA.
        * eapply conv_ccons; [exact HΓ2|exact dA].
      + eapply ne_tr3_red; [exact iha|exact HΓ1|exact HΓ2|exact (fst pl2)|exact (snd pr2)|exact la|exact ra].
      + eapply (ihb Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl3)|exact (snd pr3)|exact lb|exact rb].
        * eapply TypeSym, obs_sigW_conv; [exact slA|exact slB].
        * eapply obs_sigW_conv; [exact (stab_tyconv HΓ2 dA)|exact eB2].
    (* neuEqSigWRAlg *)
    - intros * qA [ihA dA] qB [ihB dB] qa1 [iha1 da1] qa2 [iha2 da2] qb [ihb db] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [_ |-[al] _ ≅ B] |- _ => rename h into lB end.
      match goal with h : [_ |-[al] B' ≅ _] |- _ => rename h into rB end.
      match goal with h : [Δ1 |-[al] _ ≅ a1 : _] |- _ => rename h into la1 end.
      match goal with h : [Δ2 |-[al] a1' ≅ _ : _] |- _ => rename h into ra1 end.
      match goal with h : [Δ1 |-[al] _ ≅ a2 : _] |- _ => rename h into la2 end.
      match goal with h : [Δ2 |-[al] a2' ≅ _ : _] |- _ => rename h into ra2 end.
      match goal with h : [Δ1 |-[al] _ ~h b ▹ _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ~h _ ▹ _] |- _ => rename h into rb end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_eqSigW_wt_ty _ _ _ _ _ _ _ _ _ (wm, wn)) as [hA hA'].
      pose proof (obs_eqSigW_wt_ty _ _ _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_eqSigW_wt_ty _ _ _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      premof @obs_eqSigW_wt_ty1 pl plB; premof @obs_eqSigW_wt_ty1 pr prB.
      pose proof (sound_ty (fst plB) (snd plB) lB) as slB.
      pose proof (sound_ty (fst prB) (snd prB) rB) as srB.
      premof @neuEqSigWRAlg_prem2 pl pl2; premof @neuEqSigWRAlg_prem2 pr pr2.
      pose proof (sound_tm (fst pl2) (snd pl2) la1) as sla1.
      pose proof (sound_tm (fst pr2) (snd pr2) ra1) as sra1.
      premof @neuEqSigWRAlg_prem3 pl pl3; premof @neuEqSigWRAlg_prem3 pr pr3.
      pose proof (sound_tm (fst pl3) (snd pl3) la2) as sla2.
      pose proof (sound_tm (fst pr3) (snd pr3) ra2) as sra2.
      premof @neuEqSigWRAlg_prem4 pl pl4; premof @neuEqSigWRAlg_prem4 pr pr4.
      pose proof (stab_tyconv (ccons_refl HΓ2 hA) dB) as eB2.
      pose proof (stab_tyconv HΓ2 dA) as eA2.
      eapply neuEqSigWRAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply ihB; [| |exact (fst plB)|exact (snd prB)|exact lB|exact rB].
        * eapply conv_ccons; [exact HΓ1|]. eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), slA.
        * eapply conv_ccons; [exact HΓ2|exact dA].
      + eapply (iha1 Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (TypeSym slA)|exact eA2|exact (fst pl2)|exact (snd pr2)|exact la1|exact ra1].
      + eapply (iha2 Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl3)|exact (snd pr3)|exact la2|exact ra2].
        * eapply TypeSym, typing_subst1; [exact sla1|exact slB].
        * eapply typing_subst1; [exact (stab_tmconv HΓ2 da1)|exact eB2].
      + eapply ne_tr3_red; [exact ihb|exact HΓ1|exact HΓ2|exact (fst pl4)|exact (snd pr4)|exact lb|exact rb].
    (* neuEqTyLAlg *)
    - intros * wA wA' qA [ihA dA] qB [ihB dB] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ~h A ▹ U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ~h _ ▹ U] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ≅ B] |- _ => rename h into lB end.
      match goal with h : [Δ2 |-[al] B' ≅ _] |- _ => rename h into rB end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      premof @neuEqTyLAlg_prem2 pl pl2; premof @neuEqTyLAlg_prem2 pr pr2.
      pose proof (sound_neh (fst pl2) (snd pl2) lA) as slA.
      pose proof (sound_neh (fst pr2) (snd pr2) rA) as srA.
      premof @neuEqTyLAlg_prem3 pl pl3; premof @neuEqTyLAlg_prem3 pr pr3.
      eapply neuEqTyLAlg; [eassumption|eassumption| |].
      + eapply ne_tr3_red; [exact ihA|exact HΓ1|exact HΓ2|exact (fst pl2)|exact (snd pr2)|exact lA|exact rA].
      + eapply (ihB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst pl3)|exact (snd pr3)|exact lB|exact rB].
    (* neuEqTyRAlg *)
    - intros * hA hA' qA [ihA dA] wB wB' qB [ihB dB] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ~h B ▹ U] |- _ => rename h into lB end.
      match goal with h : [Δ2 |-[al] B' ~h _ ▹ U] |- _ => rename h into rB end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (neuEqTyRAlg_prem2 _ _ _ _ _ pl) as pl2.
      pose proof (neuEqTyRAlg_prem2 _ _ _ _ _ pr) as pr2.
      pose proof (sound_ty (fst pl2) (snd pl2) lA) as slA.
      pose proof (sound_ty (fst pr2) (snd pr2) rA) as srA.
      premof @neuEqTyRAlg_prem5 pl pl5; premof @neuEqTyRAlg_prem5 pr pr5.
      eapply neuEqTyRAlg; [eassumption|eassumption| |eassumption|eassumption|].
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst pl2)|exact (snd pr2)|exact lA|exact rA].
      + eapply ne_tr3_red; [exact ihB|exact HΓ1|exact HΓ2|exact (fst pl5)|exact (snd pr5)|exact lB|exact rB].
    (* neuCastLAlg *)
    - intros * wc wc' wA wA' qA [ihA dA] qB [ihB dB] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      pose proof (ctx_tr HΓ1 HΓ2) as H12; pose proof (ctx_tr HΓ2 HΓ1) as H21.
      pose proof (obs_cast_wt1 _ _ _ _ _ wm) as [hA hB _ _].
      pose proof (obs_cast_wt1 _ _ _ _ _ wn) as [hA' hB' _ _].
      tr_inv l IHX IHY.
      + (* left: congruence *)
        match goal with h : [Δ1 |-[al] _ ~h A ▹ U] |- _ => rename h into lA end.
        match goal with h : [Δ1 |-[al] _ ≅ B] |- _ => rename h into lB end.
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (wX, stab_wt HΓ1 wm) as pl.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hB0 _ _].
        premof @obs_castA_wt_whne pl plA.
        pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pl tt) as plt.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] A' ~h _ ▹ U] |- _ => rename h into rA end.
          match goal with h : [Δ2 |-[al] B' ≅ _] |- _ => rename h into rB end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hB1 _ _].
          premof @obs_castA_wt_whne pr prA.
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          eapply neuCastLAlg; [eassumption|eassumption|eassumption|eassumption| | |].
          -- eapply ne_tr3_red; [exact ihA|exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
          -- eapply (ihB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hB0|exact hB1|exact lB|exact rB].
          -- eapply ne_tr3_red; [exact iht|exact HΓ1|exact HΓ2|exact (fst plt)|exact (snd prt)|exact lt|exact rt].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] A' ≅ B'] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          apply nered_inv in lt as (Tlt&[lt' _ _]).
          eapply neuCastReflLAlg; [eassumption| |].
          -- eapply algo_ty_sym; [exact hB0|exact hA0|].
             eapply (ihB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hB0|exact (stab_ty H12 hA0)|exact lB|].
             eapply castL_ty_r; [exact ihA|exact HΓ1|exact HΓ2|exact wA'|exact hA0|exact (stab_ty HΓ2 hB')|exact lA|exact rAB].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact (fst plt)|exact wY|exact lt'|exact r'].
      + (* left: Cast-Refl *)
        match goal with h : [Δ1 |-[al] A ≅ B] |- _ => rename h into lAB end.
        match goal with h : [Δ1 |-[al] _ ~ t ▹ _] |- _ => rename h into l' end.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] A' ~h _ ▹ U] |- _ => rename h into rA end.
          match goal with h : [Δ2 |-[al] B' ≅ _] |- _ => rename h into rB end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hB1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          eapply neuCastReflRAlg; [eassumption| |].
          -- eapply (ihB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (stab_ty H21 hA1)|exact hB1| |exact rB].
             eapply castL_ty_l; [exact ihA|exact HΓ1|exact HΓ2|exact wA|exact (stab_ty HΓ1 hA)|exact (stab_ty HΓ1 hB)|exact hA1|exact lAB|exact rA].
          -- apply nered_inv in rt as (Trt&[rt' _ _]).
             eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact (snd prt)|exact l'|exact rt'].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l'|exact r'].
    (* neuCastRAlg *)
    - intros * hA hA' qA [ihA dA] wB wB' qB [ihB dB] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ~h B ▹ U] |- _ => rename h into lB end.
      match goal with h : [Δ2 |-[al] B' ~h _ ▹ U] |- _ => rename h into rB end.
      match goal with h : [Δ1 |-[al] _ ≅ t : _] |- _ => rename h into lt end.
      match goal with h : [Δ2 |-[al] t' ≅ _ : _] |- _ => rename h into rt end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_castA_wt _ _ _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_castA_wt _ _ _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      premof @obs_castB_wt_whne pl plB; premof @obs_castB_wt_whne pr prB.
      pose proof (obs_castt_conv (X := unit) _ _ _ _ _ _ _ _ _ pl slA tt) as plt.
      pose proof (obs_castt_conv (X := unit) _ _ _ _ _ _ _ _ _ pr srA tt) as prt.
      eapply neuCastRAlg; [eassumption|eassumption| |eassumption|eassumption| |].
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply ne_tr3_red; [exact ihB|exact HΓ1|exact HΓ2|exact (fst plB)|exact (snd prB)|exact lB|exact rB].
      + eapply (iht Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (TypeSym slA)|exact (stab_tyconv HΓ2 dA)|exact (fst plt)|exact (snd prt)|exact lt|exact rt].
    (* neuCastHeadAlg *)
    - intros * hA hB eAB hA' hB' eAB' qA [ihA dA] qB [ihB dB] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      tr_inv l IHX IHY.
      tr_inv r IHX IHY.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ≅ B] |- _ => rename h into lB end.
      match goal with h : [Δ2 |-[al] B' ≅ _] |- _ => rename h into rB end.
      match goal with h : [Δ1 |-[al] _ ≅ t : _] |- _ => rename h into lt end.
      match goal with h : [Δ2 |-[al] t' ≅ _ : _] |- _ => rename h into rt end.
      pose proof (wX, stab_wt HΓ1 wm) as pl.
      pose proof (stab_wt HΓ2 wn, wY) as pr.
      pose proof (obs_castA_wt _ _ _ _ _ _ _ _ _ pl) as plA.
      pose proof (obs_castA_wt _ _ _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      pose proof (obs_castB_wt (X := unit) _ _ _ _ _ _ _ _ _ pl tt) as plB.
      pose proof (obs_castB_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prB.
      pose proof (obs_castt_conv (X := unit) _ _ _ _ _ _ _ _ _ pl slA tt) as plt.
      pose proof (obs_castt_conv (X := unit) _ _ _ _ _ _ _ _ _ pr srA tt) as prt.
      eapply neuCastHeadAlg; [eassumption|eassumption|eassumption|eassumption|eassumption|eassumption| | |].
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply (ihB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plB)|exact (snd prB)|exact lB|exact rB].
      + eapply (iht Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (TypeSym slA)|exact (stab_tyconv HΓ2 dA)|exact (fst plt)|exact (snd prt)|exact lt|exact rt].
    (* neuCastSigWAlg *)
    - intros * qAB [ihAB dAB] qCD [ihCD dCD] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      pose proof (obs_cast_wt1 _ _ _ _ _ wm) as [hA hC _ _].
      pose proof (obs_cast_wt1 _ _ _ _ _ wn) as [hA' hC' _ _].
      destruct (ne_whne _ _ _ _ l) as [wXn _].
      destruct (ne_whne _ _ _ _ r) as [_ wYn].
      tr_inv l IHX IHY.
      + (* left: congruence *)
        match goal with h : [Δ1 |-[al] _ ≅ tSigW _ A B] |- _ => rename h into lAB end.
        match goal with h : [Δ1 |-[al] _ ≅ tSigW _ C D] |- _ => rename h into lCD end.
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (wX, stab_wt HΓ1 wm) as pl.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hC0 _ _].
        pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pl tt) as plt.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] tSigW _ A' B' ≅ _] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] tSigW _ C' D' ≅ _] |- _ => rename h into rCD end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hC1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          eapply neuCastSigWAlg.
          -- eapply (ihAB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hA0|exact hA1|exact lAB|exact rAB].
          -- eapply (ihCD Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hC0|exact hC1|exact lCD|exact rCD].
          -- eapply ne_tr3_red; [exact iht|exact HΓ1|exact HΓ2|exact (fst plt)|exact (snd prt)|exact lt|exact rt].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] tSigW _ A' B' ≅ tSigW _ C' D'] |- _ => rename h into rAC end.
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          apply nered_inv in lt as (Tlt&[lt' _ _]).
          eapply neuCastReflLAlg; [eassumption| |].
          -- eapply cast_ty_r; [exact ihAB|exact ihCD|exact HΓ1|exact HΓ2|exact hA0|exact hC0|exact (stab_ty HΓ2 hA')|exact (stab_ty HΓ2 hC')|exact lAB|exact lCD|exact rAC].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact (fst plt)|exact wY|exact lt'|exact r'].
      + (* left: Cast-Refl *)
        match goal with h : [Δ1 |-[al] tSigW _ A B ≅ tSigW _ C D] |- _ => rename h into lAC end.
        match goal with h : [Δ1 |-[al] _ ~ t ▹ _] |- _ => rename h into l' end.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] tSigW _ A' B' ≅ _] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] tSigW _ C' D' ≅ _] |- _ => rename h into rCD end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hC1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          apply nered_inv in rt as (Trt&[rt' _ _]).
          eapply neuCastReflRAlg; [eassumption| |].
          -- eapply cast_ty_l; [exact ihAB|exact ihCD|exact HΓ1|exact HΓ2|exact (stab_ty HΓ1 hA)|exact (stab_ty HΓ1 hC)|exact hA1|exact hC1|exact lAC|exact rAB|exact rCD].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact (snd prt)|exact l'|exact rt'].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l'|exact r'].
    (* neuCastListAlg *)
    - intros * qAB [ihAB dAB] qCD [ihCD dCD] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      pose proof (obs_cast_wt1 _ _ _ _ _ wm) as [hA hC _ _].
      pose proof (obs_cast_wt1 _ _ _ _ _ wn) as [hA' hC' _ _].
      destruct (ne_whne _ _ _ _ l) as [wXn _].
      destruct (ne_whne _ _ _ _ r) as [_ wYn].
      tr_inv l IHX IHY.
      + (* left: congruence *)
        match goal with h : [Δ1 |-[al] _ ≅ tList A] |- _ => rename h into lAB end.
        match goal with h : [Δ1 |-[al] _ ≅ tList C] |- _ => rename h into lCD end.
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (wX, stab_wt HΓ1 wm) as pl.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hC0 _ _].
        pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pl tt) as plt.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] tList A' ≅ _] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] tList C' ≅ _] |- _ => rename h into rCD end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hC1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          eapply neuCastListAlg.
          -- eapply (ihAB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hA0|exact hA1|exact lAB|exact rAB].
          -- eapply (ihCD Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hC0|exact hC1|exact lCD|exact rCD].
          -- eapply ne_tr3_red; [exact iht|exact HΓ1|exact HΓ2|exact (fst plt)|exact (snd prt)|exact lt|exact rt].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] tList A' ≅ tList C'] |- _ => rename h into rAC end.
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          apply nered_inv in lt as (Tlt&[lt' _ _]).
          eapply neuCastReflLAlg; [eassumption| |].
          -- eapply cast_ty_r; [exact ihAB|exact ihCD|exact HΓ1|exact HΓ2|exact hA0|exact hC0|exact (stab_ty HΓ2 hA')|exact (stab_ty HΓ2 hC')|exact lAB|exact lCD|exact rAC].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact (fst plt)|exact wY|exact lt'|exact r'].
      + (* left: Cast-Refl *)
        match goal with h : [Δ1 |-[al] tList A ≅ tList C] |- _ => rename h into lAC end.
        match goal with h : [Δ1 |-[al] _ ~ t ▹ _] |- _ => rename h into l' end.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] tList A' ≅ _] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] tList C' ≅ _] |- _ => rename h into rCD end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hC1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          apply nered_inv in rt as (Trt&[rt' _ _]).
          eapply neuCastReflRAlg; [eassumption| |].
          -- eapply cast_ty_l; [exact ihAB|exact ihCD|exact HΓ1|exact HΓ2|exact (stab_ty HΓ1 hA)|exact (stab_ty HΓ1 hC)|exact hA1|exact hC1|exact lAC|exact rAB|exact rCD].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact (snd prt)|exact l'|exact rt'].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l'|exact r'].
    (* neuCastIdAlg *)
    - intros * qAB [ihAB dAB] qCD [ihCD dCD] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      pose proof (obs_cast_wt1 _ _ _ _ _ wm) as [hA hC _ _].
      pose proof (obs_cast_wt1 _ _ _ _ _ wn) as [hA' hC' _ _].
      destruct (ne_whne _ _ _ _ l) as [wXn _].
      destruct (ne_whne _ _ _ _ r) as [_ wYn].
      tr_inv l IHX IHY.
      + (* left: congruence *)
        match goal with h : [Δ1 |-[al] _ ≅ tId A x y] |- _ => rename h into lAB end.
        match goal with h : [Δ1 |-[al] _ ≅ tId C u v] |- _ => rename h into lCD end.
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (wX, stab_wt HΓ1 wm) as pl.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hC0 _ _].
        pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pl tt) as plt.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] tId A' x' y' ≅ _] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] tId C' u' v' ≅ _] |- _ => rename h into rCD end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hC1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          eapply neuCastIdAlg.
          -- eapply (ihAB Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hA0|exact hA1|exact lAB|exact rAB].
          -- eapply (ihCD Δ1 Δ2); [exact HΓ1|exact HΓ2|exact hC0|exact hC1|exact lCD|exact rCD].
          -- eapply ne_tr3_red; [exact iht|exact HΓ1|exact HΓ2|exact (fst plt)|exact (snd prt)|exact lt|exact rt].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] tId A' x' y' ≅ tId C' u' v'] |- _ => rename h into rAC end.
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          apply nered_inv in lt as (Tlt&[lt' _ _]).
          eapply neuCastReflLAlg; [eassumption| |].
          -- eapply cast_ty_r; [exact ihAB|exact ihCD|exact HΓ1|exact HΓ2|exact hA0|exact hC0|exact (stab_ty HΓ2 hA')|exact (stab_ty HΓ2 hC')|exact lAB|exact lCD|exact rAC].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact (fst plt)|exact wY|exact lt'|exact r'].
      + (* left: Cast-Refl *)
        match goal with h : [Δ1 |-[al] tId A x y ≅ tId C u v] |- _ => rename h into lAC end.
        match goal with h : [Δ1 |-[al] _ ~ t ▹ _] |- _ => rename h into l' end.
        tr_inv r IHX IHY.
        * (* right: congruence *)
          match goal with h : [Δ2 |-[al] tId A' x' y' ≅ _] |- _ => rename h into rAB end.
          match goal with h : [Δ2 |-[al] tId C' u' v' ≅ _] |- _ => rename h into rCD end.
          match goal with h : [Δ2 |-[al] t' ~h _ ▹ _] |- _ => rename h into rt end.
          pose proof (stab_wt HΓ2 wn, wY) as pr.
          pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hC1 _ _].
          pose proof (obs_castt_wt (X := unit) _ _ _ _ _ _ _ _ _ pr tt) as prt.
          apply nered_inv in rt as (Trt&[rt' _ _]).
          eapply neuCastReflRAlg; [eassumption| |].
          -- eapply cast_ty_l; [exact ihAB|exact ihCD|exact HΓ1|exact HΓ2|exact (stab_ty HΓ1 hA)|exact (stab_ty HΓ1 hC)|exact hA1|exact hC1|exact lAC|exact rAB|exact rCD].
          -- eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact (snd prt)|exact l'|exact rt'].
        * (* right: Cast-Refl *)
          match goal with h : [Δ2 |-[al] t' ~ _ ▹ _] |- _ => rename h into r' end.
          eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l'|exact r'].
    (* neuCastReflLAlg *)
    - intros * w qAB [ihAB dAB] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      pose proof (obs_cast_wt1 _ _ _ _ _ wm) as [hA hB _ _].
      destruct (ne_whne _ _ _ _ l) as [wXn _].
      tr_inv l IHX IHY.
      + (* left: neuCastLAlg, compared through [A ≅ B] *)
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hB0 _ ht0].
        apply nered_inv in lt as (Tlt&[lt' _ _]).
        eapply neuCastReflLAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|eexists; exact ht0|exact wY|exact lt'|exact r].
        eapply (ihAB Δ1 Δ1); [exact HΓ1|exact HΓ1|exact hA0|exact hB0| |].
        1: first [eassumption | eapply ty_of_neh; eassumption].
        eapply algo_ty_sym; [exact hB0|exact (stab_ty HΓ1 hB)|eassumption].
      + (* left: neuCastSigWAlg, compared through [A ≅ B] *)
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hB0 _ ht0].
        apply nered_inv in lt as (Tlt&[lt' _ _]).
        eapply neuCastReflLAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|eexists; exact ht0|exact wY|exact lt'|exact r].
        eapply (ihAB Δ1 Δ1); [exact HΓ1|exact HΓ1|exact hA0|exact hB0| |].
        1: first [eassumption | eapply ty_of_neh; eassumption].
        eapply algo_ty_sym; [exact hB0|exact (stab_ty HΓ1 hB)|eassumption].
      + (* left: neuCastListAlg, compared through [A ≅ B] *)
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hB0 _ ht0].
        apply nered_inv in lt as (Tlt&[lt' _ _]).
        eapply neuCastReflLAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|eexists; exact ht0|exact wY|exact lt'|exact r].
        eapply (ihAB Δ1 Δ1); [exact HΓ1|exact HΓ1|exact hA0|exact hB0| |].
        1: first [eassumption | eapply ty_of_neh; eassumption].
        eapply algo_ty_sym; [exact hB0|exact (stab_ty HΓ1 hB)|eassumption].
      + (* left: neuCastIdAlg, compared through [A ≅ B] *)
        match goal with h : [Δ1 |-[al] _ ~h t ▹ _] |- _ => rename h into lt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wX) as [hA0 hB0 _ ht0].
        apply nered_inv in lt as (Tlt&[lt' _ _]).
        eapply neuCastReflLAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|eexists; exact ht0|exact wY|exact lt'|exact r].
        eapply (ihAB Δ1 Δ1); [exact HΓ1|exact HΓ1|exact hA0|exact hB0| |].
        1: first [eassumption | eapply ty_of_neh; eassumption].
        eapply algo_ty_sym; [exact hB0|exact (stab_ty HΓ1 hB)|eassumption].
      + (* left: Cast-Refl on the right *)
        match goal with h : [Δ1 |-[al] X ~ t ▹ _] |- _ => rename h into l' end.
        eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l'|exact r].
    (* neuCastReflRAlg *)
    - intros * w qAB [ihAB dAB] qt [iht dt] [wm wn].
      eapply tr3_wf; intros X Y IHX IHY Δ1 Δ2 T1 T2 HΓ1 HΓ2 wX wY l r.
      pose proof (obs_cast_wt1 _ _ _ _ _ wn) as [hA hB _ _].
      destruct (ne_whne _ _ _ _ r) as [_ wYn].
      tr_inv r IHX IHY.
      + (* right: neuCastLAlg *)
        match goal with h : [Δ2 |-[al] t ~h _ ▹ _] |- _ => rename h into rt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hB1 _ ht1].
        apply nered_inv in rt as (Trt&[rt' _ _]).
        eapply neuCastReflRAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|exact wX|eexists; exact ht1|exact l|exact rt'].
        eapply algo_conv_ty_ctx; [|exact (ctx_tr HΓ1 HΓ2)|exact hA1|exact hB1].
        eapply (ihAB Δ2 Δ2); [exact HΓ2|exact HΓ2|exact hA1|exact hB1| |eassumption].
        eapply algo_ty_sym; [exact (stab_ty HΓ2 hA)|exact hA1|].
        first [eassumption | eapply ty_of_neh; eassumption].
      + (* right: neuCastSigWAlg *)
        match goal with h : [Δ2 |-[al] t ~h _ ▹ _] |- _ => rename h into rt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hB1 _ ht1].
        apply nered_inv in rt as (Trt&[rt' _ _]).
        eapply neuCastReflRAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|exact wX|eexists; exact ht1|exact l|exact rt'].
        eapply algo_conv_ty_ctx; [|exact (ctx_tr HΓ1 HΓ2)|exact hA1|exact hB1].
        eapply (ihAB Δ2 Δ2); [exact HΓ2|exact HΓ2|exact hA1|exact hB1| |eassumption].
        eapply algo_ty_sym; [exact (stab_ty HΓ2 hA)|exact hA1|].
        first [eassumption | eapply ty_of_neh; eassumption].
      + (* right: neuCastListAlg *)
        match goal with h : [Δ2 |-[al] t ~h _ ▹ _] |- _ => rename h into rt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hB1 _ ht1].
        apply nered_inv in rt as (Trt&[rt' _ _]).
        eapply neuCastReflRAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|exact wX|eexists; exact ht1|exact l|exact rt'].
        eapply algo_conv_ty_ctx; [|exact (ctx_tr HΓ1 HΓ2)|exact hA1|exact hB1].
        eapply (ihAB Δ2 Δ2); [exact HΓ2|exact HΓ2|exact hA1|exact hB1| |eassumption].
        eapply algo_ty_sym; [exact (stab_ty HΓ2 hA)|exact hA1|].
        first [eassumption | eapply ty_of_neh; eassumption].
      + (* right: neuCastIdAlg *)
        match goal with h : [Δ2 |-[al] t ~h _ ▹ _] |- _ => rename h into rt end.
        pose proof (obs_cast_wt1 _ _ _ _ _ wY) as [hA1 hB1 _ ht1].
        apply nered_inv in rt as (Trt&[rt' _ _]).
        eapply neuCastReflRAlg; [eassumption| |].
        2: eapply iht; [exact HΓ1|exact HΓ2|exact wX|eexists; exact ht1|exact l|exact rt'].
        eapply algo_conv_ty_ctx; [|exact (ctx_tr HΓ1 HΓ2)|exact hA1|exact hB1].
        eapply (ihAB Δ2 Δ2); [exact HΓ2|exact HΓ2|exact hA1|exact hB1| |eassumption].
        eapply algo_ty_sym; [exact (stab_ty HΓ2 hA)|exact hA1|].
        first [eassumption | eapply ty_of_neh; eassumption].
      + (* right: Cast-Refl on the left *)
        match goal with h : [Δ2 |-[al] t ~ Y ▹ _] |- _ => rename h into r' end.
        eapply iht; [exact HΓ1|exact HΓ2|exact wX|exact wY|exact l|exact r'].
    (* neuConvRed *)
    - intros * qm [ihm _] _ _ _.
      exact ihm.
    (* termConvRed *)
    - intros * rA rt ru q' [ih _] [ht hu] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      apply tmconv_inv in l as (A1'&X'&t''&[rA1 rX rt' l']).
      apply tmconv_inv in r as (A2'&u''&Y'&[rA2 ru' rY r']).
      pose proof (tmred_whnf _ _ _ _ q') as [wt' wu' _].
      assert (t'' = t') as ->.
      { eapply whred_det; tea. now apply tmred_whnf in l' as []. }
      assert (u'' = u') as ->.
      { eapply whred_det; tea. now apply tmred_whnf in r' as []. }
      econstructor; [exact rA1|exact rX|exact rY|].
      eapply (ih Δ1 Δ2); [exact HΓ1|exact HΓ2| | | | |exact l'|exact r'].
      + eapply red_tyconv; [exact rA|exact rA1|exact eA1].
      + eapply red_tyconv; [exact rA|exact rA2|exact eA2].
      + exact (fst (termConvRed_prem3 _ _ _ _ _ _ _ rA1 rX rX (hX, hX))).
      + exact (fst (termConvRed_prem3 _ _ _ _ _ _ _ rA2 rY rY (hY, hY))).
    (* termPiCongAlg *)
    - intros * qA [ihA dA] qB [ihB dB] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ A : U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _ : U] |- _ => rename h into rA end.
      match goal with h : [_ |-[al] _ ≅ B : U] |- _ => rename h into lB end.
      match goal with h : [_ |-[al] B' ≅ _ : U] |- _ => rename h into rB end.
      pose proof (hX, stab_tm HΓ1 hP) as pl.
      pose proof (stab_tm HΓ2 hP', hY) as pr.
      pose proof (termPiCongAlg_prem0 _ _ _ _ _ pl) as plA.
      pose proof (termPiCongAlg_prem0 _ _ _ _ _ pr) as prA.
      pose proof (sound_tm (fst plA) (snd plA) lA) as slA.
      pose proof (sound_tm (fst prA) (snd prA) rA) as srA.
      pose proof (termPiCongAlg_prem1 _ _ _ _ _ slA pl) as plB.
      pose proof (termPiCongAlg_prem1 _ _ _ _ _ srA pr) as prB.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termPiCongAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plA)|exact (snd prA)|exact lA|exact rA].
        all: eapply TypeRefl; now econstructor.
      + eapply ihB; [| | | |exact (fst plB)|exact (snd prB)|exact lB|exact rB].
        * eapply conv_ccons; [exact HΓ1|]. eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), convUniv, slA.
        * eapply conv_ccons; [exact HΓ2|]. now eapply convUniv.
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ1|]; econstructor; exact (fst plA).
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ2|]; econstructor; exact (fst prA).
    (* termNatReflAlg *)
    - intros * _ Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      now econstructor.
    (* termZeroReflAlg *)
    - intros * _ Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_nat_l in eA1 as ->; [|exact iA1].
      apply conv_nat_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      now econstructor.
    (* termSuccCongAlg *)
    - intros * qt [iht dt] [hs hs'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_nat_l in eA1 as ->; [|exact iA1].
      apply conv_nat_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      pose proof (termSuccCongAlg_prem0 _ _ _ (hX, stab_tm HΓ1 hs)) as pl.
      pose proof (termSuccCongAlg_prem0 _ _ _ (stab_tm HΓ2 hs', hY)) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termSuccCongAlg.
      eapply (iht Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl)|exact (snd pr)|eassumption|eassumption].
      all: eapply TypeRefl; now econstructor.
    (* termEmptyReflAlg *)
    - intros * _ Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      now econstructor.
    (* termFunConvAlg *)
    - intros * wf wg qe [ih dqe] [hf hg] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [wX _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ wY iA2].
      pose proof (wfTermConv (stab_tm HΓ1 hf) eA1) as hf1.
      pose proof (wfTermConv (stab_tm HΓ2 hg) eA2) as hg2.
      apply conv_prod_l in eA1 as (A1'&B1'&[-> eA1 eB1]); [|exact iA1].
      apply conv_prod_l in eA2 as (A2'&B2'&[-> eA2 eB2]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [_ |-[al] _ ≅ eta_expand _ f : _] |- _ => rename h into le end.
      match goal with h : [_ |-[al] eta_expand _ g ≅ _ : _] |- _ => rename h into re end.
      pose proof (termFunConvAlg_prem2 _ _ _ _ _ wX wf (hX, hf1)) as pl.
      pose proof (termFunConvAlg_prem2 _ _ _ _ _ wg wY (hg2, hY)) as pr.
      eapply termFunConvAlg; [exact wX|exact wY|].
      eapply ih; [| |exact eB1|exact eB2|exact (fst pl)|exact (snd pr)|exact le|exact re].
      + eapply conv_ccons; [exact HΓ1|]. exact (stab_tyconv (ctx_sym HΓ1) (TypeSym eA1)).
      + eapply conv_ccons; [exact HΓ2|]. exact (stab_tyconv (ctx_sym HΓ2) (TypeSym eA2)).
    (* termSigCongAlg *)
    - intros * qA [ihA dA] qB [ihB dB] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ A : U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _ : U] |- _ => rename h into rA end.
      match goal with h : [_ |-[al] _ ≅ B : U] |- _ => rename h into lB end.
      match goal with h : [_ |-[al] B' ≅ _ : U] |- _ => rename h into rB end.
      pose proof (hX, stab_tm HΓ1 hP) as pl.
      pose proof (stab_tm HΓ2 hP', hY) as pr.
      pose proof (termSigCongAlg_prem0 _ _ _ _ _ pl) as plA.
      pose proof (termSigCongAlg_prem0 _ _ _ _ _ pr) as prA.
      pose proof (sound_tm (fst plA) (snd plA) lA) as slA.
      pose proof (sound_tm (fst prA) (snd prA) rA) as srA.
      pose proof (termSigCongAlg_prem1 _ _ _ _ _ slA pl) as plB.
      pose proof (termSigCongAlg_prem1 _ _ _ _ _ srA pr) as prB.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termSigCongAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plA)|exact (snd prA)|exact lA|exact rA].
        all: eapply TypeRefl; now econstructor.
      + eapply ihB; [| | | |exact (fst plB)|exact (snd prB)|exact lB|exact rB].
        * eapply conv_ccons; [exact HΓ1|]. eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), convUniv, slA.
        * eapply conv_ccons; [exact HΓ2|]. now eapply convUniv.
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ1|]; econstructor; exact (fst plA).
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ2|]; econstructor; exact (fst prA).
    (* termPairConvAlg *)
    - intros * wp wq qf [ihf df] qs [ihs ds] [hp hq] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [wX _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ wY iA2].
      pose proof (wfTermConv (stab_tm HΓ1 hp) eA1) as hp1.
      pose proof (wfTermConv (stab_tm HΓ2 hq) eA2) as hq2.
      apply conv_sig_l in eA1 as (A1'&B1'&[-> eA1 eB1]); [|exact iA1].
      apply conv_sig_l in eA2 as (A2'&B2'&[-> eA2 eB2]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] tFst _ _ ≅ tFst _ p : _] |- _ => rename h into lf end.
      match goal with h : [Δ1 |-[al] tSnd _ _ ≅ tSnd _ p : _] |- _ => rename h into ls end.
      match goal with h : [Δ2 |-[al] tFst _ q ≅ tFst _ _ : _] |- _ => rename h into rf end.
      match goal with h : [Δ2 |-[al] tSnd _ q ≅ tSnd _ _ : _] |- _ => rename h into rs end.
      pose proof (termPairConvAlg_prem2 _ _ _ _ _ wX wp (hX, hp1)) as plf.
      pose proof (termPairConvAlg_prem2 _ _ _ _ _ wq wY (hq2, hY)) as prf.
      pose proof (sound_tm (fst plf) (snd plf) lf) as slf.
      pose proof (sound_tm (fst prf) (snd prf) rf) as srf.
      pose proof (termPairConvAlg_prem3 _ _ _ _ _ wX wp slf (hX, hp1)) as pls.
      pose proof (termPairConvAlg_prem3 _ _ _ _ _ wq wY srf (hq2, hY)) as prs.
      eapply termPairConvAlg; [exact wX|exact wY| |].
      + eapply (ihf Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1|exact eA2|exact (fst plf)|exact (snd prf)|exact lf|exact rf].
      + eapply (ihs Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pls)|exact (snd prs)|exact ls|exact rs].
        * eapply typing_subst1; [|exact eB1].
          eapply TermConv; [eapply TermSym; exact slf|]. now eapply TypeSym.
        * eapply typing_subst1; [|exact eB2].
          exact (stab_tmconv HΓ2 df).
    (* termIdCongAlg *)
    - intros * qA [ihA dA] qx [ihx dx] qy [ihy dy] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ A : U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _ : U] |- _ => rename h into rA end.
      match goal with h : [Δ1 |-[al] _ ≅ x : _] |- _ => rename h into lx end.
      match goal with h : [Δ2 |-[al] x' ≅ _ : _] |- _ => rename h into rx end.
      match goal with h : [Δ1 |-[al] _ ≅ y : _] |- _ => rename h into ly end.
      match goal with h : [Δ2 |-[al] y' ≅ _ : _] |- _ => rename h into ry end.
      pose proof (hX, stab_tm HΓ1 hP) as pl.
      pose proof (stab_tm HΓ2 hP', hY) as pr.
      pose proof (termIdCongAlg_prem0 _ _ _ _ _ _ _ pl) as plA.
      pose proof (termIdCongAlg_prem0 _ _ _ _ _ _ _ pr) as prA.
      pose proof (sound_tm (fst plA) (snd plA) lA) as slA.
      pose proof (sound_tm (fst prA) (snd prA) rA) as srA.
      pose proof (termIdCongAlg_prem1 _ _ _ _ _ _ _ slA pl) as plx.
      pose proof (termIdCongAlg_prem1 _ _ _ _ _ _ _ srA pr) as prx.
      pose proof (sound_tm (fst plx) (snd plx) lx) as slx.
      pose proof (sound_tm (fst prx) (snd prx) rx) as srx.
      pose proof (termIdCongAlg_prem2 _ _ _ _ _ _ _ slA slx pl) as ply.
      pose proof (termIdCongAlg_prem2 _ _ _ _ _ _ _ srA srx pr) as pry.
      pose proof (TypeSym (convUniv slA)) as eA1'.
      pose proof (stab_tyconv HΓ2 (convUniv dA)) as eA2'.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termIdCongAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plA)|exact (snd prA)|exact lA|exact rA].
        all: eapply TypeRefl; now econstructor.
      + eapply (ihx Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1'|exact eA2'|exact (fst plx)|exact (snd prx)|exact lx|exact rx].
      + eapply (ihy Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1'|exact eA2'|exact (fst ply)|exact (snd pry)|exact ly|exact ry].
    (* termIdReflCong *)
    - intros * _ Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_id_l in eA1 as (?&?&?&[-> _ _ _]); [|exact iA1].
      apply conv_id_l in eA2 as (?&?&?&[-> _ _ _]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      eapply termIdReflCong.
    (* termSigWCongAlg *)
    - intros * qA [ihA dA] qB [ihB dB] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ A : U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _ : U] |- _ => rename h into rA end.
      match goal with h : [_ |-[al] _ ≅ B : U] |- _ => rename h into lB end.
      match goal with h : [_ |-[al] B' ≅ _ : U] |- _ => rename h into rB end.
      pose proof (hX, stab_tm HΓ1 hP) as pl.
      pose proof (stab_tm HΓ2 hP', hY) as pr.
      pose proof (termSigWCongAlg_prem0 _ _ _ _ _ pl) as plA.
      pose proof (termSigWCongAlg_prem0 _ _ _ _ _ pr) as prA.
      pose proof (sound_tm (fst plA) (snd plA) lA) as slA.
      pose proof (sound_tm (fst prA) (snd prA) rA) as srA.
      pose proof (termSigWCongAlg_prem1 _ _ _ _ _ slA pl) as plB.
      pose proof (termSigWCongAlg_prem1 _ _ _ _ _ srA pr) as prB.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termSigWCongAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plA)|exact (snd prA)|exact lA|exact rA].
        all: eapply TypeRefl; now econstructor.
      + eapply ihB; [| | | |exact (fst plB)|exact (snd prB)|exact lB|exact rB].
        * eapply conv_ccons; [exact HΓ1|]. eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), convUniv, slA.
        * eapply conv_ccons; [exact HΓ2|]. now eapply convUniv.
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ1|]; econstructor; exact (fst plA).
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ2|]; econstructor; exact (fst prA).
    (* termPairWCongAlg *)
    - intros * qa [iha da] qb [ihb db] [hp hp'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      pose proof (wfTermConv (stab_tm HΓ1 hp) eA1) as hp1.
      pose proof (wfTermConv (stab_tm HΓ2 hp') eA2) as hp2.
      apply conv_sigW_l in eA1 as (A1'&B1'&[-> eA1 eB1]); [|exact iA1].
      apply conv_sigW_l in eA2 as (A2'&B2'&[-> eA2 eB2]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ a : _] |- _ => rename h into la end.
      match goal with h : [Δ2 |-[al] a' ≅ _ : _] |- _ => rename h into ra end.
      match goal with h : [Δ1 |-[al] _ ≅ b : _] |- _ => rename h into lb end.
      match goal with h : [Δ2 |-[al] b' ≅ _ : _] |- _ => rename h into rb end.
      pose proof (hX, hp1) as pl.
      pose proof (hp2, hY) as pr.
      premof @termPairWCongAlg_prem0 pl pla; premof @termPairWCongAlg_prem0 pr pra.
      pose proof (sound_tm (fst pla) (snd pla) la) as sla.
      pose proof (sound_tm (fst pra) (snd pra) ra) as sra.
      premof @termPairWCongAlg_prem1 pl plb; premof @termPairWCongAlg_prem1 pr prb.
      eapply termPairWCongAlg.
      + eapply (iha Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1|exact eA2|exact (fst pla)|exact (snd pra)|exact la|exact ra].
      + eapply (ihb Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plb)|exact (snd prb)|exact lb|exact rb].
        * eapply typing_subst1; [|exact eB1].
          eapply TermConv; [eapply TermSym; exact sla|]. now eapply TypeSym.
        * eapply typing_subst1; [|exact eB2].
          exact (stab_tmconv HΓ2 da).
    (* termListCongAlg *)
    - intros * qA [ihA dA] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ A : U] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _ : U] |- _ => rename h into rA end.
      pose proof (termListCongAlg_prem0 _ _ _ (hX, stab_tm HΓ1 hP)) as plA.
      pose proof (termListCongAlg_prem0 _ _ _ (stab_tm HΓ2 hP', hY)) as prA.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termListCongAlg.
      eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      all: eapply TypeRefl; now econstructor.
    (* termNilCongAlg *)
    - intros * _ Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_list_l in eA1 as (?&[-> _]); [|exact iA1].
      apply conv_list_l in eA2 as (?&[-> _]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      eapply termNilCongAlg.
    (* termConsCongAlg *)
    - intros * qh [ihh dh] qt [iht dt] [hc hc'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      pose proof (wfTermConv (stab_tm HΓ1 hc) eA1) as hc1.
      pose proof (wfTermConv (stab_tm HΓ2 hc') eA2) as hc2.
      apply conv_list_l in eA1 as (A1'&[-> eA1]); [|exact iA1].
      apply conv_list_l in eA2 as (A2'&[-> eA2]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ hd : _] |- _ => rename h into lh end.
      match goal with h : [Δ2 |-[al] hd' ≅ _ : _] |- _ => rename h into rh end.
      match goal with h : [Δ1 |-[al] _ ≅ tl : _] |- _ => rename h into lt end.
      match goal with h : [Δ2 |-[al] tl' ≅ _ : _] |- _ => rename h into rt end.
      pose proof (hX, hc1) as pl.
      pose proof (hc2, hY) as pr.
      premof @termConsCongAlg_prem0 pl plh; premof @termConsCongAlg_prem0 pr prh.
      pose proof (sound_tm (fst plh) (snd plh) lh) as slh.
      pose proof (sound_tm (fst prh) (snd prh) rh) as srh.
      premof @termConsCongAlg_prem1 pl plt; premof @termConsCongAlg_prem1 pr prt.
      eapply termConsCongAlg.
      + eapply (ihh Δ1 Δ2); [exact HΓ1|exact HΓ2|exact eA1|exact eA2|exact (fst plh)|exact (snd prh)|exact lh|exact rh].
      + eapply (iht Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst plt)|exact (snd prt)|exact lt|exact rt].
        * now eapply TypeListCong.
        * now eapply TypeListCong.
    (* termNeuConvAlg *)
    - intros * qmn [ihmn dmn] hP [hm hn] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ~ m ▹ _] |- _ => rename h into lmn end.
      match goal with h : [Δ2 |-[al] n ~ _ ▹ _] |- _ => rename h into rmn end.
      eapply termNeuConvAlg; [|eassumption].
      eapply ihmn; [exact HΓ1|exact HΓ2| | |exact lmn|exact rmn].
      + eexists; exact hX.
      + eexists; exact hY.
    (* termPrfCongAlg *)
    - intros * qP [ihP dP] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_univ_l in eA1 as ->; [|exact iA1].
      apply conv_univ_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ P : tProp] |- _ => rename h into lP end.
      match goal with h : [Δ2 |-[al] P' ≅ _ : tProp] |- _ => rename h into rP end.
      pose proof (termPrfCongAlg_prem0 _ _ _ (hX, stab_tm HΓ1 hP)) as pl.
      pose proof (termPrfCongAlg_prem0 _ _ _ (stab_tm HΓ2 hP', hY)) as pr.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termPrfCongAlg.
      eapply (ihP Δ1 Δ2); [exact HΓ1|exact HΓ2| | |exact (fst pl)|exact (snd pr)|exact lP|exact rP].
      all: eapply TypeRefl; now econstructor.
    (* termPallCongAlg *)
    - intros * qA [ihA dA] qB [ihB dB] [hP hP'] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [_ _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ _ iA2].
      apply conv_prop_l in eA1 as ->; [|exact iA1].
      apply conv_prop_l in eA2 as ->; [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : [Δ1 |-[al] _ ≅ A] |- _ => rename h into lA end.
      match goal with h : [Δ2 |-[al] A' ≅ _] |- _ => rename h into rA end.
      match goal with h : [_ |-[al] _ ≅ B : tProp] |- _ => rename h into lB end.
      match goal with h : [_ |-[al] B' ≅ _ : tProp] |- _ => rename h into rB end.
      pose proof (hX, stab_tm HΓ1 hP) as pl.
      pose proof (stab_tm HΓ2 hP', hY) as pr.
      pose proof (termPallCongAlg_prem0 _ _ _ _ _ pl) as plA.
      pose proof (termPallCongAlg_prem0 _ _ _ _ _ pr) as prA.
      pose proof (sound_ty (fst plA) (snd plA) lA) as slA.
      pose proof (sound_ty (fst prA) (snd prA) rA) as srA.
      pose proof (termPallCongAlg_prem1 _ _ _ _ _ slA pl) as plB.
      pose proof (termPallCongAlg_prem1 _ _ _ _ _ srA pr) as prB.
      pose proof (ctx_wf_r HΓ1) as wΔ1; pose proof (ctx_wf_r HΓ2) as wΔ2.
      eapply termPallCongAlg.
      + eapply (ihA Δ1 Δ2); [exact HΓ1|exact HΓ2|exact (fst plA)|exact (snd prA)|exact lA|exact rA].
      + eapply ihB; [| | | |exact (fst plB)|exact (snd prB)|exact lB|exact rB].
        * eapply conv_ccons; [exact HΓ1|]. eapply TypeSym, (stab_tyconv (ctx_sym HΓ1)), slA.
        * eapply conv_ccons; [exact HΓ2|exact dA].
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ1|exact (fst plA)].
        * eapply TypeRefl; econstructor; econstructor; [exact wΔ2|exact (fst prA)].
    (* termPrfIrrAlg *)
    - intros * wt wu ft IHt fu IHu [ht hu] Δ1 Δ2 A1 A2 X Y HΓ1 HΓ2 eA1 eA2 hX hY l r.
      pose proof (tmred_whnf _ _ _ _ l) as [wX _ iA1].
      pose proof (tmred_whnf _ _ _ _ r) as [_ wY iA2].
      apply conv_prf_l in eA1 as (P1&[-> _]); [|exact iA1].
      apply conv_prf_l in eA2 as (P2&[-> _]); [|exact iA2].
      tr_inv0 l. tr_inv0 r.
      match goal with h : whne X -> [Δ1 |-[al] X ~ X ▹ _] |- _ => rename h into fX end.
      match goal with h : whne Y -> [Δ2 |-[al] Y ~ Y ▹ _] |- _ => rename h into fY end.
      assert (well_typed (ta := de) Δ2 Y) as wtY by (eexists; exact hY).
      assert (∑ U', whne Y -> [Δ1 |-[al] Y ~ Y ▹ U']) as [U' fY'].
      { eapply whnf_can_whne in wY as [hc|hn].
        - exists Y; intros hn; exfalso; now eapply can_whne_exclusive.
        - destruct (ne_ctx (fY hn) (ctx_tr HΓ1 HΓ2) wtY wtY) as [U' h].
          exists U'; intros _; exact h. }
      eapply termPrfIrrAlg; [exact wX|exact wY|exact fX|exact fY'].
  Qed.

End Transitivity.

(** The usual (one-sided) statement, as used by the conversion instances: the first derivation
  is the bundled one, the second lives in a convertible context.  It follows from [algo_conv_tr3]
  with the left derivation given by left reflexivity. *)
Section TransitivityUsual.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := forall Δ C,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[de] B] × [Δ |-[de] C] ->
    [Δ |-[al] B ≅ C] ->
    [Γ |-[al] A ≅ C].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ C,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[de] B] × [Δ |-[de] C] ->
    [Δ |-[al] B ≅h C] ->
    [Γ |-[al] A ≅h C].
  Let PNeEq (Γ : context) (A t u : term) := forall Δ v A',
    [|-[de] Γ ≅ Δ] ->
    well_typed (ta := de) Δ u × well_typed (ta := de) Δ v ->
    [Δ |-[al] u ~ v ▹ A'] ->
    [Γ |-[al] t ~ v ▹ A] × [Γ |-[de] A ≅ A'].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Δ A' v,
    [|-[de] Γ ≅ Δ] ->
    well_typed (ta := de) Δ u × well_typed (ta := de) Δ v ->
    [Δ |-[al] u ~h v ▹ A'] ->
    [Γ |-[al] t ~h v ▹ A] × [Γ |-[de] A ≅ A'].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ A' v,
    [|-[de] Γ ≅ Δ] ->
    [Γ |-[de] A' ≅ A] ->
    [Δ |-[de] u : A'] × [Δ |-[de] v : A'] ->
    [Δ |-[al] u ≅ v : A'] ->
    [Γ |-[al] t ≅ v : A].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ A' v,
    [|-[de] Γ ≅ Δ] ->
    [Γ |-[de] A' ≅ A] ->
    [Δ |-[de] u : A'] × [Δ |-[de] v : A'] ->
    [Δ |-[al] u ≅h v : A'] ->
    [Γ |-[al] t ≅h v : A].

  Theorem algo_conv_trans :
    BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    pose proof algo_conv_tr3 as (h3ty & h3tyr & h3ne & h3ner & h3tm & h3tmr).
    pose proof algo_conv_lrefl as (hlty & hltyr & hlne & hlner & hltm & hltmr).
    split; [|split; [|split; [|split; [|split]]]].
    - intros Γ A B hq Δ C HΓ [_ hC] r.
      pose proof hq as [wΓ hA _ q].
      exact (h3ty Γ A B hq Γ Δ A C (ctx_refl _ wΓ) HΓ hA hC (hlty _ _ _ q) r).
    - intros Γ A B hq Δ C HΓ [_ hC] r.
      pose proof hq as [wΓ hA _ _ _ q].
      exact (h3tyr Γ A B hq Γ Δ A C (ctx_refl _ wΓ) HΓ hA hC (hltyr _ _ _ q) r).
    - intros Γ A t0 u0 hq Δ v A' HΓ [wu wv] r.
      pose proof hq as [wΓ wt wu0 q].
      split.
      + exact (h3ne Γ A t0 u0 hq t0 v Γ Δ A A' (ctx_refl _ wΓ) HΓ wt wv (hlne _ _ _ _ q) r).
      + eapply ne_ty_r; [exact (sound_ne wt wu0 q)|].
        exact (stab_tm (ctx_sym HΓ) (ne_tm_l (sound_ne wu wv r))).
    - intros Γ A t0 u0 hq Δ A' v HΓ [wu wv] r.
      pose proof hq as [wΓ wt wu0 q].
      split.
      + eapply ne_tr3_red; [exact (h3ner Γ A t0 u0 hq)|exact (ctx_refl _ wΓ)|exact HΓ|exact wt|exact wv
          |exact (hlner _ _ _ _ q)|exact r].
      + eapply ne_ty_r; [exact (sound_neh wt wu0 q)|].
        exact (stab_tm (ctx_sym HΓ) (ne_tm_l (sound_neh wu wv r))).
    - intros Γ A t0 u0 hq Δ A' v HΓ eA [_ hv] r.
      pose proof hq as [wΓ hA ht _ q].
      exact (h3tm Γ A t0 u0 hq Γ Δ A A' t0 v (ctx_refl _ wΓ) HΓ (TypeRefl hA)
        (stab_tyconv HΓ (TypeSym eA)) ht hv (hltm _ _ _ _ q) r).
    - intros Γ A t0 u0 hq Δ A' v HΓ eA [_ hv] r.
      pose proof hq as [wΓ hA _ ht _ _ _ q].
      exact (h3tmr Γ A t0 u0 hq Γ Δ A A' t0 v (ctx_refl _ wΓ) HΓ (TypeRefl hA)
        (stab_tyconv HΓ (TypeSym eA)) ht hv (hltmr _ _ _ _ q) r).
  Qed.

End TransitivityUsual.
