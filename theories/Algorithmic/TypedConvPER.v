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

Section Transitivity.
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

  (** The right-hand judgment comes with its pre-condition (both sides well-typed): with
    definitional proof irrelevance, the right-hand term of a proof comparison is unrelated to the
    left-hand one, and its neutral self-conversion has to be moved to the left-hand context, which
    needs it to be well-typed. *)
  Ltac sndal :=
    refold;
    match goal with
    | |- [?Γ |-[de] ?A ≅ ?B] =>
      match goal with H : [Γ |-[al] A ≅ B] |- _ =>
        let H' := fresh "Hs" in pose proof H as H'; eapply algo_conv_sound in H'; [exact H'|..]; tea end
    | |- [?Γ |-[de] ?t ≅ ?u : ?A] =>
      match goal with H : [Γ |-[al] t ≅ u : A] |- _ =>
        let H' := fresh "Hs" in pose proof H as H'; eapply algo_conv_sound in H'; [exact H'|..]; tea end
    | |- [?Γ |-[de] ?m ~ ?n : ?A] =>
      match goal with H : [Γ |-[al] m ~h n ▹ A] |- _ =>
        let H' := fresh "Hs" in pose proof H as H'; eapply algo_conv_sound in H'; [exact H'|..]; tea end
    end.

  Ltac sndpre h :=
    refold;
    let hc := fresh "Hc" in pose proof h as hc; destruct hc;
    match type of h with
    | [?Γ |-[de] ?X] × [_ |-[de] ?Y] => assert ([Γ |-[de] X ≅ Y]) by sndal
    | [?Γ |-[de] ?x : ?A] × [_ |-[de] ?y : _] => assert ([Γ |-[de] x ≅ y : A]) by sndal
    | @well_typed _ _ ?Γ ?m × @well_typed _ _ _ ?n =>
      match goal with H : [Γ |-[al] m ~h n ▹ ?T] |- _ => assert ([Γ |-[de] m ~ n : T]) by sndal end
    end.

  Ltac premof L h H := pose proof h as H; eapply L in H; tea.

  Theorem algo_conv_trans :
  BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction.
    - intros ? ? ? ? B' ? ? Hconv IH ? ? ? * ? Hpre Hconv'.
      inversion Hconv' ; subst ; clear Hconv'.
      assert (A'0 = B') as ->.
      {
        eapply whred_det ; tea.
        - eapply algo_conv_wh in H5 as [] ; gen_typing.
        - eapply algo_conv_wh in Hconv as [] ; gen_typing.
      }
      econstructor ; tea.
      eapply IH ; tea.
      now eapply typeConvRed_prem2.
    - intros * ? [IHA ] ? IHB ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv.
      2:{
        apply algo_conv_wh in H5 as [e _].
        now inversion e.
        }
        premof @typePiCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
        premof @typePiCongAlg_prem1 Hpre Hpre1.
        econstructor.
        + eapply IHA ; tea.
        + eapply IHB ; tea.
          now econstructor.
    - intros * [_] * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv.
      2:{ apply algo_conv_wh in H2 as [e _]. now inversion e. }
      now constructor.
    - intros * [_] * ? Hpre Hconv.
      inversion Hconv ; subst ; refold.
      1: now constructor.
      eapply algo_conv_wh in H2 as [e _].
      now inversion e.
    - intros * [_] * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv.
      2:{ apply algo_conv_wh in H2 as [e _]. now inversion e. }
      now constructor.
    - intros * ? [IHA ] ? IHB ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv.
      2:{
        apply algo_conv_wh in H5 as [e _].
        now inversion e.
        }
        premof @typeSigCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
        premof @typeSigCongAlg_prem1 Hpre Hpre1.
        econstructor.
        + eapply IHA ; tea.
        + eapply IHB ; tea.
          now econstructor.
    - intros * ? [ihA] ? [ihx] ? [ihy] ??? * ? Hpre hconv.
      inversion hconv; subst; clear hconv; refold.
      2: apply algo_conv_wh in H6 as [e _]; now inversion e.
      premof @typeIdCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @typeIdCongAlg_prem1 Hpre Hpre1. sndpre Hpre1.
      premof @typeIdCongAlg_prem2 Hpre Hpre2.
      econstructor.
      + now eapply ihA.
      + eapply ihx; tea; now symmetry.
      + eapply ihy; tea; now symmetry.
    - intros * ? [IHA ] ? IHB ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv.
      2:{
        apply algo_conv_wh in H5 as [e _].
        now inversion e.
        }
        premof @typeSigWCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
        premof @typeSigWCongAlg_prem1 Hpre Hpre1.
        econstructor.
        + eapply IHA ; tea.
        + eapply IHB ; tea.
          now econstructor.
    - intros * ? [IHA] ? Δ C HΔ Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      premof @typeListCongAlg_prem0 Hpre Hpre0.
      econstructor.
      now eapply IHA.
    - intros * ?? ? IH ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [apply algo_conv_wh in H1 as [_ e] ; now inversion e].
      premof @typeNeuConvAlg_prem2 Hpre Hpre0.
      econstructor ; tea ; now eapply IH.
    - intros * _ * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      eapply typePropConvAlg.
    - intros * ? [ihP _] _ * HΔ Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      eapply typePrfCongAlg.
      premof @typePrfCongAlg_prem0 Hpre Hpre0.
      eapply ihP; [exact HΔ| |exact Hpre0|eassumption].
      eapply TypeRefl, wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * Hin [_] * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      split.
      + now econstructor.
      + eapply in_ctx_conv_l in Hin as [? [Hin ]]; tea.
        eapply in_ctx_inj in Hin.
        2: clear Hin ; tea.
        now subst.
    - intros * ? IHm ? IHt ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      premof @neuAppCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @neuAppCongAlg_prem1 Hpre Hpre1.
      match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => eapply IHm in H as [? []%prod_ty_inj] end; tea.
      split.
      + econstructor ; tea.
        now eapply IHt.
      + eapply typing_subst1 ; tea.
        econstructor.
        1: now eapply IHt.
        now symmetry.
    - intros * ? IHn ? IHP ? IHz ? IHs ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      premof @neuNatElimCong_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @neuNatElimCong_prem1 Hpre Hpre1. sndpre Hpre1.
      premof @neuNatElimCong_prem2 Hpre Hpre2. sndpre Hpre2.
      premof @neuNatElimCong_prem3 Hpre Hpre3.
      match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => eapply IHn in H as [? _] end; tea.
      split.
      + econstructor ; tea.
        * eapply IHP ; tea.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
        * eapply IHz ; tea.
          symmetry.
          eapply typing_subst1.
          2: eapply IHP.
          do 2 econstructor.
          boundary.
        * eapply IHs ; tea.
          symmetry.
          destruct IHP.
          eapply elimSuccHypTy_conv ; tea.
          all: now boundary.
      + eapply typing_subst1 ; tea.
        1: now eapply conv_neu_sound.
        eapply IHP.
    - intros * ? IHe ? IHP ? ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      premof @neuEmptyElimCong_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @neuEmptyElimCong_prem1 Hpre Hpre1.
      match goal with H : [_ |-[al] _ ~h _ ▹ _] |- _ => eapply IHe in H as [? _] end; tea.
      split.
      + econstructor ; tea.
        eapply IHP ; tea.
        econstructor ; tea.
        do 2 econstructor.
        boundary.
      + eapply typing_subst1 ; tea.
        1: now eapply conv_neu_sound.
        eapply IHP.
    - intros * ? [ih ?] [] * ? Hpre hconv.
      inversion hconv; subst; clear hconv; refold.
      premof @neuFstCongAlg_prem0 Hpre Hpre0.
      edestruct ih as [? []%sig_ty_inj]; tea.
      split; [now econstructor|now symmetry].
    - intros * ? [ih ?] [] * ? Hpre hconv.
      inversion hconv; subst; clear hconv; refold.
      premof @neuSndCongAlg_prem0 Hpre Hpre0.
      edestruct ih as [? []%sig_ty_inj]; tea.
      split; [now econstructor|].
      eapply typing_subst1; tea.
      econstructor.
      now eapply conv_neu_sound.
    - intros * hconve [ihe ?] ? [ihP] ? [ihhr] [hm hn] * ? Hpre hconv.
      inversion hconv; subst; clear hconv; refold.
      premof @neuIdElimCong_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @neuIdElimCong_prem1 Hpre Hpre1. sndpre Hpre1.
      premof @neuIdElimCong_prem2 Hpre Hpre2.
      edestruct ihe as [? []%id_ty_inj]; tea.
      eapply algo_conv_sound in hconve as []%conv_neu_typing_unique.
      2: edestruct hm as [? [? [[-> ]]]%termGen'] ; now eexists.
      2: edestruct hn as [? [? [[-> ]]]%termGen'] ; now eexists.
      epose proof (idElimConv hm hn) as (?&?&?&[]) ; tea.
      1: eapply TypeRefl ; refold ; boundary.
      now econstructor.
      split.
      + econstructor; tea; eauto.
        * eapply ihP; tea; symmetry.
          eapply idElimMotiveCtxConv ; tea ; eapply idElimMotiveCtx.
        * eapply ihhr; tea; symmetry.
          eapply typing_subst2; tea.
          1: boundary.
          cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
          now econstructor.
      + eapply typing_subst2; tea.
        1: boundary.
        cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
        econstructor; tea.
        symmetry.
        now econstructor.
    - intros * ? [ih hnn] ? [ihC hC] ? [ihu hu] [hm hn] * HΔ Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      premof @neuProdRecCong_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @neuProdRecCong_prem1 Hpre Hpre1. sndpre Hpre1.
      premof @neuProdRecCong_prem2 Hpre Hpre2.
      match goal with H : [_ |-[al] n' ~h _ ▹ _] |- _ => eapply ih in H as [hn'' eΣ]; [|tea|tea] end.
      match type of eΣ with [_ |-[de] _ ≅ tSigW _ ?X ?Y] => rename X into A1; rename Y into B1 end.
      pose proof eΣ as [eA eB]%sigW_ty_inj.
      assert [Γ,, tSigW gr A B |-[de] C] by boundary.
      assert [|-[de] Γ,, tSigW gr A B] by boundary.
      assert [Γ |-[de] tSigW gr A B] as [HA HB]%dup by boundary.
      eapply sigW_ty_inv in HB as [HA' HB].
      assert [Γ |-[de] A1] by boundary.
      assert [Γ,, A |-[de] B1] by boundary.
      assert [|-[de] Γ,, A1 ≅ Γ,, A] by (eapply conv_ccons; [eapply ctx_refl; boundary| now eapply TypeSym]).
      assert [Γ,, A1 |-[de] B1] by (eapply stability; tea).
      split.
      + eapply (neuProdRecCong (A := A) (B := B)); tea.
        * eapply ihC; [|exact Hpre1|eassumption].
          now eapply conv_ccons.
        * eapply ihu; [| |exact Hpre2|eassumption].
          1: eapply conv_ccons; [eapply conv_ccons|]; tea.
          eapply TypeSym, prodRecMotive_conv_annot; tea.
      + eapply typing_subst1; tea.
        now eapply conv_neu_sound.
    - intros * ? [ih hnn] ? [ihP hP] ? [ihhn hhn] ? [ihhc hhc] [hm hm'] * HΔ Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      destruct (listElim_neu_annot Γ A A' A'' P P' hn hn' hc hc' n n' hnn (hm, hm'))
        as [eA'' eAA' HA HP HP' Hhn Hhn' Hhc Hhc'].
      premof @neuListElimCong_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @neuListElimCong_prem1 Hpre Hpre1. sndpre Hpre1.
      premof @neuListElimCong_prem2 Hpre Hpre2. sndpre Hpre2.
      premof @neuListElimCong_prem3 Hpre Hpre3.
      match goal with H : [_ |-[al] n' ~h _ ▹ _] |- _ => eapply ih in H as [hn'' eL]; [|tea|tea] end.
      assert [Γ |-[de] tList A ≅ tList A'] by now constructor.
      assert [|-[de] Γ,, tList A ≅ Δ,, tList A'] by now eapply conv_ccons.
      assert [Γ |-[de] n ≅ n' : tList A] by (eapply TermConv; [now eapply conv_neu_sound|]; now constructor).
      assert [Γ |-[de] P'[(tNil A')..] ≅ P[(tNil A)..]].
      {
        eapply TypeSym, typing_subst1; [|exact hP].
        eapply TermNilCong; tea. now eapply TypeRefl.
      }
      assert [Γ |-[de] elimConsHypTy gp gq gr A' P' ≅ elimConsHypTy gp gq gr A P]
        by (eapply TypeSym; now eapply elimConsHypTy_conv).
      split.
      + eapply (neuListElimCong (A'' := A'')); tea.
        * eapply ihP; [| |eassumption]; tea.
        * eapply ihhn; [..|eassumption]; tea.
        * eapply ihhc; [..|eassumption]; tea.
      + now eapply typing_subst1.
    - intros * ? [ihA hA] _ * HΔ Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      premof @neuPAbsurdCongAlg_prem0 Hpre Hpre0.
      split; [|exact hA].
      eapply neuPAbsurdCongAlg.
      now eapply ihA.
    - intros * ? IH ? ? ? ? ? * ? Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      edestruct IH as [[? HconvA] ?] ; tea.
      split.
      1: now econstructor.
      etransitivity ; [|etransitivity].
      1: symmetry.
      1,3: eapply RedConvTyC, subject_reduction_type ; tea ; boundary.
      eassumption.
    - intros * ? ? Hu Ht' IHt ? ? ? * ? HconvA Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      eapply whred_det in Hu ; tea.
      2,3: now eapply algo_conv_wh in H6 as [], Ht' as [].
      subst.
      premof @termConvRed_prem3 Hpre Hpre0.
      econstructor ; tea.
      eapply IHt ; tea.
      etransitivity ; [|etransitivity].
      1: symmetry.
      1,3: eapply RedConvTyC, subject_reduction_type ; tea ; boundary.
      eassumption.
    - intros * ? [IHA HpostA] ? IHB [] ? A'' ? HΓ Hconvty Hpre Hconv.
      replace A'' with U in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_univ_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      2: now inversion H1.
      premof @termPiCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termPiCongAlg_prem1 Hpre Hpre1.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      4: eassumption.
      3: exact Hpre1.
      + econstructor ; tea. now econstructor.
      + do 3 econstructor.
        * now symmetry in HΓ ; boundary.
        * econstructor.
          boundary.
    - intros * [_] ? A' ? ? Hconvty Hpre Hconv.
      replace A' with U in *.
        2:{
          eapply algo_conv_wh in Hconv as [].
          symmetry.
          eapply red_whnf.
          2: gen_typing.
          now eapply red_compl_univ_r, redty_red in Hconvty.
        }
      inversion Hconv ; subst ; clear Hconv ; refold.
      + now econstructor.
      + inversion H0.
    - intros * [_] ? A' ? ? Hconvty Hpre Hconv.
      replace A' with tNat in *.
        2:{
          eapply algo_conv_wh in Hconv as [].
          symmetry.
          eapply red_whnf.
          2: gen_typing.
          now eapply red_compl_nat_r, redty_red in Hconvty.
        }
      inversion Hconv ; subst ; clear Hconv ; refold.
      2: now inversion H0.
      now econstructor.
    - intros * ? IHt [] ? A' ? ? Hconvty Hpre Hconv.
      replace A' with tNat in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_nat_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      2: now inversion H1.
      premof @termSuccCongAlg_prem0 Hpre Hpre0.
      now econstructor.
    - intros * [] ? A' ? ? Hconvty Hpre Hconv.
      replace A' with U in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_univ_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      2: now inversion H0.
      now econstructor.
    - intros * ? ? ? IH [] * ? h Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try match goal with H : isPosType _ |- _ => destruct H end.
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      pose proof (prod_ty_inj_grade _ _ _ _ _ h); subst.
      eapply prod_ty_inj in h as [].
      premof @termFunConvAlg_prem2 Hpre Hpre0.
      econstructor ; tea.
      eapply IH ; tea.
      now econstructor.
    - intros * ? [IHA HpostA] ? IHB [] ? A'' ? HΓ Hconvty Hpre Hconv.
      replace A'' with U in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_univ_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      2: inversion H1.
      premof @termSigCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termSigCongAlg_prem1 Hpre Hpre1.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      4: eassumption.
      3: exact Hpre1.
      + econstructor ; tea. now econstructor.
      + do 3 econstructor.
        * now symmetry in HΓ ; boundary.
        * econstructor.
          boundary.
    - intros * ? ? ? [ihFst] ? ihSnd [] * ? h Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try match goal with H : isPosType _ |- _ => destruct H end.
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      pose proof (sig_ty_inj_grade _ _ _ _ _ h); subst.
      eapply sig_ty_inj in h as [].
      premof @termPairConvAlg_prem2 Hpre Hpre0. sndpre Hpre0.
      premof @termPairConvAlg_prem3 Hpre Hpre1.
      econstructor ; tea.
      1: eapply ihFst ; tea; now econstructor.
      eapply ihSnd; tea.
      eapply typing_subst1; tea.
      symmetry.
      now econstructor.
    - intros * ? [ihA] ? [ihx] ? [ihy] ??? * ? r%red_compl_univ_r Hpre hconv.
      inversion hconv; subst; clear hconv.
      all: try solve [unshelve epose proof (redty_whnf r _); try constructor; congruence].
      2: refold; apply algo_conv_wh in H4 as [? _]; inv_whne.
      premof @termIdCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termIdCongAlg_prem1 Hpre Hpre1. sndpre Hpre1.
      premof @termIdCongAlg_prem2 Hpre Hpre2.
      econstructor; tea.
      * eapply ihA; tea; do 2 econstructor; boundary.
      * eapply ihx; tea; econstructor; now symmetry.
      * eapply ihy; tea; econstructor; now symmetry.
    - intros * ??? * ? [? [? [? [r]]]]%red_compl_id_r Hpre hconv.
      inversion hconv; subst; clear hconv; refold.
      all: try solve [unshelve epose proof (redty_whnf r _); try constructor; congruence].
      all: try solve [refold; apply algo_conv_wh in H1 as [? _]; inv_whne].
      all: econstructor.
    - intros * ? [IHA HpostA] ? IHB [] ? A'' ? HΓ Hconvty Hpre Hconv.
      replace A'' with U in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_univ_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      2: inversion H1.
      premof @termSigWCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termSigWCongAlg_prem1 Hpre Hpre1.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      4: eassumption.
      3: exact Hpre1.
      + econstructor ; tea. now econstructor.
      + do 3 econstructor.
        * now symmetry in HΓ ; boundary.
        * econstructor.
          boundary.
    - intros * ? [iha ha] ? [ihb hb] [] * ? h Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      all: try match goal with H : isPosType _ |- _ => destruct H end.
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      pose proof (sigW_ty_inj_grade _ _ _ _ _ h); subst.
      eapply sigW_ty_inj in h as [eA2 eB2].
      assert [Γ |-[de] tSigW gr A B] as [? HB]%sigW_ty_inv by boundary.
      assert [Γ |-[de] a' : A] by boundary.
      premof @termPairWCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termPairWCongAlg_prem1 Hpre Hpre1.
      econstructor.
      1: eapply iha ; tea.
      eapply ihb; tea.
      eapply TypeTrans.
      + eapply typing_subst1; [|exact eB2].
        eapply TermRefl, wfTermConv; tea.
        now eapply TypeSym.
      + eapply typing_subst1; [now eapply TermSym|].
        now eapply TypeRefl.
    - intros * ? [IHA HpostA] [] ? A'' ? HΓ Hconvty Hpre Hconv.
      replace A'' with U in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_univ_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      premof @termListCongAlg_prem0 Hpre Hpre0.
      econstructor.
      now eapply IHA.
    - intros * [] * ? h Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      now econstructor.
    - intros * ? [ihh hh] ? [iht ht] [] * ? h Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      pose proof h as h'%list_ty_inj.
      premof @termConsCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termConsCongAlg_prem1 Hpre Hpre1.
      econstructor.
      + eapply ihh; tea.
      + eapply iht; tea.
    - intros * Hnconv IH ? ? ? ? * ? h Hpre Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [now inversion Hnconv].
      all: try solve [destruct H ;
          now unshelve eapply ty_conv_inj in h ; [now econstructor | now econstructor | cbn in *]].
      premof @termNeuConvAlg_prem0 Hpre Hpre0.
      econstructor ; tea.
      now eapply IH.
    - intros * ? [ihP hP] [] ? A'' ? HΓ Hconvty Hpre Hconv.
      replace A'' with U in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_univ_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      premof @termPrfCongAlg_prem0 Hpre Hpre0.
      eapply termPrfCongAlg.
      eapply ihP; [exact HΓ| |exact Hpre0|eassumption].
      eapply TypeRefl, wfTypeProp; now eapply boundary_ctx_conv_l.
    - intros * ? [ihA hA] ? [ihB hB] [] ? A'' ? HΓ Hconvty Hpre Hconv.
      replace A'' with tProp in *.
      2:{
        eapply algo_conv_wh in Hconv as [].
        symmetry.
        eapply red_whnf.
        2: gen_typing.
        now eapply red_compl_prop_r, redty_red in Hconvty.
      }
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try solve [match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ => apply algo_conv_wh in H as [e _]; inversion e end].
      premof @termPallCongAlg_prem0 Hpre Hpre0. sndpre Hpre0.
      premof @termPallCongAlg_prem1 Hpre Hpre1.
      eapply termPallCongAlg.
      1: now eapply ihA.
      eapply ihB; [| |exact Hpre1|eassumption].
      + econstructor; tea.
      + eapply TypeRefl, wfTypeProp.
        econstructor; [now eapply boundary_ctx_conv_l|boundary].
    - intros * wt wu ft IHt fu IHu _ * HΓ Hconvty Hpre Hconv.
      pose proof Hconv as [_ wv]%algo_conv_wh.
      assert (∑ V, whne v -> [Γ |-[al] v ~ v ▹ V]) as [V HV].
      {
        pose proof wv as wv'.
        eapply whnf_can_whne in wv' as [hc|hn].
        1: exists v; intros hn; exfalso; now eapply can_whne_exclusive.
        inversion Hconv ; subst ; refold.
        all: try solve [inversion hn].
        all: try match goal with H : isPosType _ |- _ => destruct H end.
        all: try solve [now unshelve eapply ty_conv_inj in Hconvty ; [econstructor | econstructor | cbn in *]].
        match goal with H : whne v -> [_ |-[al] v ~ v ▹ ?X] |- _ =>
          specialize (H hn) as Hv; assert [Δ |-[bn] v ~ v ▹ X] as Hb end.
        {
          destruct Hpre as [_ Hpv].
          econstructor ; tea.
          1: boundary.
          all: now eexists.
        }
        eapply algo_conv_sym in Hb as [V [HV _]].
        2: now symmetry.
        now exists V.
      }
      now eapply termPrfIrrAlg.
Qed.

End Transitivity.