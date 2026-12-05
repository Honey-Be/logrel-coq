(** * LogRel.Checkers.UntypedCompleteness: the inductive predicate implies the implementation answer positively. *)
From Stdlib Require Import Nat Lia Arith.
From Equations Require Import Equations.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties AlgorithmicTypingProperties UntypedConvSoundness.
From LogRel.Checkers Require Import Functions Views CtxAccessCorrectness ReductionCorrectness Soundness.
From PartialFun Require Import Monad PartialFun MonadExn.

Set Universe Polymorphism.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

(** Since we do not define a bundled induction principle for untyped conversion, we have to do
a bit more work here compared to the case of typed conversion and typing. *)

Section ConversionComplete.
  Context
    `{!TypingSubst de}
    `{!TypeConstructorsInj de}.

Let PEq (t u : term) :=
  (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> graph _uconv (tm_state,t,u) ok) ×
  (forall Γ A, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> graph _uconv (tm_state,t,u) ok).

Let PRedEq (t u : term) :=
  (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> graph _uconv (tm_red_state,t,u) ok) ×
  (forall Γ A,
    [Γ |-[de] t : A] × [Γ |-[de] u : A] -> graph _uconv (tm_red_state,t,u) ok).

Let PNeEq (t u : term) :=
  forall Γ, well_typed Γ t × well_typed Γ u ->
  graph _uconv (ne_state,t,u) ok.

Ltac split_tm :=
  split ;
  [ intros * [Hz%type_isType Hz'%type_isType] ;
    [solve [inversion Hz ; inv_whne | inversion Hz' ; inv_whne] | ..] ; now constructor
  |..].

Lemma uconv_complete :
  UAlgoConvInductionConcl PEq PRedEq PNeEq.
Proof.
  subst PEq PRedEq PNeEq.
  unfold UAlgoConvInductionConcl.
  apply UAlgoConvInduction.

  - intros * Ht Hu []%algo_uconv_wh [Hty Htm].
    split.
    all: intros * [Hconcl []]%dup.
    all: unfold graph.
    all: simp _uconv uconv_tm ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    all: repeat (match goal with |- orec_graph _ _ _ => patch_rec_ret ; econstructor end) ; cbn.
    1-2: now eapply wh_red_complete_whnf_ty ; eauto.
    2-3: now eapply wh_red_complete_whnf_tm ; eauto.
    * eapply typeConvRed_prem2 in Hconcl ; eauto.
      now eapply Hty.
    * eapply termConvRed_prem3 in Hconcl ; eauto.
      2: reflexivity.
      now eapply Htm.

  - split.
    all: intros.
    all: unfold graph.
    all: simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    all: econstructor.

  - intros * ? [IHA_ty IHA_tm] ? [IHB_ty IHB_tm].
    split.

    + intros ? [Hconcl]%dup.
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

      eapply typePiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
      econstructor ; [now eapply IHA_ty|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_ty as [Hpost0 _]; tea.
      eapply typePiCongAlg_prem1 in Hpost0 ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHB_ty|..].
      now constructor.

  + intros * [(?&[->]& _)%termGen' (?&[->]& _)%termGen'].
    unfold graph.
    simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

    assert ([Γ |-[ de ] tProd gr A B : U] × [Γ |-[ de ] tProd gr A' B' : U]) as
      [[Hpre0 []]%termPiCongAlg_prem0%dup]%dup.
    {
      split ; now econstructor.
    }

    econstructor ; [now eapply IHA_tm|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHA_tm as [_ Hpost0]; tea.
    eapply termPiCongAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHB_tm|..].
    now constructor.

  - split.
    all: intros.
    all: unfold graph.
    all: simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    all: now constructor.

  - split.
    all: intros.
    all: unfold graph.
    all: simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    all: now constructor.

  - intros * ? [_ IH_tm].
    split_tm.
    
    intros * [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.

    assert ([Γ |-[ de ] tSucc t : tNat] × [Γ |-[ de ] tSucc t' : tNat]) as ?%termSuccCongAlg_prem0.
    {
      split ; now econstructor.
    }

    patch_rec_ret ; econstructor ; [now eapply IH_tm|..].
    now constructor.

  - split.
    all: intros.
    all: unfold graph.
    all: simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    all: now constructor.

  - intros * ? [_ IH_tm].
    split_tm.

    intros * Hconcl.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.

    eapply LamCongUAlg_prem0 in Hconcl as (?&[]); tea.
    patch_rec_ret ; econstructor ; [now eapply IH_tm|..].
    now constructor.

  - intros * ? ? [_ IH_tm].
    split_tm.

    intros * [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; rewrite ?grade_eqb_refl ; cbn.
    unshelve erewrite whne_nf_view1 ; tea ; cbn.
    eapply LamNeUAlg_prem0 in Hconcl as (?&[]); tea.
    patch_rec_ret ; econstructor ; [now eapply IH_tm|..].
    now constructor.

  - intros * ? ? [_ IH_tm].
    split_tm.

    intros * [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; rewrite ?grade_eqb_refl ; cbn.
    unshelve erewrite whne_nf_view1 ; tea ; cbn.
    eapply NeLamUAlg_prem0 in Hconcl as (?&[]); tea.
    patch_rec_ret ; econstructor ; [now eapply IH_tm|..].
    now constructor.

  - intros * ? [IHA_ty IHA_tm] ? [IHB_ty IHB_tm].
    split.

    + intros ? [Hconcl]%dup.
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

      eapply typeSigCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
      econstructor ; [now eapply IHA_ty|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_ty as [Hpost0 _]; tea.
      eapply typeSigCongAlg_prem1 in Hpost0 ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHB_ty|..].
      now constructor.

    
    + intros * [(?&[->]& _)%termGen' (?&[->]& _)%termGen'].
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

      assert ([Γ |-[ de ] tSig gr A B : U] × [Γ |-[ de ] tSig gr A' B' : U]) as
        [[Hpre0 []]%termSigCongAlg_prem0%dup]%dup.
      {
        split ; now econstructor.
      }

      econstructor ; [now eapply IHA_tm|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_tm as [_ Hpost0]; tea.
      eapply termSigCongAlg_prem1 in Hpost0 ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHB_tm|..].
      now constructor.

  - intros * ? [_ IHp] ? [_ IHq].
    split_tm.
    intros * [Hconcl [[Hty]%dup]]%dup.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.

    eapply PairCongUAlg_prem0 in Hconcl as [Hpre0 []]%dup ; tea.
    econstructor ; [now eapply IHp|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHp as [_ Hpost0]; tea.
    eapply PairCongUAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHq|..].
    now constructor.

  - intros * ? ? [_ IHp] ? [_ IHq].
    split_tm.
    intros * [Hconcl [[Hty]%dup]]%dup.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    unshelve erewrite whne_nf_view1 ; tea ; cbn.
    eapply PairNeUAlg_prem0 in Hconcl as [Hpre0 []]%dup ; tea.
    econstructor ; [now eapply IHp|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHp as [_ Hpost0]; tea.
    eapply PairNeUAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHq|..].
    now constructor.

  - intros * ? ? [_ IHp] ? [_ IHq].
    split_tm.
    intros * [Hconcl [[Hty]%dup]]%dup.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    unshelve erewrite whne_nf_view1 ; tea ; cbn.
    eapply NePairUAlg_prem0 in Hconcl as [Hpre0 []]%dup ; tea.
    econstructor ; [now eapply IHp|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHp as [_ Hpost0]; tea.
    eapply NePairUAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHq|..].
    now constructor.

  - intros * ? [IHA_ty IHA_tm] ? [_ IHx] ? [_ IHy].
    split.
    
    + intros ? [Hconcl]%dup.
      unfold graph.
      simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
      eapply typeIdCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
      econstructor ; [now eapply IHA_ty|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_ty as [[Hpost0]%dup _]; tea.
      eapply typeIdCongAlg_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto. 
      econstructor ; [now eapply IHx|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHx as [_ Hpost1]; tea.
      eapply typeIdCongAlg_prem2 in Hpost1 as [Hpre2 []]%dup ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHy|..] ; cbn.
      now econstructor.
      
    + intros * [(?&[->]& _)%termGen' (?&[->]& _)%termGen'].
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

      assert ([Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U]) as
        [[Hpre0 []]%termIdCongAlg_prem0%dup]%dup.
      {
        split ; now econstructor.
      }

      econstructor ; [now eapply IHA_tm|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_tm as [_ [Hpost0]%dup]; tea.
      eapply termIdCongAlg_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto. 
      econstructor ; [now eapply IHx|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHx as [_ Hpost1]; tea.
      eapply termIdCongAlg_prem2 in Hpost1 as [Hpre2 []]%dup ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHy|..] ; cbn.
      now econstructor.

  - intros *.
    split_tm.
    intros.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    econstructor.
  
  - intros * ? [IHA_ty IHA_tm] ? [IHB_ty IHB_tm].
    split.

    + intros ? [Hconcl]%dup.
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

      eapply typeSigWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
      econstructor ; [now eapply IHA_ty|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_ty as [Hpost0 _]; tea.
      eapply typeSigWCongAlg_prem1 in Hpost0 ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHB_ty|..].
      now constructor.

    + intros * [(?&[->]& _)%termGen' (?&[->]& _)%termGen'].
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.

      assert ([Γ |-[ de ] tSigW gr A B : U] × [Γ |-[ de ] tSigW gr A' B' : U]) as
        [[Hpre0 []]%termSigWCongAlg_prem0%dup]%dup.
      {
        split ; now econstructor.
      }

      econstructor ; [now eapply IHA_tm|..] ; cbn.
      eapply implem_uconv_graph, uconv_sound_decl in IHA_tm as [_ Hpost0]; tea.
      eapply termSigWCongAlg_prem1 in Hpost0 ; eauto.
      patch_rec_ret ; econstructor ; [now eapply IHB_tm|..].
      now constructor.

  - intros * ? [_ IHa] ? [_ IHb].
    split_tm.
    intros * [Hconcl%PairWCongUAlg_retype]%dup.
    destruct Hconcl as [_ Hconcl].
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.

    eapply dup in Hconcl as [Hconcl [Hpre0 []]%termPairWCongAlg_prem0%dup].
    econstructor ; [now eapply IHa|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHa as [_ Hpost0]; tea.
    eapply termPairWCongAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHb|..].
    now constructor.

  - intros * ? [IHA_ty IHA_tm].
    split.

    + intros ? [Hconcl]%dup.
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.
      eapply typeListCongAlg_prem0 in Hconcl.
      patch_rec_ret ; econstructor ; [now eapply IHA_ty|..].
      now constructor.

    + intros * [(?&[->]& _)%termGen' (?&[->]& _)%termGen'].
      unfold graph.
      simp _uconv uconv_tm_red ; cbn ; rewrite ?grade_eqb_refl ; cbn.
      assert ([Γ |-[ de ] tList A : U] × [Γ |-[ de ] tList A' : U]) as Hpre0%termListCongAlg_prem0.
      { split ; now econstructor. }
      patch_rec_ret ; econstructor ; [now eapply IHA_tm|..].
      now constructor.

  - split_tm.
    intros.
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    econstructor.

  - intros * ? [_ IHhd] ? [_ IHtl].
    split_tm.
    intros * [Hconcl%ConsCongUAlg_retype]%dup.
    destruct Hconcl as [_ Hconcl].
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn ; rewrite ?grade_eqb_refl ; cbn.

    eapply dup in Hconcl as [Hconcl [Hpre0 []]%termConsCongAlg_prem0%dup].
    econstructor ; [now eapply IHhd|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHhd as [_ Hpost0]; tea.
    eapply termConsCongAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHtl|..].
    now constructor.

  - intros * []%algo_uconv_wh IH.
    split.

    + intros ? Hconcl.
      unfold graph.
      simp _uconv uconv_tm_red build_nf_view2 ; rewrite ?grade_eqb_refl ; cbn.
      repeat (unshelve erewrite ! whne_nf_view1 ; tea ; cbn).
      eapply typeNeuConvAlg_prem2 in Hconcl ; tea.
      patch_rec_ret ; econstructor ; [now eapply IH|..] ; cbn.
      now econstructor.

    + intros ? ? Hconcl.
      unfold graph.
      simp _uconv uconv_tm_red build_nf_view2 ; rewrite ?grade_eqb_refl ; cbn.
      repeat (unshelve erewrite ! whne_nf_view1 ; tea ; cbn).
      eapply termNeuConvAlg_prem0 in Hconcl ; tea.
      patch_rec_ret ; econstructor ; [now eapply IH|..] ; cbn.
      now econstructor.

  (** Stage J: propositions and proofs. *)
  - split.
    + intros.
      unfold graph.
      simp _uconv uconv_tm_red build_nf_view2 ; cbn.
      econstructor.
    + intros * [(?&[]&?)%termGen' _].

  - intros * ? [_ IHP].
    split.
    + intros ? [?%prf_ty_inv ?%prf_ty_inv].
      unfold graph.
      simp _uconv uconv_tm_red build_nf_view2 ; cbn.
      patch_rec_ret ; econstructor ; [now eapply IHP|..].
      now constructor.
    + intros * [(?&[? ?]&?)%termGen' (?&[? ?]&?)%termGen'].
      unfold graph.
      simp _uconv uconv_tm_red build_nf_view2 ; cbn.
      patch_rec_ret ; econstructor ; [now eapply IHP|..].
      now constructor.

  - intros * ? [IHA_ty _] ? [_ IHB_tm].
    split_tm.
    intros * [(?&[->]& _)%termGen' (?&[->]& _)%termGen'].
    unfold graph.
    simp _uconv uconv_tm_red build_nf_view2 ; cbn.
    assert ([Γ |-[ de ] tPall A B : tProp] × [Γ |-[ de ] tPall A' B' : tProp]) as
      [[Hpre0 []]%termPallCongAlg_prem0%dup]%dup.
    {
      split ; now eapply wfTermPall.
    }
    econstructor ; [now eapply IHA_ty|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHA_ty as [Hpost0 _]; tea.
    eapply termPallCongAlg_prem1 in Hpost0 ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHB_tm|..].
    now constructor.

  - intros * ht hu.
    split.
    + intros * [Hz%type_isType _].
      2: now eapply isPrfHead_whnf.
      destruct ht ; inversion Hz ; inv_whne.
    + intros.
      unfold graph.
      destruct ht, hu ; simp _uconv uconv_tm_red build_nf_view2 ; cbn.
      all: econstructor.

  - intros.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    rewrite ?Nat.eqb_refl ; cbn.
    now econstructor.

  - intros * ? IHm ? [_ IHt] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuAppCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    econstructor ; [now eapply IHm|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHm as [? Hpost0] ; tea.
    eapply AppCongUAlg_bridge in Hpost0 as (?&?&[? Hpre1]); eauto.
    eapply neuAppCongAlg_prem1 in Hpre1 as [Hpre1 []]%dup ; eauto. 
    patch_rec_ret ; econstructor ; [now eapply IHt|..] ; cbn.
    now constructor.

  - intros * ? IH ? [IHP] ? [_ IHz] ? [_ IHs] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuNatElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    econstructor ; [now eapply IH|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IH as [? Hpost0] ; tea.
    eapply NatElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
    eapply neuNatElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
    econstructor ; [now eapply IHP|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHP as [[Hpos1]%dup _].
    2: eassumption.
    eapply neuNatElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
    econstructor ; [now eapply IHz|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHz as [_ Hpos2] ; tea.
    eapply neuNatElimCong_prem3 in Hpos2 as [Hpre3 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHs|..] ; cbn.
    now constructor.
    
  - intros * ? IH ? [IHP] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuEmptyElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    econstructor ; [now eapply IH|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IH as [? Hpost0] ; tea.
    eapply EmptyElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
    eapply neuEmptyElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHP|..] ; cbn.
    now constructor.

  - intros * ? IH ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuFstCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IH|..] ; cbn.
    now constructor.

  - intros * ? IH ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuSndCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IH|..] ; cbn.
    now constructor.

  - intros * ? IH ? [IHP] ? [_ IHe] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuIdElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    econstructor ; [now eapply IH|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IH as [? Hpost0] ; tea.
    eapply IdElimCongUAlg_bridge in Hpost0 as (?&?&?&[? [Hpost0]%dup]); eauto.
    eapply neuIdElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
    econstructor ; [now eapply IHP|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHP as [[Hpos1]%dup _] ; tea.
    eapply neuIdElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHe|..] ; cbn.
    now constructor.

  - intros * ? IH ? [IHC] ? [_ IHu] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuProdRecCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    econstructor ; [now eapply IH|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IH as [? Hpost0] ; tea.
    eapply ProdRecCongUAlg_bridge in Hpost0 as (?&?&[? [Hpost0]%dup]); eauto.
    eapply neuProdRecCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
    econstructor ; [now eapply IHC|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHC as [[Hpos1]%dup _] ; tea.
    eapply neuProdRecCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHu|..] ; cbn.
    now constructor.

  - intros * ? IH ? [IHP] ? [_ IHhn] ? [_ IHhc] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn ; rewrite ?grade_eqb_refl ; cbn.
    eapply neuListElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    econstructor ; [now eapply IH|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IH as [? Hpost0] ; tea.
    eapply ListElimCongUAlg_bridge in Hpost0 as (?&[? [Hpost0]%dup]); eauto.
    eapply neuListElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
    econstructor ; [now eapply IHP|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHP as [[Hpos1]%dup _] ; tea.
    eapply neuListElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
    econstructor ; [now eapply IHhn|..] ; cbn.
    eapply implem_uconv_graph, uconv_sound_decl in IHhn as [_ Hpos2] ; tea.
    eapply neuListElimCong_prem3 in Hpos2 as [Hpre3 []]%dup ; eauto.
    patch_rec_ret ; econstructor ; [now eapply IHhc|..] ; cbn.
    now constructor.

  - intros * ? [IHA _] ? [Hconcl]%dup.
    unfold graph.
    simp _uconv uconv_ne ; cbn.
    eapply neuPAbsurdCongAlg_prem0 in Hconcl.
    patch_rec_ret ; econstructor ; [now eapply IHA|..].
    now constructor.

Qed.

End ConversionComplete.