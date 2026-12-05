(** * LogRel.Algorithmic.UntypedTypedConv: implications between typed and untyped conversion. *)

From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties  UntypedConvSoundness Strengthening.

Import DeclarativeTypingProperties AlgorithmicTypedConvData AlgorithmicTypingData.

(** ** Typed algorithmic conversion does not imply untyped algorithmic conversion *)

(** Upstream proves that typed algorithmic conversion implies untyped algorithmic conversion
  ([bundled_conv_uconv]). In J this is false: typed conversion has definitional proof
  irrelevance ([termPrfIrrAlg]), while untyped conversion cannot see that two terms are proofs
  and compares them structurally. Two distinct proof variables of one proposition are a
  counterexample. *)

Section TypedToUntyped.

  (** [P : tProp, x : tPrf P, y : tPrf P]; in this context [tRel 0] is [y] and [tRel 1] is [x],
    both of type [tPrf (tRel 2)]. *)
  Definition prf_ctx : context := ε,, tProp,, tPrf (tRel 0),, tPrf (tRel 1).

  Lemma prf_ctx_wf : [|-[de] prf_ctx].
  Proof.
    unfold prf_ctx.
    assert (w1 : [|-[de] ε,, tProp]) by (econstructor; [constructor|now eapply wfTypeProp; constructor]).
    assert (w2 : [|-[de] ε,, tProp,, tPrf (tRel 0)]).
    { econstructor; tea. eapply DeclarativeTyping.wfTypePrf.
      eapply wfVar; tea. exact (in_here ε tProp). }
    econstructor; tea. eapply DeclarativeTyping.wfTypePrf.
    eapply wfVar; tea. exact (in_there _ _ (tPrf (tRel 0)) 0 (in_here ε tProp)).
  Qed.

  Lemma prf_ctx_prop : [prf_ctx |-[de] tRel 2 : tProp].
  Proof.
    eapply wfVar; [exact prf_ctx_wf|].
    exact (in_there _ _ (tPrf (tRel 1)) 1 (in_there _ _ (tPrf (tRel 0)) 0 (in_here ε tProp))).
  Qed.

  Lemma prf_ctx_vars :
    [prf_ctx |-[de] tRel 0 : tPrf (tRel 2)] × [prf_ctx |-[de] tRel 1 : tPrf (tRel 2)].
  Proof.
    split; eapply wfVar; try exact prf_ctx_wf.
    - exact (in_here (ε,, tProp,, tPrf (tRel 0)) (tPrf (tRel 1))).
    - exact (in_there _ _ (tPrf (tRel 1)) 0 (in_here (ε,, tProp) (tPrf (tRel 0)))).
  Qed.

  Lemma prf_ctx_vars_conv : [prf_ctx |-[de] tRel 0 ≅ tRel 1 : tPrf (tRel 2)].
  Proof.
    destruct prf_ctx_vars.
    eapply TermProofIrr; tea.
    exact prf_ctx_prop.
  Qed.

  Lemma prf_ctx_vars_tconv : [prf_ctx |-[al] tRel 0 ≅ tRel 1 : tPrf (tRel 2)].
  Proof.
    econstructor; try reflexivity.
    eapply termPrfIrrAlg.
    1,2: do 2 constructor.
    - intros _; econstructor; exact (in_here (ε,, tProp,, tPrf (tRel 0)) (tPrf (tRel 1))).
    - intros _; econstructor.
      exact (in_there _ _ (tPrf (tRel 1)) 0 (in_here (ε,, tProp) (tPrf (tRel 0)))).
  Qed.

  Lemma prf_ctx_vars_not_uconv : [tRel 0 ≅ tRel 1] -> False.
  Proof.
    intros h; inversion h as [? ? ? ? r r' h']; subst.
    eapply red_whne in r; [|constructor].
    eapply red_whne in r'; [|constructor].
    subst.
    inversion h'; subst.
    all: match goal with
      | H : [tRel 0 ~ tRel 1] |- _ => inversion H
      | H : isPrfHead (tRel _) |- _ => inversion H
      end.
  Qed.

  Theorem typed_to_untyped_false :
    ∑ Γ A t u, [× [|-[de] Γ], [Γ |-[de] t : A], [Γ |-[de] u : A],
      [Γ |-[al] t ≅ u : A] & ([t ≅ u] -> False)].
  Proof.
    exists prf_ctx, (tPrf (tRel 2)), (tRel 0), (tRel 1).
    destruct prf_ctx_vars.
    split; tea.
    - exact prf_ctx_wf.
    - exact prf_ctx_vars_tconv.
    - exact prf_ctx_vars_not_uconv.
  Qed.

End TypedToUntyped.

(** ** Algorithmic typed neutral comparison *)
(** We prove that algorithmic neutral comparison implies algorithmic conversion, *at all types*.
  The quick proof goes through completeness of algorithmic conversion and soundness. Otherwise, we'd
  need deep normalisation of the type… In any case, of form of normalisation is unavoidable:
  at a non-normalising type, a variable is related to itself as a neutral but not as a normal form. *)

Section NeutralConversion.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}
    `{!TypeReductionComplete de} `{!ConvImplies de al}.

  Import AlgorithmicTypingData.
  
  Lemma ne_conv_conv (Γ : context) (A A' m n : term) :
    [Γ |-[de] A] ->
    isType A ->
    well_typed Γ m ->
    well_typed Γ n ->
    [Γ |-[al] m ~ n ▹ A'] ->
    [Γ |-[de] A' ≅ A] ->
    [Γ |-[al] m ≅h n : A].
  Proof.
    intros * ???? [[]%algo_conv_wh Hconv]%dup ? ; tea.
    eapply algo_conv_sound in Hconv as [Hconv%conv_neu_sound]%dup ; tea.
    eapply tm_conv_compl, algo_conv_conv in Hconv ; cycle 1.
    - eapply ctx_refl ; boundary.
    - eassumption.
    - boundary.
    - boundary.
    - destruct Hconv as [??????? hA hm hn] ; subst ; refold.
      eapply red_whnf in hA as -> ; [| gen_typing].
      eapply red_whnf in hm as -> ; [| gen_typing].
      eapply red_whnf in hn as -> ; [| gen_typing].
      assumption.
  Qed.

  Lemma conv_wh_conv_red (Γ : context) (A A' m n : term) :
    [A ⤳* A'] ->
    whnf A' ->
    whnf m ->
    whnf n ->
    [Γ |-[al] m ≅ n : A] ->
    [Γ |-[al] m ≅h n : A'].
  Proof.
    intros hred hA hm hn hconv.
    destruct hconv as [??????? redA ?? hconv] ; refold.
    eapply red_whnf in hm, hn ; tea ; subst.
    eapply whred_det in redA ; tea ; subst.
    2: now eapply algo_conv_wh in hconv as [] ; gen_typing.
    eassumption.
  Qed.

End NeutralConversion.

(** Untyped algorithmic conversion implies typed algorithmic conversion *)

Section UntypedToTyped.
  Context
    `{!TypingSubst de}
    `{!TypeConstructorsInj de}
    `{!TypeReductionComplete de}
    `{!ConvImplies de al}
    `{!Normalisation de}.

  Let PEq (t u : term) :=
    (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> [Γ |-[al] t ≅ u]) ×
    (forall Γ A, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> [Γ |-[al] t ≅ u : A]).

  Let PRedEq (t u : term) :=
    (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> [Γ |-[al] t ≅h u]) ×
    (forall Γ A, isType A -> [Γ |-[de] t : A] × [Γ |-[de] u : A] -> [Γ |-[al] t ≅h u : A]).

  Let PNeEq (t u : term) :=
    forall Γ, well_typed Γ t × well_typed Γ u ->
    ∑ A'', [Γ |-[al] t ~ u ▹ A''].

  Lemma uconv_tconv :
    UAlgoConvInductionConcl PEq PRedEq PNeEq.
  Proof.
    subst PEq PRedEq PNeEq.
    unfold UAlgoConvInductionConcl.
    apply UAlgoConvInduction.
    
    - intros * Ht Hu Ht' [Hty Htm].
      split.
      + intros * Hconcl.
        eapply typeConvRed_prem2 in Hconcl.
        2-3: eassumption.
        now econstructor.
      + intros * [Hconcl []]%dup.
        assert [Γ |-[de] A] as [[? ? wh]%ty_norm]%dup by boundary.
        eapply termConvRed_prem3 in Hconcl ; tea.
        econstructor ; eauto.
        eapply Htm ; eauto.
        eapply type_isType ; tea.
        now eapply  subject_reduction_raw_ty.

    - split.
      + now econstructor.
      + intros * ? [[? [[] ]]%termGen' _].

    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typePiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, algo_conv_sound, typePiCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.

      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&->%conv_univ_l) ; tea.
        eapply termPiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_tm, algo_conv_sound, termPiCongAlg_prem1 in Hpre0 ; eauto.
        now econstructor.
        
    - split.
      1: now econstructor.
      intros ? T ? [Hty].

      assert (T = U) as -> by
        now eapply termGen' in Hty as (?&->&?%conv_univ_l).
      constructor.

    - split.
      
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [Hty].
        assert (T = tNat) as ->.
        {
          eapply termGen' in Hty as (?&->&?%red_compl_nat_l%redty_sound%red_whnf) ; tea.
          gen_typing.
        }
        constructor.

    - split.
    
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [Hconcl [Hty]]%dup.
        assert (T = tNat) as ->.
        {
          eapply termGen' in Hty as (?&[->]&?%red_compl_nat_l%redty_sound%red_whnf) ; tea.
          gen_typing.
        }

        eapply termSuccCongAlg_prem0 in Hconcl.
        now constructor.

    - split.
      1: now econstructor.
      intros ? T ? [Hty].
      assert (T = U) as ->.
      {
        eapply termGen' in Hty as (?&->&?%red_compl_univ_l%redty_sound%red_whnf) ; tea.
        gen_typing.
      }
      constructor.

    - intros * ? [].
      split.
    
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [Hconv]%dup.
        eapply LamCongUAlg_prem0_red in Hconv as (?&?&[Hred]); tea.
        eapply red_whnf in Hred as ->.
        2: gen_typing.
        
        econstructor.
        1-2: now constructor.
        eapply algo_conv_tm_expand ; eauto.
        1: reflexivity.
        1-2: eapply redalg_one_step, eta_expand_beta.

    - intros * ?? [].
      split.
    
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [Hconv]%dup.
        eapply LamNeUAlg_prem0_red in Hconv as (?&?&[Hred]); tea.
        eapply red_whnf in Hred as ->.
        2: gen_typing.
        
        econstructor.
        1-2: now constructor.
        eapply algo_conv_tm_expand ; eauto.
        1,3: reflexivity.
        eapply redalg_one_step, eta_expand_beta.


    - intros * ?? [].
      split.
    
      + intros * [_ Hz%type_isType].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [Hconv]%dup.
        eapply NeLamUAlg_prem0_red in Hconv as (?&?&[Hred]); tea.
        eapply red_whnf in Hred as ->.
        2: gen_typing.
        
        econstructor.
        1-2: now constructor.
        eapply algo_conv_tm_expand ; eauto.
        1,2: reflexivity.
        eapply redalg_one_step, eta_expand_beta.

    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typeSigCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, algo_conv_sound, typeSigCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.

      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&->%red_compl_univ_l%redty_sound%red_whnf) ; tea.
        2: gen_typing.

        eapply termSigCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.

        eapply IHA_tm, algo_conv_sound, termSigCongAlg_prem1 in Hpre0 ; eauto.
        now econstructor.

    - intros * Hp [_ IHp] Hq [_ IHq].
      split.

      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * ? [Hconcl [[Hty]%dup]]%dup.

        eapply PairCongUAlg_prem0_red in Hconcl as (?&?&[Hred [Hpre0 []]%dup]) ; tea.
        eapply red_whnf in Hred as ->.
        2: gen_typing.

        eapply IHp, algo_conv_sound, PairCongUAlg_prem1_red in Hpre0 ; eauto.
        2: reflexivity.
        econstructor.
        1-2: now constructor.

        all: eapply algo_conv_tm_expand.
        all: solve [eapply redalg_one_step ; now constructor | reflexivity | eauto].

      - intros * ? Hp [_ IHp] Hq [_ IHq].
        split.
  
        + intros * [Hz%type_isType _].
          2: constructor.
          inversion Hz ; inv_whne.
  
        + intros * ? [Hconcl [[Hty]%dup]]%dup.
  
          eapply PairNeUAlg_prem0_red in Hconcl as (?&?&[Hred [Hpre0 []]%dup]) ; tea.
          eapply red_whnf in Hred as ->.
          2: gen_typing.
  
          eapply IHp, algo_conv_sound, PairNeUAlg_prem1_red in Hpre0 ; eauto.
          econstructor.
          1-2: now constructor.
          3: reflexivity.
  
          all: eapply algo_conv_tm_expand.
          all: solve [eapply redalg_one_step ; now constructor | reflexivity | eauto].

    - intros * ? Hp [_ IHp] Hq [_ IHq].
      split.

      + intros * [_ Hz%type_isType].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * ? [Hconcl [[Hty]%dup]]%dup.

        eapply NePairUAlg_prem0_red in Hconcl as (?&?&[Hred [Hpre0 []]%dup]) ; tea.
        eapply red_whnf in Hred as ->.
        2: gen_typing.

        eapply IHp, algo_conv_sound, NePairUAlg_prem1_red in Hpre0 ; eauto.
        econstructor.
        1-2: now constructor.
        3: reflexivity.

        all: eapply algo_conv_tm_expand.
        all: solve [eapply redalg_one_step ; now constructor | reflexivity | eauto].
        
    - intros * HA [IHA_ty IHA_tm] Hx [_ IHx_tm] Hy [_ IHy_tm].
      split.

      + intros ? [Hconcl]%dup.
        eapply typeIdCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, algo_conv_sound in Hpre0 as [Hpost0]%dup; eauto.
        eapply typeIdCongAlg_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto. 
        eapply IHx_tm, algo_conv_sound, typeIdCongAlg_prem2 in Hpre1 as [Hpre2]%dup; eauto.
        now econstructor.

      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&->%red_compl_univ_l%redty_sound%red_whnf) ; tea.
        2: gen_typing.

        eapply termIdCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_tm, algo_conv_sound in Hpre0 as [Hpost0]%dup; eauto.
        eapply termIdCongAlg_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto. 
        eapply IHx_tm, algo_conv_sound, termIdCongAlg_prem2 in Hpre1 as [Hpre2]%dup; eauto.
        now econstructor.

    - split.
  
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [[? [[->] Hconv]]%termGen' _].
        eapply red_compl_id_l in Hconv as (?&?&?&[Hred]).
        eapply redty_sound, red_whnf in Hred as ->.
        2: gen_typing.
        econstructor.

    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typeSigWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, algo_conv_sound, typeSigWCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.

      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&->%red_compl_univ_l%redty_sound%red_whnf) ; tea.
        2: gen_typing.

        eapply termSigWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.

        eapply IHA_tm, algo_conv_sound, termSigWCongAlg_prem1 in Hpre0 ; eauto.
        now econstructor.

    - intros * Ha [_ IHa] Hb [_ IHb].
      split.

      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.
        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        eapply red_compl_sigW_l in Hconv as (A''&B''&[Hred]).
        eapply redty_sound, red_whnf in Hred as ->.
        2: gen_typing.
        pose proof Hconcl as Hpre0%termPairWCongAlg_prem0.
        assert [Γ |-[al] a ≅ a' : A''] as Ha' by now eapply IHa.
        assert [Γ |-[de] a ≅ a' : A''] as Hade by (destruct Hpre0; eapply algo_conv_sound in Ha'; eassumption).
        econstructor; [exact Ha'|].
        eapply IHb, termPairWCongAlg_prem1; [exact Hade|exact Hconcl].

    - intros * HA [IHA_ty IHA_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typeListCongAlg_prem0, IHA_ty in Hconcl.
        now econstructor.
      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.
        eapply termGen' in Hty as (?&[->]&->%red_compl_univ_l%redty_sound%red_whnf) ; tea.
        2: gen_typing.
        eapply termListCongAlg_prem0, IHA_tm in Hconcl.
        now econstructor.

    - split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros ? T ? [[? [[->] Hconv]]%termGen' _].
        eapply red_compl_list_l in Hconv as (?&[Hred]).
        eapply redty_sound, red_whnf in Hred as ->.
        2: gen_typing.
        econstructor.

    - intros * Hhd [_ IHhd] Htl [_ IHtl].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros ? T ? [Hconcl [[Hty]%dup]]%dup.
        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        eapply red_compl_list_l in Hconv as (A''&[Hred]).
        eapply redty_sound, red_whnf in Hred as ->.
        2: gen_typing.
        pose proof Hconcl as Hpre0%termConsCongAlg_prem0.
        assert [Γ |-[al] hd ≅ hd' : A''] as Hhd' by now eapply IHhd.
        assert [Γ |-[de] hd ≅ hd' : A''] as Hhde by (destruct Hpre0; eapply algo_conv_sound in Hhd'; eassumption).
        econstructor; [exact Hhd'|].
        eapply IHtl, termConsCongAlg_prem1; [exact Hhde|exact Hconcl].
      
    - intros * Hconv IH.
      split.
      
      + intros * [Hconcl]%dup.
        eapply algo_uconv_wh in Hconv as [].
        eapply typeNeuConvAlg_prem2 in Hconcl ; tea.
        edestruct IH ; tea.
        now econstructor.

      + intros * ? [Hconcl []]%dup.
        pose proof Hconv as []%algo_uconv_wh.
        eapply termNeuConvAlg_prem0 in Hconcl as [] ; tea.
        edestruct IH as [? IHconv] ; eauto.
        epose proof IHconv as ?%algo_conv_sound ; tea.
        eapply ne_conv_conv in IHconv ; eauto.
        1: boundary.
        now eapply conv_neu_typing.

    - split.
      + intros; eapply typePropConvAlg.
      + intros * ? [[? [[] _]]%termGen' _].

    - intros * HP [_ IHP].
      split.
      + intros * [hP hP'].
        eapply prf_ty_inv in hP, hP'.
        eapply typePrfCongAlg.
        now eapply IHP.
      + intros ? T ? [[? [[-> hP] Hc]]%termGen' [? [[_ hP'] _]]%termGen'].
        eapply conv_univ_l in Hc as -> ; tea.
        eapply termPrfCongAlg.
        now eapply IHP.

    - intros * HA [IHA_ty _] HB [_ IHB_tm].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros ? T ? [[? [[-> hA hB] Hc]]%termGen' [? [[_ hA' hB'] _]]%termGen'].
        eapply conv_prop_l in Hc as -> ; tea.
        assert [Γ |-[al] A ≅ A'] as eA by now eapply IHA_ty.
        assert [Γ |-[de] A ≅ A'] as eAd by now eapply algo_conv_sound in eA.
        eapply termPallCongAlg; [exact eA|].
        eapply IHB_tm; split; tea.
        now eapply stability1.

    - intros * ht hu.
      split.
      + intros * [Hz%type_isType _].
        2: now eapply isPrfHead_whnf.
        destruct ht; inversion Hz; inv_whne.
      + intros ? T ? [h1 _].
        destruct (prfHead_ty _ _ _ ht h1) as [P eP].
        eapply conv_prf_l in eP as (?&->&?) ; tea.
        eapply (termPrfIrrAlg (T := tProp) (U := tProp)).
        1,2: now eapply isPrfHead_whnf.
        * intros hn; exfalso; destruct ht; inversion hn.
        * intros hn; exfalso; destruct hu; inversion hn.
    - intros * [[? [? [[decl [-> ? Hdecl]] ]]%termGen'] _].
      eexists.
      now econstructor.

    - intros * ? IH ? [_] ? [Hconcl]%dup.

      eapply neuAppCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, AppCongUAlg_bridge in Hpost0 as (?&?&[Hconv Hpre1]); eauto.
      eapply red_compl_prod_r in Hconv as (?&?&[]).
      eapply convneu_conv in Hpre1 ; refold.
      2: econstructor ; tea ; [boundary|now symmetry].
      eapply neuAppCongAlg_prem1 in Hpre1 ; eauto.
      eexists ; econstructor ; eauto.
      econstructor ; tea.
      1: now eapply redty_sound.
      constructor.

    - intros * ? IH ? [IHP] ? [_ IHz] ? [_ IHs] ? [Hconcl]%dup.

      eapply neuNatElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, NatElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuNatElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eapply algo_conv_sound in Hpos1 as [Hpos1]%dup ; eauto.
      eapply neuNatElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHz in Hpre2 as [Hpos2]%dup ; eauto.
      eapply algo_conv_sound in Hpos2 as [Hpos2]%dup ; eauto.
      eapply neuNatElimCong_prem3 in Hpos2 as [Hpre3 []]%dup ; eauto.
      eapply IHs in Hpre3 as Hpos3 ; eauto.
      eexists ; econstructor ; tea.
      econstructor ; eauto.
      1:now eapply red_compl_nat_r.
      now constructor.

    - intros * ? IH ? [IHP] ? [Hconcl]%dup.

      eapply neuEmptyElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, EmptyElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuEmptyElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eexists.
      do 2 (econstructor ; eauto).
      1: now eapply red_compl_empty_r.
      now constructor.

    - intros * ? IH ? [Hconcl]%dup.

      eapply neuFstCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, FstCongUAlg_bridge in Hpost0 as (?&?&[Hconv [Hpre1 ]%dup]); eauto.
      eapply red_compl_sig_r in Hconv as (?&?&[]).
      eapply convneu_conv in Hpre1 ; refold.
      2: symmetry ; econstructor ; tea ; boundary.
      eexists ; econstructor ; eauto.
      econstructor ; tea.
      1: now eapply redty_sound.
      constructor.
      
    - intros * ? IH ? [Hconcl]%dup.

      eapply neuSndCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, SndCongUAlg_bridge in Hpost0 as (?&?&[Hconv [Hpre1 ?]%dup]); eauto.
      eapply red_compl_sig_r in Hconv as (?&?&[]).
      eapply convneu_conv in Hpre1 ; refold.
      2: symmetry ; econstructor ; tea ; boundary.
      eexists ; econstructor ; eauto.
      econstructor ; tea.
      1: now eapply redty_sound.
      constructor.

    - intros * ? IH ? [IHP] ? [_ IHr]  ? [Hconcl]%dup.

      eapply neuIdElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, IdElimCongUAlg_bridge in Hpost0 as [? (?&?&Hconv&[Hpost0]%dup)]; eauto.
      eapply red_compl_id_r in Hconv as (?&?&?&[]).
      eapply neuIdElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eapply algo_conv_sound in Hpos1 as [Hpos1]%dup ; eauto.
      eapply neuIdElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHr in Hpre2 as [Hpos2]%dup ; eauto.
      eexists ; econstructor ; tea.
      econstructor ; tea.
      1: now eapply redty_sound.
      now econstructor.

    - intros * ? IH ? [IHC] ? [_ IHu] ? [Hconcl]%dup.

      eapply neuProdRecCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, ProdRecCongUAlg_bridge in Hpost0 as (A0&B0&[Hconv Hne]); eauto.
      eapply red_compl_sigW_r in Hconv as (A1&B1&[Hred eA eB]).
      assert [Γ |-[de] tSigW gr A0 B0 ≅ tSigW gr A1 B1] as eΣ.
      { eapply TypeSym. eapply TypeSigWCong; refold; [boundary|exact eA|exact eB]. }
      assert [Γ |-[de] n ~ n' : tSigW gr A1 B1] as Hne1 by (eapply convneu_conv; [exact Hne|exact eΣ]).
      clear Hne; rename Hne1 into Hne.
      assert ([Γ,, tSigW gr A1 B1 |-[de] C] × [Γ,, tSigW gr A1 B1 |-[de] C']) as HCs
        by (eapply neuProdRecCong_prem1; eassumption).
      assert [Γ,, tSigW gr A1 B1 |-[al] C ≅ C'] as HCal by now eapply IHC.
      assert [Γ,, tSigW gr A1 B1 |-[de] C ≅ C'] as HCde
        by (destruct HCs; now eapply algo_conv_sound_ty).
      assert ([Γ,, A1,, B1 |-[de] u : prodRecMotive gr A1 B1 C] × [Γ,, A1,, B1 |-[de] u' : prodRecMotive gr A1 B1 C]) as Hus
        by (eapply neuProdRecCong_prem2; eassumption).
      assert [Γ,, A1,, B1 |-[al] u ≅ u' : prodRecMotive gr A1 B1 C] as Hual by now eapply IHu.
      eexists ; eapply neuProdRecCong; [|exact HCal|exact Hual].
      econstructor ; tea.
      1: now eapply redty_sound.
      now econstructor.

    - intros * ? IH ? [IHP] ? [_ IHhn] ? [_ IHhc] ? [Hconcl]%dup.

      eapply neuListElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply algo_conv_sound, ListElimCongUAlg_bridge in Hpost0 as (A0&[Hconv Hne]); eauto.
      eapply red_compl_list_r in Hconv as (A1&[Hred eA]).
      assert [Γ |-[de] tList A0 ≅ tList A1] as eL.
      { eapply TypeListCong. now eapply TypeSym. }
      assert [Γ |-[de] n ~ n' : tList A1] as Hne1 by (eapply convneu_conv; [exact Hne|exact eL]).
      clear Hne; rename Hne1 into Hne.
      assert ([Γ,, tList A |-[de] P] × [Γ,, tList A |-[de] P']) as HPs
        by (eapply neuListElimCong_prem1; eassumption).
      assert [Γ,, tList A |-[al] P ≅ P'] as HPal by now eapply IHP.
      assert [Γ,, tList A |-[de] P ≅ P'] as HPde
        by (destruct HPs; now eapply algo_conv_sound_ty).
      assert ([Γ |-[de] hn : P[(tNil A)..]] × [Γ |-[de] hn' : P[(tNil A)..]]) as Hhns
        by (eapply neuListElimCong_prem2; eassumption).
      assert [Γ |-[al] hn ≅ hn' : P[(tNil A)..]] as Hhnal by now eapply IHhn.
      assert [Γ |-[de] hn ≅ hn' : P[(tNil A)..]] as Hhnde
        by (destruct Hhns; eapply algo_conv_sound in Hhnal; eassumption).
      assert ([Γ |-[de] hc : elimConsHypTy gp gq gr A P] × [Γ |-[de] hc' : elimConsHypTy gp gq gr A P]) as Hhcs
        by (eapply neuListElimCong_prem3; eassumption).
      assert [Γ |-[al] hc ≅ hc' : elimConsHypTy gp gq gr A P] as Hhcal by now eapply IHhc.
      eexists ; eapply (neuListElimCong (A'' := A1)); [|exact HPal|exact Hhnal|exact Hhcal].
      econstructor ; tea.
      1: now eapply redty_sound.
      now econstructor.

    - intros * HA [IHA_ty _] ? [Hconcl]%dup.
      eapply neuPAbsurdCongAlg_prem0, IHA_ty in Hconcl.
      eexists; now eapply neuPAbsurdCongAlg.
  Qed.

End UntypedToTyped.


(** ** Completeness of neutral conversion at all types *)
(** The main ideas for this completeness are already part of the proof that untyped and typed
  conversion are equivalent, so we reap the fruits here. Maybe one day we'll attempt a direct
  proof, but it is quite subtle. *)

  Section ConvPos.
  Context `{!TypingSubst de} `{!ConvImplies de al} `{!TypeConstructorsInj de}.

  Lemma neuIdElimCong_concl (Γ : context) (A A' A'' x x' x'' P P' hr hr' y y' y'' e e' : term) :
    [Γ |-[ de ] e ~ e' : tId A'' x'' y''] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hr ≅ hr' : P[tRefl A x .: x..]] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    intros * He HP Hr [[Hwn Hwn'] [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']]]%dup.
    epose proof (idElimConv Hwn Hwn') as (?&?&?&[He']) ; tea.
    1-2: now eapply conv_neu_typing_unique in He as [].
    1: eapply TypeRefl ; refold ; boundary.
    1: constructor.
    + econstructor ; tea.
      econstructor ; tea.
      symmetry.
      now econstructor.
  Qed.

  Lemma uconv_sound_ne :
    UAlgoConvInductionConcl
      (fun t u => True)
      (fun t u => True)

      (fun m n =>
        forall Γ, well_typed Γ m × well_typed Γ n ->
        ∑ A, [Γ |-[de] m ~ n : A]).
  Proof.
    apply UAlgoConvInduction ; try easy.
    
    - intros * [[[ ? (?&[? []]&?)%termGen']]]%dup ; subst.
      now intros ; econstructor ; [econstructor|..].

    - intros * Hconv IHm Ht _ * [Hconcl]%dup.

      eapply neuAppCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IHm in Hpre0 as [? [Hpost0]%dup].
      eapply AppCongUAlg_bridge in Hpost0 as (?&?&[? [Hpre1]%dup]); tea.
      eapply neuAppCongAlg_prem1 in Hpre1 ; eauto.
      eapply uconv_sound_decl in Ht as [_ ?]; tea.
      eexists.
      now econstructor.

    - intros * ? IH HP _ Hz _ Hs _ ? [Hconcl]%dup.

      eapply neuNatElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply NatElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuNatElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply uconv_sound_decl in HP as [? _]; eauto.
      eexists.
      econstructor ; eauto.
      + eapply uconv_sound_decl in Hz as [_ Hz].
        eapply Hz, neuNatElimCong_prem2 ; eauto.
      + eapply uconv_sound_decl in Hs as [_ Hs].
        eapply Hs, neuNatElimCong_prem3 ; eauto.
        eapply uconv_sound_decl in Hz as [_ Hz].
        eapply Hz, neuNatElimCong_prem2 ; eauto.

    - intros * ? IH HP _ ? [Hconcl]%dup.

      eapply neuEmptyElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply EmptyElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuEmptyElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply uconv_sound_decl in HP as [? _]; eauto.
      eexists.
      econstructor ; eauto.

    - intros * ? IH ? [Hconcl]%dup.

      eapply neuFstCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply FstCongUAlg_bridge in Hpost0 as (?&?&[]); eauto.
      eexists.
      econstructor ; eauto.

    - intros * ? IH ? [Hconcl]%dup.

      eapply neuSndCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply SndCongUAlg_bridge in Hpost0 as (?&?&[]); eauto.
      eexists.
      econstructor ; eauto.

    - intros * ? IH HP _ Hr _  ? [Hconcl]%dup.

      eapply neuIdElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply IdElimCongUAlg_bridge in Hpost0 as [? (?&?&?&[Hpost0]%dup)]; eauto.
      eapply neuIdElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply uconv_sound_decl in HP as [? _]; eauto.
      eexists.
      eapply neuIdElimCong_concl ; eauto.
      eapply uconv_sound_decl in Hr as [_ Hr].
      now eapply Hr, neuIdElimCong_prem2.


    - intros * ? IH HC _ Hu _ ? [Hconcl]%dup.

      eapply neuProdRecCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply ProdRecCongUAlg_bridge in Hpost0 as (A0&B0&[? Hne]); eauto.
      assert ([Γ,, tSigW gr A0 B0 |-[de] C] × [Γ,, tSigW gr A0 B0 |-[de] C']) as HCs
        by (eapply neuProdRecCong_prem1; eassumption).
      eapply uconv_sound_decl in HC as [HC _].
      assert [Γ,, tSigW gr A0 B0 |-[de] C ≅ C'] as HCde by now eapply HC.
      eapply uconv_sound_decl in Hu as [_ Hu].
      assert ([Γ,, A0,, B0 |-[de] u : prodRecMotive gr A0 B0 C] × [Γ,, A0,, B0 |-[de] u' : prodRecMotive gr A0 B0 C]) as Hus
        by (eapply neuProdRecCong_prem2; eassumption).
      eexists.
      eapply neuProdRecCong_concl; [exact Hne|exact HCde| now eapply Hu| eassumption].

    - intros * ? IH HP _ Hhn _ Hhc _ ? [Hconcl]%dup.

      eapply neuListElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply ListElimCongUAlg_bridge in Hpost0 as (A0&[? Hne]); eauto.
      assert ([Γ,, tList A |-[de] P] × [Γ,, tList A |-[de] P']) as HPs
        by (eapply neuListElimCong_prem1; eassumption).
      eapply uconv_sound_decl in HP as [HP _].
      assert [Γ,, tList A |-[de] P ≅ P'] as HPde by now eapply HP.
      eapply uconv_sound_decl in Hhn as [_ Hhn].
      assert ([Γ |-[de] hn : P[(tNil A)..]] × [Γ |-[de] hn' : P[(tNil A)..]]) as Hhns
        by (eapply neuListElimCong_prem2; eassumption).
      assert [Γ |-[de] hn ≅ hn' : P[(tNil A)..]] as Hhnde by now eapply Hhn.
      eapply uconv_sound_decl in Hhc as [_ Hhc].
      assert ([Γ |-[de] hc : elimConsHypTy gp gq gr A P] × [Γ |-[de] hc' : elimConsHypTy gp gq gr A P]) as Hhcs
        by (eapply neuListElimCong_prem3; eassumption).
      eexists.
      eapply neuListElimCong_concl; [exact Hne|exact HPde|exact Hhnde| now eapply Hhc| eassumption].

    - intros * HA _ Γ [Hconcl]%dup.
      eapply neuPAbsurdCongAlg_prem0 in Hconcl as [Hpre0]%dup.
      eapply uconv_sound_decl in HA as [HA _].
      eexists; eapply neuPAbsurdCongAlg_concl; tea.
      now eapply HA.
  Qed.

  (** Upstream derives [ConvNeutralConv de] (completeness of the structural neutral conversion
    at all types) from [bundled_conv_uconv]. In J it is false: two distinct proof variables are
    convertible by proof irrelevance, but structural neutral conversion only relates a variable
    to itself. Completeness at positive types ([ConvNeutralConvPos], proved from the logical
    relation) is not affected, since [tPrf P] is not a positive type. *)

  Lemma decl_neu_rel_eq Γ T n n' :
    [Γ |-[de] n ~ n' : T] -> forall i j, n = tRel i -> n' = tRel j -> i = j.
  Proof.
    intros h; induction h; intros ? ? E1 E2; try discriminate.
    - congruence.
    - now eapply IHh.
  Qed.

  Lemma conv_neutral_conv_false : ConvNeutralConv de -> False.
  Proof.
    intros [H].
    assert (h : [prf_ctx |-[de] tRel 0 ~ tRel 1 : tPrf (tRel 2)]).
    { eapply H; [constructor|constructor|exact prf_ctx_vars_conv]. }
    pose proof (decl_neu_rel_eq _ _ _ _ h 0 1 eq_refl eq_refl); discriminate.
  Qed.

End ConvPos.