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

(** Stage OB: helpers for the stuck equalities and casts below. They live in their own section
  because the section below defines its predicates with [Let]. *)

Section UntypedToTypedHelpers.
  Context
    `{!TypingSubst de}
    `{!TypeConstructorsInj de}
    `{!TypeReductionComplete de}
    `{!ConvImplies de al}
    `{!Normalisation de}.

  Lemma ut_neu_sound Γ m n T :
    [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ m -> well_typed (ta := de) Γ n ->
    [Γ |-[de] m ~ n : T].
  Proof.
    intros h ??; now eapply algo_conv_sound in h.
  Qed.

  Lemma ut_tm_sound Γ A t u :
    [Γ |-[al] t ≅ u : A] -> [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [Γ |-[de] t ≅ u : A].
  Proof.
    intros h ??; now eapply algo_conv_sound in h.
  Qed.

  Lemma ut_neu_red_of Γ m n T T' :
    [Γ |-[al] m ~ n ▹ T] -> [Γ |-[de] T ⤳* T'] -> whnf T' -> [Γ |-[al] m ~h n ▹ T'].
  Proof.
    intros h r w; econstructor; [exact h|now eapply redty_red|exact w].
  Qed.

  (** The type inferred for a neutral is the type of its left-hand side, up to conversion. *)
  Lemma ut_neu_ty Γ m n T X :
    [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ n -> [Γ |-[de] m : X] -> [Γ |-[de] T ≅ X].
  Proof.
    intros h wn hm.
    assert (hd : [Γ |-[de] m ~ n : T]) by (eapply ut_neu_sound; tea; eexists; exact hm).
    destruct (conv_neu_typing_unique _ _ _ _ hd) as [_ hl _]; now eapply hl.
  Qed.

  Lemma ut_neu_U Γ m n T :
    [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ n -> [Γ |-[de] m : U] ->
    [Γ |-[al] m ~h n ▹ U].
  Proof.
    intros h wn hm; eapply ut_neu_red_of; [exact h| |constructor].
    eapply red_compl_univ_r, ut_neu_ty; tea.
  Qed.

  Lemma ut_neu_nat Γ m n T :
    [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ n -> [Γ |-[de] m : tNat] ->
    [Γ |-[al] m ~h n ▹ tNat].
  Proof.
    intros h wn hm; eapply ut_neu_red_of; [exact h| |constructor].
    eapply red_compl_nat_r, ut_neu_ty; tea.
  Qed.

  Lemma ut_neu_list Γ m n T A :
    [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ n -> [Γ |-[de] m : tList A] ->
    ∑ A'', [Γ |-[al] m ~h n ▹ tList A''].
  Proof.
    intros h wn hm.
    destruct (red_compl_list_r _ _ _ (ut_neu_ty _ _ _ _ _ h wn hm)) as [A'' [r _]].
    exists A''; eapply ut_neu_red_of; [exact h|exact r|constructor].
  Qed.

  (** At an arbitrary type, the inferred type is normalised. *)
  Lemma ut_neu_any Γ m n T :
    [Γ |-[al] m ~ n ▹ T] -> well_typed (ta := de) Γ m -> well_typed (ta := de) Γ n ->
    ∑ T', [Γ |-[al] m ~h n ▹ T'].
  Proof.
    intros h wm wn.
    assert (hd : [Γ |-[de] m ~ n : T]) by (eapply ut_neu_sound; tea).
    assert (hT : [Γ |-[de] T]) by (eapply conv_neu_sound in hd; boundary).
    destruct (ty_norm hT) as [T' r w].
    exists T'; econstructor; [exact h|exact r|exact w].
  Qed.

End UntypedToTypedHelpers.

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

    (* Stage OB: stuck equalities. *)
    - intros * wA wA' _ IHA _ [_ IHa] _ [_ IHb] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA ha hb]&_).
      eapply termGen' in hr as (?&[-> hA' ha' hb']&_).
      assert (hAU : [Γ |-[de] A : U]) by now eapply neu_type_univ.
      assert (hAU' : [Γ |-[de] A' : U]) by now eapply neu_type_univ.
      assert (wA1 : well_typed (ta := de) Γ A) by (eexists; exact hAU).
      assert (wA1' : well_typed (ta := de) Γ A') by (eexists; exact hAU').
      destruct (IHA Γ (wA1, wA1')) as [TA hAl].
      assert (hAA : [Γ |-[al] A ~h A' ▹ U]) by exact (ut_neu_U _ _ _ _ hAl wA1' hAU).
      assert (hAd : [Γ |-[de] A ~ A' : U]) by (eapply algo_conv_sound in hAA; tea).
      assert (hA'A : [Γ |-[de] A' ≅ A]) by (eapply TypeSym, convUniv, conv_neu_sound; exact hAd).
      assert (haa : [Γ |-[al] a ≅ a' : A])
        by (eapply IHa; split; [exact ha|eapply wfTermConv; [exact ha'|exact hA'A]]).
      assert (hbb : [Γ |-[al] b ≅ b' : A])
        by (eapply IHb; split; [exact hb|eapply wfTermConv; [exact hb'|exact hA'A]]).
      eexists; eapply neuEqCongAlg; [exact wA|exact wA'|exact hAA|exact haa|exact hbb].
    - intros * _ IHa _ [_ IHb] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> _ ha hb]&_).
      eapply termGen' in hr as (?&[-> _ ha' hb']&_).
      assert (wa : well_typed (ta := de) Γ a) by (eexists; exact ha).
      assert (wa' : well_typed (ta := de) Γ a') by (eexists; exact ha').
      destruct (IHa Γ (wa, wa')) as [Ta hal].
      assert (hbb : [Γ |-[al] b ≅ b' : tNat]) by (eapply IHb; split; [exact hb|exact hb']).
      eexists; eapply neuEqNatLAlg; [exact (ut_neu_nat _ _ _ _ hal wa' ha)|exact hbb].
    - intros * _ IHb Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> _ _ hb]&_).
      eapply termGen' in hr as (?&[-> _ _ hb']&_).
      assert (wb : well_typed (ta := de) Γ b) by (eexists; exact hb).
      assert (wb' : well_typed (ta := de) Γ b') by (eexists; exact hb').
      destruct (IHb Γ (wb, wb')) as [Tb hbl].
      eexists; eapply neuEqNatZeroRAlg; exact (ut_neu_nat _ _ _ _ hbl wb' hb).
    - intros * _ [_ IHm] _ IHb Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> _ hm hb]&_).
      eapply termGen' in hr as (?&[-> _ hm' hb']&_).
      eapply obs_succ_inv in hm; eapply obs_succ_inv in hm'.
      assert (hmm : [Γ |-[al] m ≅ m' : tNat]) by (eapply IHm; split; [exact hm|exact hm']).
      assert (wb : well_typed (ta := de) Γ b) by (eexists; exact hb).
      assert (wb' : well_typed (ta := de) Γ b') by (eexists; exact hb').
      destruct (IHb Γ (wb, wb')) as [Tb hbl].
      eexists; eapply neuEqNatSuccRAlg; [exact hmm|exact (ut_neu_nat _ _ _ _ hbl wb' hb)].
    - intros * _ [IHA _] _ IHa _ [_ IHb] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hLA ha hb]&_).
      eapply termGen' in hr as (?&[-> hLA' ha' hb']&_).
      assert (hAs : [Γ |-[de] A] × [Γ |-[de] A']) by (split; now eapply list_ty_inv).
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; exact hAs).
      assert (hAd : [Γ |-[de] A ≅ A']) by (destruct hAs; now eapply algo_conv_sound_ty).
      assert (wa : well_typed (ta := de) Γ a) by (eexists; exact ha).
      assert (wa' : well_typed (ta := de) Γ a') by (eexists; exact ha').
      destruct (IHa Γ (wa, wa')) as [Ta hal].
      destruct (ut_neu_list _ _ _ _ _ hal wa' ha) as [A'' hal'].
      assert (hbb : [Γ |-[al] b ≅ b' : tList A]).
      { eapply IHb; split; [exact hb|].
        eapply wfTermConv; [exact hb'|eapply TypeSym, TypeListCong; exact hAd]. }
      eexists; eapply neuEqListLAlg; [exact hAA|exact hal'|exact hbb].
    - intros * _ [IHA _] _ IHb Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hLA hn hb]&_).
      eapply termGen' in hr as (?&[-> hLA' hn' hb']&_).
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; split; now eapply list_ty_inv).
      assert (wb : well_typed (ta := de) Γ b) by (eexists; exact hb).
      assert (wb' : well_typed (ta := de) Γ b') by (eexists; exact hb').
      destruct (IHb Γ (wb, wb')) as [Tb hbl].
      destruct (ut_neu_list _ _ _ _ _ hbl wb' hb) as [A'' hbl'].
      eexists; eapply neuEqListNilRAlg; [exact hAA|exact hbl'].
    - intros * _ [IHA _] _ [_ IHh] _ [_ IHt] _ IHb Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hLA hc hb]&_).
      eapply termGen' in hr as (?&[-> hLA' hc' hb']&_).
      assert (hAs : [Γ |-[de] A] × [Γ |-[de] A']) by (split; now eapply list_ty_inv).
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; exact hAs).
      assert (hAd : [Γ |-[de] A ≅ A']) by (destruct hAs; now eapply algo_conv_sound_ty).
      assert (hLL : [Γ |-[de] tList A ≅ tList A']) by now eapply TypeListCong.
      assert (hcc : [Γ |-[de] tCons A0 h t : tList A] × [Γ |-[de] tCons A0' h' t' : tList A])
        by (split; [exact hc|eapply wfTermConv; [exact hc'|now eapply TypeSym]]).
      pose proof (termConsCongAlg_prem0 _ _ _ _ _ _ _ _ hcc) as [hh hh'].
      assert (hhal : [Γ |-[al] h ≅ h' : A]) by (eapply IHh; split; [exact hh|exact hh']).
      assert (hhd : [Γ |-[de] h ≅ h' : A]) by (eapply ut_tm_sound; tea).
      pose proof (termConsCongAlg_prem1 _ _ _ _ _ _ _ _ hhd hcc) as [ht ht'].
      assert (htal : [Γ |-[al] t ≅ t' : tList A]) by (eapply IHt; split; [exact ht|exact ht']).
      assert (wb : well_typed (ta := de) Γ b) by (eexists; exact hb).
      assert (wb' : well_typed (ta := de) Γ b') by (eexists; exact hb').
      destruct (IHb Γ (wb, wb')) as [Tb hbl].
      destruct (ut_neu_list _ _ _ _ _ hbl wb' hb) as [A'' hbl'].
      eexists; eapply neuEqListConsRAlg; [exact hAA|exact hhal|exact htal|exact hbl'].
    - intros * _ [IHA _] _ [IHB _] _ IHa _ [_ IHb] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hS ha hb]&_).
      eapply termGen' in hr as (?&[-> hS' ha' hb']&_).
      pose proof (typeSigWCongAlg_prem0 _ _ _ _ _ (hS, hS')) as hAs.
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; exact hAs).
      assert (hAd : [Γ |-[de] A ≅ A']) by (destruct hAs; now eapply algo_conv_sound_ty).
      pose proof (typeSigWCongAlg_prem1 _ _ _ _ _ hAd (hS, hS')) as hBs.
      assert (hBB : [Γ,, A |-[al] B ≅ B']) by (eapply IHB; exact hBs).
      assert (hBd : [Γ,, A |-[de] B ≅ B']) by (destruct hBs; now eapply algo_conv_sound_ty).
      assert (hSS : [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B']) by (eapply obs_sigW_conv; tea).
      assert (wa : well_typed (ta := de) Γ a) by (eexists; exact ha).
      assert (wa' : well_typed (ta := de) Γ a') by (eexists; exact ha').
      destruct (IHa Γ (wa, wa')) as [Ta hal].
      destruct (ut_neu_any _ _ _ _ hal wa wa') as [Ta' hal'].
      assert (hbb : [Γ |-[al] b ≅ b' : tSigW gr A B]).
      { eapply IHb; split; [exact hb|].
        eapply wfTermConv; [exact hb'|now eapply TypeSym]. }
      eexists; eapply neuEqSigWLAlg; [exact hAA|exact hBB|exact hal'|exact hbb].
    - intros * _ [IHA _] _ [IHB _] _ [_ IHa1] _ [_ IHa2] _ IHb Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hS hp hb]&_).
      eapply termGen' in hr as (?&[-> hS' hp' hb']&_).
      pose proof (typeSigWCongAlg_prem0 _ _ _ _ _ (hS, hS')) as hAs.
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; exact hAs).
      assert (hAd : [Γ |-[de] A ≅ A']) by (destruct hAs; now eapply algo_conv_sound_ty).
      pose proof (typeSigWCongAlg_prem1 _ _ _ _ _ hAd (hS, hS')) as hBs.
      assert (hBB : [Γ,, A |-[al] B ≅ B']) by (eapply IHB; exact hBs).
      assert (hBd : [Γ,, A |-[de] B ≅ B']) by (destruct hBs; now eapply algo_conv_sound_ty).
      assert (hSS : [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B']) by (eapply obs_sigW_conv; tea).
      assert (hp'' : [Γ |-[de] tPairW g0' A0' B0' a1' a2' : tSigW gr A B])
        by (eapply wfTermConv; [exact hp'|now eapply TypeSym]).
      pose proof (pairW_gr _ _ _ _ _ _ _ _ _ hp) as ->.
      pose proof (pairW_gr _ _ _ _ _ _ _ _ _ hp'') as ->.
      assert (hpp : [Γ |-[de] tPairW gr A0 B0 a1 a2 : tSigW gr A B]
        × [Γ |-[de] tPairW gr A0' B0' a1' a2' : tSigW gr A B]) by (split; tea).
      pose proof (termPairWCongAlg_prem0 _ _ _ _ _ _ _ _ _ _ _ hpp) as [h1 h1'].
      assert (ha1 : [Γ |-[al] a1 ≅ a1' : A]) by (eapply IHa1; split; [exact h1|exact h1']).
      assert (ha1d : [Γ |-[de] a1 ≅ a1' : A]) by (eapply ut_tm_sound; tea).
      pose proof (termPairWCongAlg_prem1 _ _ _ _ _ _ _ _ _ _ _ ha1d hpp) as [h2 h2'].
      assert (ha2 : [Γ |-[al] a2 ≅ a2' : B[a1..]]) by (eapply IHa2; split; [exact h2|exact h2']).
      assert (wb : well_typed (ta := de) Γ b) by (eexists; exact hb).
      assert (wb' : well_typed (ta := de) Γ b') by (eexists; exact hb').
      destruct (IHb Γ (wb, wb')) as [Tb hbl].
      destruct (ut_neu_any _ _ _ _ hbl wb wb') as [Tb' hbl'].
      eexists; eapply neuEqSigWRAlg; [exact hAA|exact hBB|exact ha1|exact ha2|exact hbl'].
    - intros * wA wA' _ IHA _ [IHB _] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB]&_).
      eapply termGen' in hr as (?&[-> hA' hB']&_).
      assert (hAU : [Γ |-[de] A : U]) by now eapply neu_type_univ.
      assert (hAU' : [Γ |-[de] A' : U]) by now eapply neu_type_univ.
      assert (wA1 : well_typed (ta := de) Γ A) by (eexists; exact hAU).
      assert (wA1' : well_typed (ta := de) Γ A') by (eexists; exact hAU').
      destruct (IHA Γ (wA1, wA1')) as [TA hAl].
      assert (hBB : [Γ |-[al] B ≅ B']) by (eapply IHB; split; [exact hB|exact hB']).
      eexists; eapply neuEqTyLAlg;
        [exact wA|exact wA'|exact (ut_neu_U _ _ _ _ hAl wA1' hAU)|exact hBB].
    - intros * hhA hhA' _ [IHA _] wB wB' _ IHB Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB]&_).
      eapply termGen' in hr as (?&[-> hA' hB']&_).
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; split; [exact hA|exact hA']).
      assert (hBU : [Γ |-[de] B : U]) by now eapply neu_type_univ.
      assert (hBU' : [Γ |-[de] B' : U]) by now eapply neu_type_univ.
      assert (wB1 : well_typed (ta := de) Γ B) by (eexists; exact hBU).
      assert (wB1' : well_typed (ta := de) Γ B') by (eexists; exact hBU').
      destruct (IHB Γ (wB1, wB1')) as [TB hBl].
      eexists; eapply neuEqTyRAlg;
        [exact hhA|exact hhA'|exact hAA|exact wB|exact wB'|exact (ut_neu_U _ _ _ _ hBl wB1' hBU)].
    (* Stage OB: stuck casts. *)
    - intros * wc wc' wA wA' _ IHA _ [IHB _] _ IHt Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert (hAU : [Γ |-[de] A : U]) by now eapply neu_type_univ.
      assert (hAU' : [Γ |-[de] A' : U]) by now eapply neu_type_univ.
      assert (wA1 : well_typed (ta := de) Γ A) by (eexists; exact hAU).
      assert (wA1' : well_typed (ta := de) Γ A') by (eexists; exact hAU').
      destruct (IHA Γ (wA1, wA1')) as [TA hAl].
      assert (hBB : [Γ |-[al] B ≅ B']) by (eapply IHB; split; [exact hB|exact hB']).
      assert (wt : well_typed (ta := de) Γ t) by (eexists; exact ht).
      assert (wt' : well_typed (ta := de) Γ t') by (eexists; exact ht').
      destruct (IHt Γ (wt, wt')) as [Tt htl].
      destruct (ut_neu_any _ _ _ _ htl wt wt') as [Tt' htl'].
      eexists; eapply neuCastLAlg; [exact wc|exact wc'|exact wA|exact wA'
        |exact (ut_neu_U _ _ _ _ hAl wA1' hAU)|exact hBB|exact htl'].
    - intros * hhA hhA' _ [IHA _] wB wB' _ IHB _ [_ IHt] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; split; [exact hA|exact hA']).
      assert (hAd : [Γ |-[de] A ≅ A']) by now eapply algo_conv_sound_ty.
      assert (hBU : [Γ |-[de] B : U]) by now eapply neu_type_univ.
      assert (hBU' : [Γ |-[de] B' : U]) by now eapply neu_type_univ.
      assert (wB1 : well_typed (ta := de) Γ B) by (eexists; exact hBU).
      assert (wB1' : well_typed (ta := de) Γ B') by (eexists; exact hBU').
      destruct (IHB Γ (wB1, wB1')) as [TB hBl].
      assert (htt : [Γ |-[al] t ≅ t' : A]).
      { eapply IHt; split; [exact ht|].
        eapply wfTermConv; [exact ht'|now eapply TypeSym]. }
      eexists; eapply neuCastRAlg; [exact hhA|exact hhA'|exact hAA|exact wB|exact wB'
        |exact (ut_neu_U _ _ _ _ hBl wB1' hBU)|exact htt].
    - intros * hhA hhB hAB hhA' hhB' hAB' _ [IHA _] _ [IHB _] _ [_ IHt] Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert (hAA : [Γ |-[al] A ≅ A']) by (eapply IHA; split; [exact hA|exact hA']).
      assert (hAd : [Γ |-[de] A ≅ A']) by now eapply algo_conv_sound_ty.
      assert (hBB : [Γ |-[al] B ≅ B']) by (eapply IHB; split; [exact hB|exact hB']).
      assert (htt : [Γ |-[al] t ≅ t' : A]).
      { eapply IHt; split; [exact ht|].
        eapply wfTermConv; [exact ht'|now eapply TypeSym]. }
      eexists; eapply neuCastHeadAlg; [exact hhA|exact hhB|exact hAB|exact hhA'|exact hhB'
        |exact hAB'|exact hAA|exact hBB|exact htt].
    - intros * _ [IHS _] _ [IHS2 _] _ IHt Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert (h1 : [Γ |-[al] tSigW gr A B ≅ tSigW gr A' B']) by (eapply IHS; split; [exact hA|exact hA']).
      assert (h2 : [Γ |-[al] tSigW gr C D ≅ tSigW gr C' D']) by (eapply IHS2; split; [exact hB|exact hB']).
      assert (wt : well_typed (ta := de) Γ t) by (eexists; exact ht).
      assert (wt' : well_typed (ta := de) Γ t') by (eexists; exact ht').
      destruct (IHt Γ (wt, wt')) as [Tt htl].
      destruct (ut_neu_any _ _ _ _ htl wt wt') as [Tt' htl'].
      eexists; eapply neuCastSigWAlg; [exact h1|exact h2|exact htl'].
    - intros * _ [IHS _] _ [IHS2 _] _ IHt Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert (h1 : [Γ |-[al] tList A ≅ tList A']) by (eapply IHS; split; [exact hA|exact hA']).
      assert (h2 : [Γ |-[al] tList C ≅ tList C']) by (eapply IHS2; split; [exact hB|exact hB']).
      assert (wt : well_typed (ta := de) Γ t) by (eexists; exact ht).
      assert (wt' : well_typed (ta := de) Γ t') by (eexists; exact ht').
      destruct (IHt Γ (wt, wt')) as [Tt htl].
      destruct (ut_neu_any _ _ _ _ htl wt wt') as [Tt' htl'].
      eexists; eapply neuCastListAlg; [exact h1|exact h2|exact htl'].
    - intros * _ [IHS _] _ [IHS2 _] _ IHt Γ Hw.
      pose proof Hw as [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert (h1 : [Γ |-[al] tId A x y ≅ tId A' x' y']) by (eapply IHS; split; [exact hA|exact hA']).
      assert (h2 : [Γ |-[al] tId C u v ≅ tId C' u' v']) by (eapply IHS2; split; [exact hB|exact hB']).
      assert (wt : well_typed (ta := de) Γ t) by (eexists; exact ht).
      assert (wt' : well_typed (ta := de) Γ t') by (eexists; exact ht').
      destruct (IHt Γ (wt, wt')) as [Tt htl].
      destruct (ut_neu_any _ _ _ _ htl wt wt') as [Tt' htl'].
      eexists; eapply neuCastIdAlg; [exact h1|exact h2|exact htl'].
    (* Stage OB: Cast-Refl on neutrals. *)
    - intros * wc _ [IHAB _] _ IHt Γ Hw.
      pose proof Hw as [[? hl] wu].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      assert (wt : well_typed (ta := de) Γ t) by (eexists; exact ht).
      destruct (IHt Γ (wt, wu)) as [Tt htl].
      assert (hAB : [Γ |-[al] A ≅ B]) by (eapply IHAB; split; [exact hA|exact hB]).
      eexists; eapply neuCastReflLAlg; [exact wc|exact hAB|exact htl].
    - intros * wc _ [IHAB _] _ IHt Γ Hw.
      pose proof Hw as [wu [? hr]].
      eapply termGen' in hr as (?&[-> hA hB he ht]&_).
      assert (wt : well_typed (ta := de) Γ t) by (eexists; exact ht).
      destruct (IHt Γ (wu, wt)) as [Tt htl].
      assert (hAB : [Γ |-[al] A ≅ B]) by (eapply IHAB; split; [exact hA|exact hB]).
      eexists; eapply neuCastReflRAlg; [exact wc|exact hAB|exact htl].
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
    [Γ |-[ de ] hr ≅ hr' : P[(reflAt A x) .: x..]] ->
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
    (** Stage OB: this is the neutral part of [uconv_sound_decl], which also covers the stuck
      equalities and casts; upstream proved it again rule by rule. *)
    destruct uconv_sound_decl as (_ & _ & H).
    split; [easy|split; [easy|exact H]].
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