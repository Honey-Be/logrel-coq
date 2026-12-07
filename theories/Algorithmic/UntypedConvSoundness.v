(** * LogRel.Algorithmic.UntypedConvSoundness: untyped conversion implies declarative typing. *)

From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties.
From LogRel.Algorithmic Require Import Bundled.

Import DeclarativeTypingProperties AlgorithmicTypedConvData AlgorithmicTypingData.

(** ** Relation to weak-head normal forms *)

Section UAlgoConvWh.

  Let PEq (A B : term) := True.
  Let PNeEq (m n : term) := 
    whne m × whne n.
  Let PRedEq (t u : term) := 
    whnf t × whnf u.

  Theorem algo_uconv_wh :
    UAlgoConvInductionConcl PEq PRedEq PNeEq.
  Proof.
    subst PEq PRedEq PNeEq ; cbn.
    apply UAlgoConvInduction.
    all: intros ; prod_splitter ; prod_hyp_splitter.
    all: first [assumption | now constructor | now eapply isPrfHead_whnf
      | now (eapply whne_tCastSigW; [apply PeanoNat.Nat.eqb_refl|])].
  Qed.

End UAlgoConvWh.

Notation "[ A ≅ B ]" := (UConvAlg A B).
Notation "[ A ≅h B ]" := (UConvRedAlg A B).
Notation "[ m ~ n ]" := (UConvNeuAlg m n).

(** ** Extra preservation lemmas for untyped conversion *)

Section PremisePreserve.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!TypeReductionComplete de}.

  Lemma LamCongUAlg_prem0_red {gr} Γ T A t A' t' :
    [Γ |-[ de ] tLambda gr A t : T] × [Γ |-[ de ] tLambda gr A' t' : T] ->
    ∑ A'' B, [× [T ⤳* tProd gr A'' B], [Γ ,, A'' |-[de] t : B] & [Γ ,, A'' |-[de] t' : B]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' [? [[B' [->]] Hconv']]%termGen'].
    eapply red_compl_prod_l in Hconv as (A''&B''&[Hred]).
    edestruct (prod_ty_inj (gr:=gr) (gr':=gr)).
    {
     etransitivity ; tea.
     now eapply RedConvTyC.
    }

    do 2 eexists ; split.
    - now eapply redty_sound.
    - now econstructor ; [eapply stability1|..] ; cycle 1.
    - now econstructor ; [eapply stability1|..].
  Qed.

  Lemma LamCongUAlg_prem0 {gr} Γ T A t A' t' :
    [Γ |-[ de ] tLambda gr A t : T] × [Γ |-[ de ] tLambda gr A' t' : T] ->
    ∑ B, [× [Γ ,, A |-[de] t : B], [Γ ,, A |- t' : B] & [Γ |-[de] tProd gr A B ≅ T]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' [? [[B' [->]] Hconv']]%termGen'].
    edestruct (prod_ty_inj (gr:=gr) (gr':=gr)).
    {
     etransitivity ; [..|symmetry] ; [eapply Hconv'|eapply Hconv].
    }

    eexists ; split ; tea.
    econstructor ; tea.
    now eapply stability1.
  Qed.

  Lemma LamCongUAlg_concl {gr} Γ T A t A' t' B :
    [Γ |-[ de ] tLambda gr A t : T] × [Γ |-[ de ] tLambda gr A' t' : T] ->
    [Γ ,, A |-[de] t ≅ t' : B] ->
    [Γ |-[de] tProd gr A B ≅ T] ->
    [Γ |-[de] tLambda gr A t ≅ tLambda gr A' t' : T].
  Proof.
    intros [[? []]%LamCongUAlg_prem0 [_ Ht']]%dup ??.
    econstructor ; tea.
    econstructor ; tea.
    2: constructor.
    1-2: eapply prod_ty_inv ; boundary.
    eapply termGen' in Ht' as (?&[? [->]]&?).
    eapply prod_ty_inj.
    etransitivity ; tea.
    now symmetry.
  Qed.

  Lemma LamNeUAlg_prem0_red {gr} Γ T A t n' :
    [Γ |-[ de ] tLambda gr A t : T] × [Γ |-[ de ] n' : T] ->
    ∑ A'' B, [× [T ⤳* tProd gr A'' B], [Γ ,, A'' |- t : B] & [Γ ,, A'' |- eta_expand gr n' : B]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' Hn].
    eapply red_compl_prod_l in Hconv as (A''&B''&[Hred]).
    do 2 eexists ; split.

    - now eapply redty_sound.
    - now econstructor ; [eapply stability1 |..].
    - eapply typing_eta' ; econstructor ; tea.
      now eapply RedConvTyC.
  Qed.

  Lemma LamNeUAlg_prem0 {gr} Γ T A t n' :
    [Γ |-[ de ] tLambda gr A t : T] × [Γ |-[ de ] n' : T] ->
    ∑ B, [× [Γ ,, A |-[de] t : B], [Γ ,, A |- eta_expand gr n' : B] & [Γ |-[de] tProd gr A B ≅ T]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' ?].

    eexists ; split ; tea.
    eapply typing_eta'.
    now econstructor.
  Qed.

  Lemma LamNeUAlg_concl {gr} Γ T A t n' B :
    [Γ |-[ de ] tLambda gr A t : T] × [Γ |-[ de ] n' : T] ->
    [Γ ,, A |-[de] t ≅ eta_expand gr n' : B] ->
    [Γ |-[de] tProd gr A B ≅ T] ->
    [Γ |-[de] tLambda gr A t ≅ n' : T].
  Proof.
    intros [[? []]%LamNeUAlg_prem0 [_ Ht']]%dup ??.
    econstructor ; tea.
    etransitivity.
    2: eapply TermFunEta ; refold ; now econstructor.
    econstructor ; tea.
    2-3: constructor.
    all: eapply prod_ty_inv ; boundary.
  Qed.

  Lemma NeLamUAlg_prem0_red {gr} Γ T n A' t' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tLambda gr A' t' : T] ->
    ∑ A'' B, [× [T ⤳* tProd gr A'' B], [Γ ,, A'' |- eta_expand gr n : B] & [Γ ,, A'' |- t' : B]].
  Proof.
    intros [Hn [? [[B [->]] Hconv]]%termGen'].
    eapply red_compl_prod_l in Hconv as (A''&B''&[Hred]).
    do 2 eexists ; split.

    - now eapply redty_sound.
    - eapply typing_eta' ; econstructor ; tea.
      now eapply RedConvTyC.
    - now econstructor ; [eapply stability1 | ..].
  Qed.

  Lemma NeLamUAlg_prem0 {gr} Γ T n A' t' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tLambda gr A' t' : T] ->
    ∑ B, [× [Γ ,, A' |-[de] eta_expand gr n : B], [Γ ,, A' |- t' : B] & [Γ |-[de] tProd gr A' B ≅ T]].
  Proof.
    intros [? [? [[B [->]] Hconv]]%termGen'].

    eexists ; split ; tea.
    eapply typing_eta'.
    now econstructor.
  Qed.

  Lemma NeLamUAlg_concl {gr} Γ T n A' t' B :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tLambda gr A' t' : T] ->
    [Γ ,, A' |-[de] eta_expand gr n ≅ t' : B] ->
    [Γ |-[de] tProd gr A' B ≅ T] ->
    [Γ |-[de] n ≅ tLambda gr A' t' : T].
  Proof.
    intros [[? []]%NeLamUAlg_prem0 [Ht _]]%dup ??.
    econstructor ; tea.
    etransitivity.
    1: symmetry ; eapply TermFunEta ; refold ; now econstructor.
    econstructor ; tea.
    2-3: constructor.
    all: eapply prod_ty_inv ; boundary.
  Qed.

  Lemma PairCongUAlg_prem0_red {gr} Γ T A B p q A' B' p' q' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    ∑ A'' B'', [T ⤳* tSig gr A'' B''] × ([Γ |- p : A''] × [Γ |- p' : A'']).
  Proof.
    intros [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'].
    eapply red_compl_sig_l in Hconv as (A''&B''&[Hred]).

    edestruct (sig_ty_inj (gr:=gr) (gr':=gr)).
    {
      etransitivity ; tea.
      now eapply RedConvTyC.
    }
    do 2 eexists ; split ; [..|split].
    - now eapply redty_sound.
    - now econstructor.
    - now econstructor.
  Qed.

  Lemma PairCongUAlg_prem1_red {gr} Γ A B p q A' B' p' q' A'' B'' T :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [T ⤳* tSig gr A'' B''] ->
    [Γ |-[de] p ≅ p' : A''] ->
    [Γ |- q : B''[(tFst gr (tPair gr A B p q))..]] × [Γ |- q' : B''[(tFst gr (tPair gr A B p q))..]].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'] ? ?.
    eapply (TypeTrans (B := T)), sig_ty_inj in Hconv as [].
    2: eapply RedConvTyC, subject_reduction_type ; boundary.
    eapply (TypeTrans (B := T)), sig_ty_inj in Hconv' as [].
    2: eapply RedConvTyC, subject_reduction_type ; boundary.
    
    assert [Γ |-[de] p' : A]
      by (econstructor ; tea ; etransitivity ; tea ; now symmetry).
    assert [Γ |-[ de ] p ≅ tFst gr (tPair gr A B p q) : A] by
      (econstructor ; symmetry ; now econstructor).

    split.
    all: econstructor ; tea.
    all: eapply typing_subst1 ; tea.
    etransitivity.
    all: eapply TermConv ; refold ; tea.
    3: etransitivity ; tea.
    all: now symmetry.
  Qed.

  Lemma PairCongUAlg_prem0 {gr} Γ T A B p q A' B' p' q' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [Γ |- p : A] × [Γ |- p' : A].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'].
    split ; tea.
    econstructor ; tea.
    eapply sig_ty_inj.
    etransitivity ; tea.
    now symmetry.
  Qed.

  Lemma PairCongUAlg_prem1 {gr} Γ T A B p q A' B' p' q' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [Γ |-[de] p ≅ p' : A] ->
    [Γ |- q : B[p..]] × [Γ |- q' : B[p..]].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'].
    split ; tea.
    econstructor ; tea.
    symmetry.
    eapply typing_subst1 ; tea.
    eapply sig_ty_inj.
    etransitivity ; tea.
    now symmetry.
  Qed.

  Lemma PairCongUAlg_concl {gr} Γ T A B p q A' B' p' q' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [Γ |-[de] p ≅ p' : A] ->
    [Γ |-[de] q ≅ q' : B[p..]] ->
    [Γ |-[de] tPair gr A B p q ≅ tPair gr A' B' p' q' : T].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'] ??.
    econstructor.
    2: apply Hconv.
    econstructor ; tea.
    1: constructor ; boundary.
    all: eapply sig_ty_inj.
    all: etransitivity ; tea.
    all: now symmetry.
  Qed.

  Lemma PairNeUAlg_prem0_red {gr} Γ T A B p q n' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] n' : T] ->
    ∑ A'' B'', [T ⤳* tSig gr A'' B''] × ([Γ |- p : A''] × [Γ |- tFst gr n' : A'']).
  Proof.
    intros [[? [[->] [Hconv Hconv']%dup]]%termGen' ?].
    eapply red_compl_sig_l in Hconv as (?&?&[Hred]).
    
    do 2 eexists ; split ; [..|split].
    - now eapply redty_sound.
    - now econstructor.
    - do 2 econstructor ; tea.
      now eapply RedConvTyC.
  Qed.

  Lemma PairNeUAlg_prem1_red {gr} Γ A B p q n' A'' B'' T :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] n' : T] ->
    [T ⤳* tSig gr A'' B''] ->
    [Γ |-[de] p ≅ tFst gr n' : A''] ->
    [Γ |- q : B''[(tFst gr (tPair gr A B p q))..]] × [Γ |- tSnd gr n' : B''[(tFst gr (tPair gr A B p q))..]].
  Proof.
    intros * [[? [[->] Hconv]]%termGen'?] ? ?.

    assert [Γ |-[de] T ≅ tSig gr A'' B''] by
      (eapply RedConvTyC, subject_reduction_type ; boundary).
    eapply (TypeTrans (B := T)), sig_ty_inj in Hconv as [] ; tea.
    
    assert [Γ |-[ de ] p ≅ tFst gr (tPair gr A B p q) : A] by
      (econstructor ; symmetry ; now econstructor).

    split.
    - econstructor ; tea.
      now eapply typing_subst1.
    - econstructor.
      1: now do 2 econstructor.
      eapply typing_subst1.
      2: constructor ; boundary.
      etransitivity ; tea.
      econstructor.
      all: now symmetry.
  Qed.

  Lemma PairNeUAlg_prem0 {gr} Γ T A B p q n' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] n' : T] ->
    [Γ |- p : A] × [Γ |- tFst gr n' : A].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' ?].
    split ; tea.
    do 2 (econstructor ; tea).
    now symmetry.
  Qed.

  Lemma PairNeUAlg_prem1 {gr} Γ T A B p q n' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] n' : T] ->
    [Γ |-[de] p ≅ tFst gr n' : A] ->
    [Γ |- q : B[p..]] × [Γ |- tSnd gr n' : B[p..]].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' ?].
    split ; tea.
    econstructor ; tea.
    1: do 2 (econstructor ; tea).
    1: now symmetry.
    symmetry.
    eapply typing_subst1 ; tea.
    constructor.
    eapply sig_ty_inv.
    boundary.
  Qed.

  Lemma PairNeUAlg_concl {gr} Γ T A B p q n' :
    [Γ |-[ de ] tPair gr A B p q : T] × [Γ |-[ de ] n' : T] ->
    [Γ |-[de] p ≅ tFst gr n' : A] ->
    [Γ |-[de] q ≅ tSnd gr n' : B[p..]] ->
    [Γ |-[de] tPair gr A B p q ≅ n' : T].
  Proof.
    intros * [[? [[->] Hconv]]%termGen' ?] ??.
    econstructor ; tea.
    etransitivity.
    2: do 2 (econstructor ; tea) ; now symmetry.
    econstructor ; eauto.
    all: eapply sig_ty_inj.
    all: etransitivity ; tea.
    all: now symmetry.
  Qed.

  Lemma NePairUAlg_prem0_red {gr} Γ T n A' B' p' q' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    ∑ A'' B'', [T ⤳* tSig gr A'' B''] × ([Γ |- tFst gr n : A''] × [Γ |- p' : A'']).
  Proof.
    intros [? [? [[->] [Hconv Hconv']%dup]]%termGen'].
    eapply red_compl_sig_l in Hconv as (?&?&[Hred]).
    do 2 eexists ; split ; [..|split].
    - now eapply redty_sound.
    - do 2 econstructor ; tea.
      now eapply RedConvTyC.
    - now econstructor.
  Qed.

  Lemma NePairUAlg_prem1_red {gr} Γ n A' B' p' q' A'' B'' T :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [T ⤳* tSig gr A'' B''] ->
    [Γ |-[de] tFst gr n ≅ p' : A''] ->
    [Γ |- tSnd gr n : B''[(tFst gr n)..]] × [Γ |- q' : B''[(tFst gr n)..]].
  Proof.
    intros * [? [? [[->] Hconv]]%termGen'] ? ?.

    assert [Γ |-[de] T ≅ tSig gr A'' B''] by
      (eapply RedConvTyC, subject_reduction_type ; boundary).
    eapply (TypeTrans (B := T)), sig_ty_inj in Hconv as [] ; tea.

    split.
    - now do 2 econstructor.
    - econstructor ; tea.
      eapply typing_subst1 ; tea.
      econstructor.
      all: now symmetry.
  Qed.

  Lemma NePairUAlg_prem0 {gr} Γ T n A' B' p' q' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [Γ |- tFst gr n : A'] × [Γ |- p' : A'].
  Proof.
    intros * [? [? [[->] Hconv]]%termGen'].
    split ; tea.
    do 2 (econstructor ; tea).
    now symmetry.
  Qed.

  Lemma NePairUAlg_prem1 {gr} Γ T n A' B' p' q' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [Γ |-[de] tFst gr n ≅ p' : A'] ->
    [Γ |- tSnd gr n : B'[p'..]] × [Γ |- q' : B'[p'..]].
  Proof.
    intros * [? [? [[->] Hconv]]%termGen'].
    split ; tea.
    econstructor ; tea.
    1: do 2 (econstructor ; tea).
    1: now symmetry.
    eapply typing_subst1 ; tea.
    constructor.
    eapply sig_ty_inv.
    boundary.
  Qed.

  Lemma NePairUAlg_concl {gr} Γ T n A' B' p' q' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tPair gr A' B' p' q' : T] ->
    [Γ |-[de] tFst gr n ≅ p' : A'] ->
    [Γ |-[de] tSnd gr n ≅ q' : B'[p'..]] ->
    [Γ |-[de] n ≅ tPair gr A' B' p' q' : T].
  Proof.
    intros * [? [? [[->] Hconv]]%termGen'] ??.
    econstructor ; tea.
    symmetry.
    etransitivity.
    2: do 2 (econstructor ; tea) ; now symmetry.
    econstructor ; eauto.
    5-6: now symmetry. 
    all: eapply sig_ty_inj.
    all: etransitivity ; tea.
    all: now symmetry.
  Qed.

  Lemma AppCongUAlg_bridge {gr} Γ T m n t u :
    [Γ |-[de] m ~ n : T] ->
    well_typed Γ (tApp gr m t) × well_typed Γ (tApp gr n u) ->
    ∑ A B,
      [Γ |-[de] T ≅ tProd gr A B] ×
      [Γ |-[ de ] m ~ n : tProd gr A B].
  Proof.
    intros Hal [[? [? [(A&B&[-> Hm])]]%termGen'] [? [? [(A'&B'&[->])]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    do 2 eexists ; split ; tea.
    now econstructor.
  Qed.

  Lemma NatElimCongUAlg_bridge {gp gq} Γ T P hz hs n P' hz' hs' n' :
    [Γ |-[de] n ~ n' : T] ->
    well_typed Γ (tNatElim gp gq P hz hs n) × well_typed Γ (tNatElim gp gq P' hz' hs' n') ->
    [Γ |-[de] T ≅ tNat] × [Γ |-[ de ] n ~ n' : tNat].
  Proof.
    intros ? [[? [? [[-> ??? Hn]]]%termGen'] [? [? [[->]]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    split ; tea.
    now econstructor.
  Qed.

  Lemma EmptyElimCongUAlg_bridge Γ T P n P' n' :
    [Γ |-[de] n ~ n' : T] ->
    well_typed Γ (tEmptyElim P n) × well_typed Γ (tEmptyElim P' n') ->
    [Γ |-[de] T ≅ tEmpty] × [Γ |-[ de ] n ~ n' : tEmpty].
  Proof.
    intros ? [[? [? [[-> ? Hn]]]%termGen'] [? [? [[->]]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    split ; tea.
    now econstructor.
  Qed.

  Lemma FstCongUAlg_bridge {gr} Γ T m n :
    [Γ |-[de] m ~ n : T] ->
    well_typed Γ (tFst gr m) × well_typed Γ (tFst gr n) ->
    ∑ A B, [Γ |-[de] T ≅ tSig gr A B] × [Γ |-[ de ] m ~ n : tSig gr A B].
  Proof.
    intros Hal [[? [? [(A&B&[-> Hm])]]%termGen'] [? [? [(A'&B'&[->])]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    do 2 eexists ; split ; tea.
    now econstructor.
  Qed.

  Lemma SndCongUAlg_bridge {gr} Γ T m n :
    [Γ |-[de] m ~ n : T] ->
    well_typed Γ (tSnd gr m) × well_typed Γ (tSnd gr n) ->
    ∑ A B, [Γ |-[de] T ≅ tSig gr A B] × [Γ |-[ de ] m ~ n : tSig gr A B].
  Proof.
    intros Hal [[? [? [(A&B&[-> Hm])]]%termGen'] [? [? [(A'&B'&[->])]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    do 2 eexists ; split ; tea.
    now econstructor.
  Qed.

  Lemma IdElimCongUAlg_bridge Γ T A x P hr y e A' x' P' hr' y' e' :
    [Γ |-[de] e ~ e' : T] ->
    well_typed Γ (tIdElim A x P hr y e) × well_typed Γ (tIdElim A' x' P' hr' y' e') ->
    ∑ A'' x'' y'', [Γ |-[de] T ≅ tId A'' x'' y''] × [Γ |-[ de ] e ~ e' : tId A'' x'' y''].
  Proof.
    intros Hal [[? [? [[-> ????? He]]]%termGen'] [? [? [[->]]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    do 3 eexists ; split ; tea.
    now econstructor.
  Qed.

  Lemma PairWCongUAlg_retype {gr} Γ T A B a b A' B' a' b' :
    [Γ |-[ de ] tPairW gr A B a b : T] × [Γ |-[ de ] tPairW gr A' B' a' b' : T] ->
    [Γ |-[de] tSigW gr A B ≅ T] ×
    ([Γ |-[ de ] tPairW gr A B a b : tSigW gr A B] × [Γ |-[ de ] tPairW gr A' B' a' b' : tSigW gr A B]).
  Proof.
    intros [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'].
    split; [tea|split].
    - now econstructor.
    - eapply wfTermConv; [now econstructor|].
      eapply TypeTrans; [exact Hconv'|now eapply TypeSym].
  Qed.

  Lemma ProdRecCongUAlg_bridge {r gr} Γ T C n u C' n' u' :
    [Γ |-[de] n ~ n' : T] ->
    well_typed Γ (tProdRec r gr C n u) × well_typed Γ (tProdRec r gr C' n' u') ->
    ∑ A B, [Γ |-[de] T ≅ tSigW gr A B] × [Γ |-[ de ] n ~ n' : tSigW gr A B].
  Proof.
    intros Hal [[? [? [(A&B&[-> ??? Hn ?])]]%termGen'] [? [? [(A'&B'&[->])]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    do 2 eexists ; split ; tea.
    now econstructor.
  Qed.

  Lemma NilCongUAlg_retype Γ T A A' :
    [Γ |-[ de ] tNil A : T] × [Γ |-[ de ] tNil A' : T] ->
    [Γ |-[de] tList A ≅ T] × ([Γ |-[ de ] tNil A : tList A] × [Γ |-[ de ] tNil A' : tList A]).
  Proof.
    intros [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'].
    split; [tea|split].
    - now econstructor.
    - eapply wfTermConv; [now econstructor|].
      eapply TypeTrans; [exact Hconv'|now eapply TypeSym].
  Qed.

  Lemma ConsCongUAlg_retype Γ T A hd tl A' hd' tl' :
    [Γ |-[ de ] tCons A hd tl : T] × [Γ |-[ de ] tCons A' hd' tl' : T] ->
    [Γ |-[de] tList A ≅ T] × ([Γ |-[ de ] tCons A hd tl : tList A] × [Γ |-[ de ] tCons A' hd' tl' : tList A]).
  Proof.
    intros [[? [[->] Hconv]]%termGen' [? [[->] Hconv']]%termGen'].
    split; [tea|split].
    - now econstructor.
    - eapply wfTermConv; [now econstructor|].
      eapply TypeTrans; [exact Hconv'|now eapply TypeSym].
  Qed.

  Lemma ListElimCongUAlg_bridge {gp gq gr} Γ T A P hn hc n A' P' hn' hc' n' :
    [Γ |-[de] n ~ n' : T] ->
    well_typed Γ (tListElim gp gq gr A P hn hc n) × well_typed Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    ∑ A'', [Γ |-[de] T ≅ tList A''] × [Γ |-[ de ] n ~ n' : tList A''].
  Proof.
    intros Hal [[? [? [[-> ???? Hn]]]%termGen'] [? [? [[->]]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    eexists ; split ; tea.
    now econstructor.
  Qed.

End PremisePreserve.

(** ** Untyped algorithmic conversion implies declarative conversion *)

Section UConvSound.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  (** A canonical proof has a proof type. *)
  Lemma prfHead_ty Γ t A : isPrfHead t -> [Γ |-[de] t : A] -> ∑ P, [Γ |-[de] tPrf P ≅ A].
  Proof.
    intros [] h.
    - eapply termGen' in h as (?&(?&[-> ???])&Hc); eexists; exact Hc.
    - eapply termGen' in h as (?&(?&?&[-> ????])&Hc); eexists; exact Hc.
    - eapply termGen' in h as (?&[-> ??]&Hc); eexists; exact Hc.
    - eapply termGen' in h as (?&[-> ?]&Hc); eexists; exact Hc.
    - eapply termGen' in h as (?&[-> ??????]&Hc); eexists; exact Hc.
  Qed.

  (** Stage OB: helpers for the stuck equalities and casts. *)
  Lemma neu_type_univ Γ A : [Γ |-[de] A] -> whne A -> [Γ |-[de] A : U].
  Proof.
    intros h w; inversion h; subst; refold; try solve [inversion w]; assumption.
  Qed.

  Lemma neu_ih_at_l Γ m n T' :
    (∑ T, [Γ |-[de] m ~ n : T]) -> [Γ |-[de] m : T'] -> [Γ |-[de] m ~ n : T'].
  Proof.
    intros [T h] ht.
    eapply neuConvConv; [exact h|].
    destruct (conv_neu_typing_unique _ _ _ _ h) as [_ hl _].
    now eapply hl.
  Qed.

  Lemma neu_ih_at_r Γ m n T' :
    (∑ T, [Γ |-[de] m ~ n : T]) -> [Γ |-[de] n : T'] -> [Γ |-[de] m ~ n : T'].
  Proof.
    intros [T h] ht.
    eapply neuConvConv; [exact h|].
    now eapply conv_neu_typing.
  Qed.

  Lemma pairW_gr Γ g A0 B0 a b gr A B :
    [Γ |-[de] tPairW g A0 B0 a b : tSigW gr A B] -> g = gr.
  Proof.
    intros (?&[-> ????]&hc)%termGen'.
    unshelve eapply ty_conv_inj in hc; try constructor.
    cbn in hc; now destruct hc.
  Qed.

  Lemma uconv_sound_decl :
    UAlgoConvInductionConcl
      (fun t u => 
        (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> [Γ |-[de] t ≅ u]) ×
        (forall Γ A, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> [Γ |-[de] t ≅ u : A]))

      (fun t u =>
        (forall Γ, [Γ |-[de] t] × [Γ |-[de] u] -> [Γ |-[de] t ≅ u]) ×
        (forall Γ A, [Γ |-[de] t : A] × [Γ |-[de] u : A] -> [Γ |-[de] t ≅ u : A]))

      (fun m n =>
        forall Γ, well_typed Γ m × well_typed Γ n ->
        ∑ A, [Γ |-[de] m ~ n : A]).
  
  Proof.
    apply UAlgoConvInduction.

    - intros * Ht Hu Ht' [Hty Htm].
      split.
      + intros * [Hconcl]%dup.
        eapply typeConvRed_prem2 in Hconcl ; tea.
        now eapply typeConvRed_concl ; eauto.

      + intros * [Hconcl]%dup.
        eapply termConvRed_prem3 in Hconcl ; tea.
        2: reflexivity.
        eapply termConvRed_concl ; eauto.
        reflexivity.

    - split.
      + now econstructor.
      + intros * [[? [[] ]]%termGen' _].

    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typePiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, typePiCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.

      + intros * [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        econstructor ; tea.
        eapply termPiCongAlg_concl.
        2: eapply IHB_tm, termPiCongAlg_prem1.
        1-2: eapply IHA_tm, termPiCongAlg_prem0.
        all: split ; now eapply ty_conv.
        
    - split.
      1: now constructor.
      intros * [].
      now constructor.

    - split.
      
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [].
        now constructor.

    - intros * ? [? IH].
      split.
    
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconcl [Hty]]%dup.
        
        eapply termGen' in Hty as (?&[->]&?) ; tea.
        econstructor ; tea.
        eapply termSuccCongAlg_concl.
        1: eapply IH, termSuccCongAlg_prem0.
        all: split ; now eapply ty_conv.

    - split.
      1: now econstructor.
      intros * [].
      now constructor.

    - intros * ? [].
      split.
    
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconv]%dup.
        eapply LamCongUAlg_prem0 in Hconv as (?&[]).
        eapply LamCongUAlg_concl ; eauto.

    - intros * ?? [].
      split.
    
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconv]%dup.
        eapply LamNeUAlg_prem0 in Hconv as (?&[]).
        eapply LamNeUAlg_concl ; eauto.

    - intros * ?? [].
      split.
    
      + intros * [_ Hz%type_isType].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconv]%dup.
        eapply NeLamUAlg_prem0 in Hconv as (?&[]).
        eapply NeLamUAlg_concl ; eauto.

    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typeSigCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, typeSigCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.

      + intros * [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        econstructor ; tea.
        eapply termSigCongAlg_concl.
        2: eapply IHB_tm, termSigCongAlg_prem1.
        1-2: eapply IHA_tm, termSigCongAlg_prem0.
        all: split ; now eapply ty_conv.

    - intros * Hp [_ IHp] Hq [_ IHq].
      split.

      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconcl ?]%dup.
        eapply PairCongUAlg_concl ; tea.
        2:eapply IHq, PairCongUAlg_prem1 ; tea.
        all: now eapply IHp, PairCongUAlg_prem0.

    - intros * ? Hp [_ IHp] Hq [_ IHq].
      split.

      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconcl ?]%dup.
        eapply PairNeUAlg_concl ; tea.
        2:eapply IHq, PairNeUAlg_prem1 ; tea.
        all: now eapply IHp, PairNeUAlg_prem0.

    - intros * ? Hp [_ IHp] Hq [_ IHq].
      split.

      + intros * [_ Hz%type_isType].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconcl ?]%dup.
        eapply NePairUAlg_concl ; tea.
        2:eapply IHq, NePairUAlg_prem1 ; tea.
        all: now eapply IHp, NePairUAlg_prem0.
        
    - intros * HA [IHA_ty IHA_tm] Hx [_ IHx_tm] Hy [_ IHy_tm].
      split.

      + intros ? [Hconcl]%dup.
        eapply typeIdCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty in Hpre0 as [Hpost0]%dup; eauto.
        eapply typeIdCongAlg_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto. 
        eapply IHx_tm, typeIdCongAlg_prem2 in Hpre1 as [Hpre2]%dup; eauto.
        now econstructor.

      + intros * [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&?) ; tea.
        econstructor ; tea.
        eapply termIdCongAlg_concl.
        3: eapply IHy_tm, termIdCongAlg_prem2.
        2,4: eapply IHx_tm, termIdCongAlg_prem1.
        1,2,4,6: eapply IHA_tm, termIdCongAlg_prem0.
        all: split ; now eapply ty_conv.

    - split.
  
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [[[? [[->] Hconv]]%termGen'] ?]%dup.
        econstructor ; tea.
        eapply termIdReflCong_concl.
        split ; now eapply ty_conv.

    - intros * HA [IHA_ty IHA_tm] HB [IHB_ty IHB_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typeSigWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty, typeSigWCongAlg_prem1 in Hpre0 ; tea.
        now econstructor.

      + intros * [Hconcl [[Hty]%dup]]%dup.

        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        econstructor ; tea.
        eapply termSigWCongAlg_concl.
        2: eapply IHB_tm, termSigWCongAlg_prem1.
        1-2: eapply IHA_tm, termSigWCongAlg_prem0.
        all: split ; now eapply ty_conv.

    - intros * Ha [_ IHa] Hb [_ IHb].
      split.

      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.

      + intros * [Hconv Hpair]%PairWCongUAlg_retype.
        eapply TermConv; [|exact Hconv].
        assert [Γ |-[de] a ≅ a' : A] by (eapply IHa, termPairWCongAlg_prem0; exact Hpair).
        eapply termPairWCongAlg_concl; [tea| |exact Hpair].
        eapply IHb, termPairWCongAlg_prem1; [tea|exact Hpair].

    - intros * HA [IHA_ty IHA_tm].
      split.
      + intros ? [Hconcl]%dup.
        eapply typeListCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
        eapply IHA_ty in Hpre0.
        now econstructor.

      + intros * [Hconcl [[Hty]%dup]]%dup.
        eapply termGen' in Hty as (?&[->]&Hconv) ; tea.
        econstructor ; tea.
        eapply termListCongAlg_concl.
        1: eapply IHA_tm, termListCongAlg_prem0.
        all: split ; now eapply ty_conv.

    - intros; split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [Hconv Hnil]%NilCongUAlg_retype.
        eapply TermConv; [|exact Hconv].
        now eapply termNilCongAlg_concl.

    - intros * Hh [_ IHh] Ht [_ IHt].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [Hconv Hcons]%ConsCongUAlg_retype.
        eapply TermConv; [|exact Hconv].
        assert [Γ |-[de] hd ≅ hd' : A] by (eapply IHh, termConsCongAlg_prem0; exact Hcons).
        eapply termConsCongAlg_concl; [tea| |exact Hcons].
        eapply IHt, termConsCongAlg_prem1; [tea|exact Hcons].

    - intros * Hconv IH.
      split.
      
      + intros * [Hconcl]%dup.
        eapply algo_uconv_wh in Hconv as [].
        eapply typeNeuConvAlg_prem2 in Hconcl; tea.
        edestruct IH ; tea.
        now eapply typeNeuConvAlg_concl.

      + intros * [Hconcl []]%dup.
        edestruct IH.
        1: split ; now eexists.
        econstructor.
        1: now eapply conv_neu_sound.
        now eapply conv_neu_typing.

    - split.
      + intros ? [h _]; now eapply TypeRefl.
      + intros * [[? [[] _]]%termGen' _].

    - intros * HP [_ IHP].
      split.
      + intros * [hP hP'].
        eapply prf_ty_inv in hP, hP'.
        eapply TypePrfCong.
        now eapply IHP.
      + intros * [[? [[-> hP] Hc]]%termGen' [? [[-> hP'] Hc']]%termGen'].
        eapply TermConv; [|exact Hc].
        eapply TermPrfCong.
        now eapply IHP.

    - intros * HA [IHA_ty _] HB [_ IHB_tm].
      split.
      + intros * [Hz%type_isType _].
        2: constructor.
        inversion Hz ; inv_whne.
      + intros * [[? [[-> hA hB] Hc]]%termGen' [? [[-> hA' hB'] Hc']]%termGen'].
        assert [Γ |-[de] A ≅ A'] as eA by now eapply IHA_ty.
        eapply TermConv; [|exact Hc].
        eapply TermPallCong; tea.
        eapply IHB_tm; split; tea.
        now eapply stability1.

    - intros * ht hu.
      split.
      + intros * [Hz%type_isType _].
        2: now eapply isPrfHead_whnf.
        destruct ht; inversion Hz; inv_whne.
      + intros * [h1 h2].
        destruct (prfHead_ty _ _ _ ht h1) as [P eP].
        assert [Γ |-[de] P : tProp] by (eapply prf_ty_inv; boundary).
        eapply TermConv; [|exact eP].
        eapply TermProofIrr; tea.
        * eapply wfTermConv; [exact h1|now eapply TypeSym].
        * eapply wfTermConv; [exact h2|now eapply TypeSym].
    - intros * [[[? (?&[? []]&?)%termGen']]]%dup.
      eexists.
      now eapply neuVarConvAlg_concl.

    - intros * Hconv IHm ? [_ IHt] * [Hconcl]%dup.

      eapply neuAppCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IHm in Hpre0 as [? [Hpost0]%dup].
      eapply AppCongUAlg_bridge in Hpost0 as (?&?&[? [Hpre1]%dup]); tea.
      eapply neuAppCongAlg_prem1, IHt in Hpre1 ; eauto.
      eexists.
      now eapply neuAppCongAlg_concl.

    - intros * ? IH ? [IHP] ? [_ IHz] ? [_ IHs] ? [Hconcl]%dup.

      eapply neuNatElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply NatElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuNatElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eapply neuNatElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHz in Hpre2 as [Hpos2]%dup ; eauto.
      eapply neuNatElimCong_prem3 in Hpos2 as [Hpre3 []]%dup ; eauto.
      eapply IHs in Hpre3 as Hpos3 ; eauto.
      eexists.
      now eapply neuNatElimCong_concl.

    - intros * ? IH ? [IHP] ? [Hconcl]%dup.

      eapply neuEmptyElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply EmptyElimCongUAlg_bridge in Hpost0 as [? [Hpost0]%dup]; eauto.
      eapply neuEmptyElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eexists.
      now eapply neuEmptyElimCong_concl.

    - intros * ? IH ? [Hconcl]%dup.

      eapply neuFstCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply FstCongUAlg_bridge in Hpost0 as (?&?&[? Hpre1]); eauto.
      eexists.
      now eapply neuFstCongAlg_concl.

    - intros * ? IH ? [Hconcl]%dup.

      eapply neuSndCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply SndCongUAlg_bridge in Hpost0 as (?&?&[? Hpre1]); eauto.
      eexists.
      now eapply neuSndCongAlg_concl.

    - intros * ? IH ? [IHP] ? [_ IHr]  ? [Hconcl]%dup.

      eapply neuIdElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply IdElimCongUAlg_bridge in Hpost0 as [? (?&?&?&[Hpost0]%dup)]; eauto.
      eapply neuIdElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eapply neuIdElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHr in Hpre2 as [Hpos2]%dup ; eauto.
      eexists.
      now eapply neuIdElimCong_concl.

    - intros * ? IH ? [IHC] ? [_ IHu] ? [Hconcl]%dup.

      eapply neuProdRecCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply ProdRecCongUAlg_bridge in Hpost0 as (?&?&[? [Hpost0]%dup]); eauto.
      eapply neuProdRecCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHC in Hpre1 as [Hpos1]%dup ; eauto.
      eapply neuProdRecCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHu in Hpre2 as [Hpos2]%dup ; eauto.
      eexists.
      now eapply neuProdRecCong_concl.

    - intros * ? IH ? [IHP] ? [_ IHhn] ? [_ IHhc] ? [Hconcl]%dup.
      eapply neuListElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
      eapply IH in Hpre0 as [? [Hpost0]%dup].
      eapply ListElimCongUAlg_bridge in Hpost0 as (?&[? [Hpost0]%dup]); eauto.
      eapply neuListElimCong_prem1 in Hpost0 as [Hpre1 []]%dup ; eauto.
      eapply IHP in Hpre1 as [Hpos1]%dup ; eauto.
      eapply neuListElimCong_prem2 in Hpos1 as [Hpre2 []]%dup ; eauto.
      eapply IHhn in Hpre2 as [Hpos2]%dup ; eauto.
      eapply neuListElimCong_prem3 in Hpos2 as [Hpre3 []]%dup ; eauto.
      eapply IHhc in Hpre3 as [Hpos3]%dup ; eauto.
      eexists.
      now eapply neuListElimCong_concl.

    - intros * HA [IHA_ty _] * [Hconcl]%dup.
      eapply neuPAbsurdCongAlg_prem0, IHA_ty in Hconcl.
      eexists; now eapply neuPAbsurdCongAlg_concl.
    (* Stage OB: stuck equalities. *)
    - intros * wA wA' _ IHA _ [_ IHa] _ [_ IHb] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA ha hb]&_).
      eapply termGen' in hr as (?&[-> hA' ha' hb']&_).
      assert (hAA : [Γ |-[de] A ~ A' : U]).
      { eapply neu_ih_at_l; [eapply IHA; split; eexists; now eapply neu_type_univ|].
        now eapply neu_type_univ. }
      assert [Γ |-[de] A' ≅ A] by (eapply TypeSym, convUniv, conv_neu_sound; tea).
      eexists; eapply neuConvEq; tea.
      + eapply IHa; split; tea; now eapply wfTermConv.
      + eapply IHb; split; tea; now eapply wfTermConv.
    - intros * _ IHa _ [_ IHb] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> _ ha hb]&_).
      eapply termGen' in hr as (?&[-> _ ha' hb']&_).
      eexists; eapply neuConvEqNatL.
      + eapply neu_ih_at_l; [eapply IHa; split; eexists; eassumption|exact ha].
      + eapply IHb; split; tea.
    - intros * _ IHb * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> _ _ hb]&_).
      eapply termGen' in hr as (?&[-> _ _ hb']&_).
      eexists; eapply neuConvEqNatZeroR.
      eapply neu_ih_at_l; [eapply IHb; split; eexists; eassumption|exact hb].
    - intros * _ [_ IHm] _ IHb * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> _ hm hb]&_).
      eapply termGen' in hr as (?&[-> _ hm' hb']&_).
      eapply obs_succ_inv in hm; eapply obs_succ_inv in hm'.
      eexists; eapply neuConvEqNatSuccR.
      + eapply IHm; split; tea.
      + eapply neu_ih_at_l; [eapply IHb; split; eexists; eassumption|exact hb].
    - intros * _ [IHA _] _ IHa _ [_ IHb] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hLA ha hb]&_).
      eapply termGen' in hr as (?&[-> hLA' ha' hb']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA; split; now eapply list_ty_inv).
      assert (hLL : [Γ |-[de] tList A ≅ tList A']) by now eapply TypeListCong.
      eexists; eapply neuConvEqListL; tea.
      + eapply neu_ih_at_l; [eapply IHa; split; eexists; eassumption|exact ha].
      + eapply IHb; split; tea.
        eapply wfTermConv; [exact hb'|now eapply TypeSym].
    - intros * _ [IHA _] _ IHb * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hLA hn hb]&_).
      eapply termGen' in hr as (?&[-> hLA' hn' hb']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA; split; now eapply list_ty_inv).
      assert (hLL : [Γ |-[de] tList A ≅ tList A']) by now eapply TypeListCong.
      eexists; eapply neuConvEqListNilR; tea.
      + eapply termNilCongAlg_concl; split; tea.
        eapply wfTermConv; [exact hn'|now eapply TypeSym].
      + eapply neu_ih_at_l; [eapply IHb; split; eexists; eassumption|exact hb].
    - intros * _ [IHA _] _ [_ IHh] _ [_ IHt] _ IHb * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hLA hc hb]&_).
      eapply termGen' in hr as (?&[-> hLA' hc' hb']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA; split; now eapply list_ty_inv).
      assert (hLL : [Γ |-[de] tList A ≅ tList A']) by now eapply TypeListCong.
      assert (hcc : [Γ |-[de] tCons A0 h t : tList A] × [Γ |-[de] tCons A0' h' t' : tList A])
        by (split; [exact hc|eapply wfTermConv; [exact hc'|now eapply TypeSym]]).
      assert [Γ |-[de] h ≅ h' : A] by (eapply IHh, termConsCongAlg_prem0; exact hcc).
      eexists; eapply neuConvEqListConsR; tea.
      + eapply termConsCongAlg_concl; [tea| |exact hcc].
        eapply IHt, termConsCongAlg_prem1; [tea|exact hcc].
      + eapply neu_ih_at_l; [eapply IHb; split; eexists; eassumption|exact hb].
    - intros * _ [IHA _] _ [IHB _] _ IHa _ [_ IHb] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hS ha hb]&_).
      eapply termGen' in hr as (?&[-> hS' ha' hb']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA, typeSigWCongAlg_prem0; split; tea).
      assert [Γ,, A |-[de] B ≅ B'] by (eapply IHB, typeSigWCongAlg_prem1; tea; split; tea).
      assert (hSS : [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B'])
        by (eapply TypeSigWCong; tea; exact (fst (sigW_ty_inv _ _ _ hS))).
      eexists; eapply neuConvEqSigWL; tea.
      + eapply neu_ih_at_l; [eapply IHa; split; eexists; eassumption|exact ha].
      + eapply IHb; split; tea.
        eapply wfTermConv; [exact hb'|now eapply TypeSym].
    - intros * _ [IHA _] _ [IHB _] _ [_ IHa1] _ [_ IHa2] _ IHb * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hS hp hb]&_).
      eapply termGen' in hr as (?&[-> hS' hp' hb']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA, typeSigWCongAlg_prem0; split; tea).
      assert [Γ,, A |-[de] B ≅ B'] by (eapply IHB, typeSigWCongAlg_prem1; tea; split; tea).
      assert (hSS : [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B'])
        by (eapply TypeSigWCong; tea; exact (fst (sigW_ty_inv _ _ _ hS))).
      assert (hp'' : [Γ |-[de] tPairW g0' A0' B0' a1' a2' : tSigW gr A B])
        by (eapply wfTermConv; [exact hp'|now eapply TypeSym]).
      pose proof (pairW_gr _ _ _ _ _ _ _ _ _ hp) as ->.
      pose proof (pairW_gr _ _ _ _ _ _ _ _ _ hp'') as ->.
      assert (hpp : [Γ |-[de] tPairW gr A0 B0 a1 a2 : tSigW gr A B]
        × [Γ |-[de] tPairW gr A0' B0' a1' a2' : tSigW gr A B]) by (split; tea).
      assert [Γ |-[de] a1 ≅ a1' : A] by (eapply IHa1, termPairWCongAlg_prem0; exact hpp).
      eexists; eapply neuConvEqSigWR; tea.
      + eapply termPairWCongAlg_concl; [tea| |exact hpp].
        eapply IHa2, termPairWCongAlg_prem1; [tea|exact hpp].
      + eapply neu_ih_at_l; [eapply IHb; split; eexists; eassumption|exact hb].
    - intros * wA wA' _ IHA _ [IHB _] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB]&_).
      eapply termGen' in hr as (?&[-> hA' hB']&_).
      eexists; eapply neuConvEqTyL.
      + eapply neu_ih_at_l; [eapply IHA; split; eexists; now eapply neu_type_univ|].
        now eapply neu_type_univ.
      + eapply IHB; split; tea.
    - intros * hhA hhA' _ [IHA _] wB wB' _ IHB * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB]&_).
      eapply termGen' in hr as (?&[-> hA' hB']&_).
      eexists; eapply neuConvEqTyR; tea.
      + eapply IHA; split; tea.
      + eapply neu_ih_at_l; [eapply IHB; split; eexists; now eapply neu_type_univ|].
        now eapply neu_type_univ.
    (* Stage OB: stuck casts. *)
    - intros * wc wc' wA wA' _ IHA _ [IHB _] _ IHt * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      eexists; eapply neuConvCastL; tea.
      + eapply neu_ih_at_l; [eapply IHA; split; eexists; now eapply neu_type_univ|].
        now eapply neu_type_univ.
      + eapply IHB; split; tea.
      + eapply neu_ih_at_l; [eapply IHt; split; eexists; eassumption|exact ht].
    - intros * hhA hhA' _ [IHA _] wB wB' _ IHB _ [_ IHt] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA; split; tea).
      eexists; eapply neuConvCastR; tea.
      + eapply neu_ih_at_l; [eapply IHB; split; eexists; now eapply neu_type_univ|].
        now eapply neu_type_univ.
      + eapply IHt; split; tea.
        eapply wfTermConv; [exact ht'|now eapply TypeSym].
    - intros * ?????? _ [IHA _] _ [IHB _] _ [_ IHt] * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      assert [Γ |-[de] A ≅ A'] by (eapply IHA; split; tea).
      eexists; eapply neuConvCastHead; tea.
      + eapply IHB; split; tea.
      + eapply IHt; split; tea.
        eapply wfTermConv; [exact ht'|now eapply TypeSym].
    - intros * _ [IHS _] _ [IHS2 _] _ IHt * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      eexists; eapply neuConvCastSigW; tea.
      + eapply IHS; split; tea.
      + eapply IHS2; split; tea.
      + eapply neu_ih_at_l; [eapply IHt; split; eexists; eassumption|exact ht].
    - intros * _ [IHS _] _ [IHS2 _] _ IHt * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      eexists; eapply neuConvCastList; tea.
      + eapply IHS; split; tea.
      + eapply IHS2; split; tea.
      + eapply neu_ih_at_l; [eapply IHt; split; eexists; eassumption|exact ht].
    - intros * _ [IHS _] _ [IHS2 _] _ IHt * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eapply termGen' in hr as (?&[-> hA' hB' he' ht']&_).
      eexists; eapply neuConvCastId; tea.
      + eapply IHS; split; tea.
      + eapply IHS2; split; tea.
      + eapply neu_ih_at_l; [eapply IHt; split; eexists; eassumption|exact ht].
    (* Stage OB: Cast-Refl on neutrals. *)
    - intros * wc _ [IHAB _] _ IHt * [[? hl] [? hr]].
      eapply termGen' in hl as (?&[-> hA hB he ht]&_).
      eexists; eapply neuConvCastReflL; tea.
      + eapply IHAB; split; tea.
      + eapply neu_ih_at_l; [eapply IHt; split; eexists; eassumption|exact ht].
    - intros * wc _ [IHAB _] _ IHt * [[? hl] [? hr]].
      eapply termGen' in hr as (?&[-> hA hB he ht]&_).
      eexists; eapply neuConvCastReflR; tea.
      + eapply IHAB; split; tea.
      + eapply neu_ih_at_r; [eapply IHt; split; eexists; eassumption|exact ht].
  Qed.

End UConvSound.