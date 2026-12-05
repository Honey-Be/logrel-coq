(** * LogRel.Checkers.Termination: the implementation always terminates on well-typed inputs. *)
From Stdlib Require Import Nat Lia Arith.
From Equations Require Import Equations.
From LogRel Require Import Syntax.All DeclarativeTyping GenericTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import NormalisationDefinition DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationConsequences.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties AlgorithmicTypingProperties.
From LogRel Require Import Utils.

From LogRel.Checkers Require Import Functions Views CtxAccessCorrectness ReductionCorrectness Soundness Completeness.
From PartialFun Require Import Monad PartialFun MonadExn.

Set Universe Polymorphism.

Import DeclarativeTypingProperties.

Section ConversionTerminates.
  Import AlgorithmicTypedConvData.
  Context
    `{!TypingSubst de}
    `{!TypeConstructorsInj de}
    `{!DeepNormalisation de}
    `{!ConvImplies de al}.

  (** Stage J: the checker compares a neutral proof with itself, whatever the other proof is.
    The induction runs on the left term only, so the right proof's self-comparison is obtained
    from completeness: algorithmic conversion is reflexive on well-typed terms, and the checker
    answers positively on algorithmic derivations ([implem_conv_complete]). *)
  Lemma prf_ne_self_graph Γ P u :
    whne u -> [Γ |-[de] u : tPrf P] ->
    ∑ U, forall v, graph _conv (ne_state;Γ;v;u;u) (success U).
  Proof.
    intros wu Hu.
    assert [Γ |-[al] u ≅ u : tPrf P] as Hal by (now eapply tm_conv_compl, TermRefl).
    inversion Hal ; subst ; refold.
    repeat match goal with H : [_ ⤳* _] |- _ =>
      eapply red_whnf in H ; [subst|now constructor] end.
    match goal with Hh : [_ |-[al] _ ≅h _ : _] |- _ => inversion Hh ; subst ; refold end.
    - match goal with H : isPosType _ |- _ => inversion H as [| | | | | | |? hn] ; inversion hn end.
    - match goal with H : whne ?x -> [_ |-[al] ?x ~ ?x ▹ ?X], w : whne ?x |- _ =>
        specialize (H w) as Hne ; exists X end.
      pose proof implem_conv_complete as Hcc ; red in Hcc.
      destruct Hcc as (_ & _ & Hc & _).
      intros v ; eapply Hc.
      econstructor ; tea.
      1: boundary.
      all: now eexists.
  Qed.

  Let PNormTy (Γ : context) (A : term) :=
    forall v B',
    [Γ |-[de] A] × [Γ |-[de] B'] ->
    domain _conv (ty_state;Γ;v;A;B').
  Let PNfTy (Γ : context) (A : term) :=
    forall v B',
    isType B' ->
    [Γ |-[de] A] × [Γ |-[de] B'] ->
    domain _conv (ty_red_state;Γ;v;A;B').
  Let PNeu (Γ : context) (A t : term) :=
    forall v u',
    whne u' ->
    well_typed (ta := de) Γ t × well_typed (ta := de) Γ u' ->
    domain _conv (ne_state;Γ;v;t;u').
  Let PNeuRed (Γ : context) (A t : term) :=
    forall v u',
    whne u' ->
    well_typed (ta := de) Γ t × well_typed (ta := de) Γ u' ->
    domain _conv (ne_red_state;Γ;v;t;u').
  Let PNormTm (Γ : context) (A t : term) :=
    forall u',
    [Γ |-[de] t : A] × [Γ |-[de] u' : A] ->
    domain _conv (tm_state;Γ;A;t;u').
  Let PNfTm (Γ : context) (A t : term) :=
    forall u',
    whnf u' ->
    [Γ |-[de] t : A] × [Γ |-[de] u' : A] ->
    domain _conv (tm_red_state;Γ;A;t;u').

(** Graded fork: a grade test either fails (and the run ends at once) or
    identifies the two grades. *)
Ltac grade_case :=
  match goal with
  | |- context [andb (grade_eqb ?a ?b) (grade_eqb ?c ?d)] =>
    let Hg := fresh "Hg" in let Hg' := fresh "Hg" in
    destruct (grade_eqb a b) eqn:Hg, (grade_eqb c d) eqn:Hg'; cbn;
    [ apply grade_eqb_true in Hg, Hg'; subst | try exact I .. ]
  | |- context [grade_eqb ?a ?b] =>
    let Hg := fresh "Hg" in
    destruct (grade_eqb a b) eqn:Hg; cbn;
    [ apply grade_eqb_true in Hg; subst; grade_case | try exact I ]
  | _ => idtac
  end.

Theorem _conv_terminates :
  DeepNormInductionConcl PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy.
Proof.
  subst PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy.
  apply DeepNormInduction.

  - intros * ?? []%dnf_whnf IH * [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm ; cbn.

    split.
    1: eapply wh_red_complete ; [exists istype|eapply ty_norm] ; cbn ; boundary.
    intros A'' []%red_sound.
    split.
    1: now eapply wh_red_complete ; [eexists (isterm _)|eapply tm_norm].
    intros t'' []%red_sound.
    split.
    1: now eapply wh_red_complete ; [eexists (isterm _)|eapply tm_norm].
    intros u'' []%red_sound.

    replace A'' with A' in * by (now eapply whred_det ; gen_typing).
    replace t'' with t' in * by (eapply whred_det ; eassumption).

    eapply termConvRed_prem3 in Hconcl ; eauto.
    now split ; [..| intros [] ; cbn].

  - intros * ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply termPiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termPiCongAlg_prem1 in Hpost0 ; eauto.

  - intros * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    now unshelve erewrite (whne_ty_view1 _) ; cbn.

  - intros * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply nat_isNat in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    now unshelve erewrite (whne_nf_view1 _) ; cbn.

  - intros * ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply nat_isNat in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_nf_view1 _) ; cbn.

    eapply termSuccCongAlg_prem0 in Hconcl ; eauto.

  - intros * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    now unshelve erewrite (whne_ty_view1 _) ; cbn.

  - intros * ?? ?? wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 ; cbn.

    now eapply termFunConvAlg_prem2 in Hconcl.

  - intros * ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply termSigCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termSigCongAlg_prem1 in Hpost0 ; eauto.

  - intros * ?? ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3.

    eapply termPairConvAlg_prem2 in Hconcl as [Hpre2 []]%dup ; tea.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost2]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply termPairConvAlg_prem3 in Hpost2 ; eauto.

  - intros * ?? ?? ?? ? wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply termIdCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost0]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply termIdCongAlg_prem1 in Hpost0 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost1%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termIdCongAlg_prem2 in Hpost1 ; eauto.

  - intros * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply id_isId in wu' ; tea.
    destruct wu' ; cbn ; eauto.
    now unshelve erewrite (whne_nf_view1 _) ; cbn.

  - intros * ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply termSigWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termSigWCongAlg_prem1 in Hpost0 ; eauto.

  - intros * ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3.
    eapply sigW_isPairW in wu' ; tea.
    destruct wu' ; cbn ; try exact I.
    2: now unshelve erewrite (whne_nf_view1 _) ; cbn.
    grade_case.

    eapply termPairWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termPairWCongAlg_prem1 in Hpost0 ; eauto.

  - intros * ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply termListCongAlg_prem0 in Hconcl ; eauto.

  - intros * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3.
    eapply list_isList in wu' ; tea.
    destruct wu' ; cbn ; try easy.
    now unshelve erewrite (whne_nf_view1 _) ; cbn.

  - intros * ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3.
    eapply list_isList in wu' ; tea.
    destruct wu' ; cbn ; try exact I.
    2: now unshelve erewrite (whne_nf_view1 _) ; cbn.

    eapply termConsCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termConsCongAlg_prem1 in Hpost0 ; eauto.

  - intros * Hpos Hm IH ? wu' [Hconcl []]%dup. 
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3.
    eapply dnf_whnf in Hm.
    destruct Hpos as [[]| | | | | | |].
    + eapply Uterm_isType in wu' ; tea.
      cbn ; simp build_nf_ty_view2.
      unshelve erewrite whne_ty_view1 ; tea.
      destruct wu' ; try solve [cbn ; easy].
      unshelve erewrite whne_ty_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply nat_isNat in wu' ; tea.
      cbn ; simp build_nf_view3.
      unshelve erewrite whne_nf_view1 ; tea.
      destruct wu' ; try solve [cbn ; easy].
      unshelve erewrite whne_nf_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply empty_isEmpty in wu' ; tea.
      cbn ; simp build_nf_view3.
      unshelve erewrite whne_nf_view1 ; tea.
      unshelve erewrite whne_nf_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply id_isId in wu' ; tea.
      cbn ; simp build_nf_view3.
      unshelve erewrite whne_nf_view1 ; tea.
      destruct wu' ; try solve [cbn ; easy].
      unshelve erewrite whne_nf_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply sigW_isPairW in wu' ; tea.
      cbn ; simp build_nf_view3.
      unshelve erewrite whne_nf_view1 ; tea.
      destruct wu' ; try solve [cbn ; easy].
      unshelve erewrite whne_nf_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply list_isList in wu' ; tea.
      cbn ; simp build_nf_view3.
      unshelve erewrite whne_nf_view1 ; tea.
      destruct wu' ; try solve [cbn ; easy].
      unshelve erewrite whne_nf_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply Propterm_isProp in wu' ; tea.
      cbn ; simp build_nf_view3.
      unshelve erewrite whne_nf_view1 ; tea.
      destruct wu' ; try solve [cbn ; easy].
      unshelve erewrite whne_nf_view1 ; tea.
      cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.
    + eapply neutral_isNeutral in wu' ; tea.
      unshelve erewrite whne_ty_view1 ; tea.
      cbn ; simp build_nf_view3.
      do 2 (unshelve erewrite whne_nf_view1 ; tea) ; cbn.
      split ; [..|now intros [] ; cbn].
      eapply IH ; tea.
      split ; now eexists.

  - intros * ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 build_nf_ty_view2.
    eapply Uterm_isType in wu' ; tea.
    destruct wu' ; cbn ; try exact I ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.
    eapply termPrfCongAlg_prem0 in Hconcl ; eauto.

  - intros * ?? ?? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3.
    eapply Propterm_isProp in wu' ; tea.
    destruct wu' ; cbn.
    2: now unshelve erewrite (whne_nf_view1 _) ; cbn.
    eapply termPallCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].
    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply termPallCongAlg_prem1 in Hpost0 ; eauto.

  - intros * wt _ IH u' wu' [Ht Hu'].
    apply compute_domain.
    simp _conv conv_tm_red build_nf_view3 ; cbn.
    destruct (is_ne_view t) eqn:et ; cbn.
    1: pose proof (is_ne_view_whne wt et) as wnt.
    1: split ; [eapply (IH wnt tt t wnt) ; split ; now eexists|] ; intros [] ; cbn ; [|easy] ; intros _.
    all: destruct (is_ne_view u') eqn:eu ; cbn ; try easy.
    all: pose proof (is_ne_view_whne wu' eu) as wnu.
    all: destruct (prf_ne_self_graph _ _ _ wnu Hu') as [U HU].
    all: split ; [eexists ; eapply HU|] ; intros [] ; cbn ; easy.
  
  - intros ? n ? ? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [n'| |] ; cbn ; try easy ; grade_case.
    edestruct (Nat.eqb_spec n n') ; cbn.
    2: easy.
    erewrite ctx_access_complete ; tea.
    now cbn.

  - intros * Hm ? ?? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuAppCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto|intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hm as [].
    eapply dnf_det in Hm.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; eapply algo_conv_sound, neuAppCongAlg_prem1 in Hpost1 as [[]]%dup ; eauto.
    rewrite grade_eqb_refl ; cbn.
    now split ; [eauto | intros [] ; cbn].

  - intros * Hn ? ?? ?? ?? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuNatElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; eapply algo_conv_sound in Hpost1 as [? Hpost1]%dup ; eauto.
    eapply neuNatElimCong_prem1 in Hpost1 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost2]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply neuNatElimCong_prem2 in Hpost2 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost3]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply neuNatElimCong_prem3 in Hpost3 ; eauto.
    now split ; [eauto | intros [] ; cbn].

  - intros * Hn ? ?? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuEmptyElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; eapply algo_conv_sound in Hpost1 as [? Hpost1]%dup ; eauto.
    eapply neuEmptyElimCong_prem1 in Hpost1 ; eauto.
    now split ; [eauto | intros [] ; cbn].

  - intros * Hn ? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuFstCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; cbn ; rewrite grade_eqb_refl ; now cbn.
    
  - intros * Hn ? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuSndCongAlg_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; cbn ; rewrite grade_eqb_refl ; now cbn.

  - intros * Hn ? ?? ?? ?? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuIdElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; eapply algo_conv_sound in Hpost1 as [? Hpost1]%dup ; eauto.
    eapply neuIdElimCong_prem1 in Hpost1 as [[]]%dup ; eauto.
    repeat erewrite <- wk1_ren_on.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost2]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply neuIdElimCong_prem2 in Hpost2 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros ?%implem_tconv_graph%algo_conv_sound ; eauto.

  - intros * Hn ? ?? ?? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuProdRecCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; cbn ; rewrite grade_eqb_refl ; cbn.
    eapply algo_conv_sound in Hpost1 as [? Hpost1]%dup ; eauto.
    eapply neuProdRecCong_prem1 in Hpost1 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost2]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply neuProdRecCong_prem2 in Hpost2 as [[]]%dup ; eauto.
    now split ; [eauto | intros [] ; cbn].

  - intros * Hn ? ?? ?? ?? * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy ; grade_case.
    inversion wu' ; subst.

    eapply neuListElimCong_prem0 in Hconcl as [Hpre0 []]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost1]%implem_tconv_graph ; eauto.
    1: now eapply dnf_whnf in Hn as [].
    eapply dnf_det in Hn.
    2: now eapply algo_conv_dnorm in Hpost1.
    subst ; cbn.
    eapply algo_conv_sound in Hpost1 as [? Hpost1]%dup ; eauto.
    eapply neuListElimCong_prem1 in Hpost1 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost2]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply neuListElimCong_prem2 in Hpost2 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost3]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply neuListElimCong_prem3 in Hpost3 ; eauto.
    now split ; [eauto | intros [] ; cbn].

  - intros * HA IHA * wu' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ne build_ne_view2 ; cbn.
    unshelve erewrite (whne_nf_view1) ; tea ; cbn.
    destruct (whne_ne_view1 wu') as [| |? []] ; cbn in * ; try easy.
    eapply neuPAbsurdCongAlg_prem0 in Hconcl ; eauto.
    now split ; [eauto | intros [] ; cbn].

  - intros * Hn ? ? ? * wu' [Hconcl []]%dup.
    apply compute_domain.
    simp _conv conv_ne_red ; cbn.

    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost0 ?]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    2: now eapply dnf_whnf in Hn.
    split ; [..|easy].
    eapply wh_red_complete ; [exists istype|eapply ty_norm] ; cbn ; boundary.
  
  - intros * ? HA IHA * [? Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty.
    cbn.
    split.
    now eapply wh_red_complete ; [exists istype|eapply ty_norm].
    intros A'' []%red_sound.
    split.
    1: now eapply wh_red_complete ; [exists istype|eapply ty_norm].
    intros B'' []%red_sound.
    replace A'' with A'
      by (eapply whred_det ; tea ; eapply dnf_whnf in HA as [] ; gen_typing).

    eapply typeConvRed_prem2, IHA in Hconcl as [] ; eauto.
    2: now eapply type_isType.
    split ; [now eexists|..].
    now intros [] ; cbn.

  - intros * wB' ?.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    now unshelve erewrite (whne_ty_view1 _) ; cbn.

  - intros * ???? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.
    
    eapply typePiCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply typePiCongAlg_prem1 in Hpost0 ; eauto.

  - intros * wB' ?.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    now unshelve erewrite (whne_ty_view1 _) ; cbn.
  
  - intros * wB' ?.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    now unshelve erewrite (whne_ty_view1 _) ; cbn.

  - intros * ? ? ? ? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.
    
    eapply typeSigCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply typeSigCongAlg_prem1 in Hpost0 ; eauto.

  - intros * ? ? ? ? ? ? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply typeIdCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros [Hpost0]%implem_tconv_graph%algo_conv_sound%dup ; eauto.
    eapply typeIdCongAlg_prem1 in Hpost0 as [[]]%dup ; eauto.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost1%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply typeIdCongAlg_prem2 in Hpost1 ; eauto.
    
  - intros * ? ? ? ? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply typeSigWCongAlg_prem0 in Hconcl as [Hpre0 []]%dup.
    split ; [eauto | intros [] ; cbn ; [|easy]].

    intros Hpost0%implem_tconv_graph%algo_conv_sound ; eauto.
    eapply typeSigWCongAlg_prem1 in Hpost0 ; eauto.

  - intros * ? ? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply typeListCongAlg_prem0 in Hconcl ; eauto.

  - intros * ?%dnf_whnf ? ?? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red build_nf_ty_view2.
    destruct wB' ; cbn.
    1-10: now unshelve erewrite whne_ty_view1 ; cbn.
    do 2 (unshelve erewrite whne_ty_view1 ; tea) ; cbn.

    eapply typeNeuConvAlg_prem2 in Hconcl as [Hpre0 []]%dup ; eauto.
    now split ; [..| intros []] ; cbn.

  - intros * wB' ?.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    now unshelve erewrite (whne_ty_view1 _) ; cbn.

  - intros * ? ? * wB' [Hconcl]%dup.
    apply compute_domain.
    simp _conv conv_ty_red.
    destruct wB'.
    all: simp build_nf_ty_view2 ; cbn ; try easy ; grade_case.
    2: now unshelve erewrite (whne_ty_view1 _) ; cbn.

    eapply typePrfCongAlg_prem0 in Hconcl ; eauto.

  Qed.
  
  Corollary tconv_terminates Γ A A' :
    [Γ |-[de] A] ->
    [Γ |-[de] A'] ->
    domain tconv (Γ,A,A').
  Proof.
    intros.
    assert (domain _conv (ty_state; Γ; tt; A; A')) as [].
    {
      eapply _conv_terminates ; eauto.
      now eapply ty_dnorm.
    }
    eexists.
    unfold graph.
    simp tconv.
    econstructor ; cbn in * ; tea.
    now constructor.
  Qed.

End ConversionTerminates.

Section TypingTerminates.

  Import AlgorithmicTypingData.

  Context `{ta : tag} `{! ConvType ta}.
  Context
    `{!TypingSubst de}
    `{!TypeConstructorsInj de}
    `{!PropConstructorsInj de}
    `{!Normalisation de}.
  Context (conv : (context × term × term) ⇀ exn errors unit).

  Hypothesis conv_sound :
    forall Γ A A', [Γ |-[de] A] -> [Γ |-[de] A'] -> [Γ |-[ta] A ≅ A'] -> [Γ |-[de] A ≅ A'].

  Hypothesis implem_sound : forall Γ T V,
    graph conv (Γ,T,V) ok ->
    [Γ |-[ta] T ≅ V].

  Hypothesis implem_terminates : forall Γ A A',
    [Γ |-[de] A] ->
    [Γ |-[de] A'] ->
    domain conv (Γ,A,A').

  Let implem_typing_sound := (implem_typing_sound _ implem_sound).

  Definition lt_state (s s' : typing_state) :=
    match s, s' with
    | inf_state, inf_state => False
    | inf_state, _ => True
    | inf_red_state, wf_ty_state => True
    | _, _ => False
    end.

  Lemma well_founded_lt_state : well_founded lt_state.
  Proof.
    intros [].
    all: do 3 (constructor ; intros [] ; cbn ; try easy).
  Qed.

  #[local]Definition R_aux := lexprod term typing_state term_subterm lt_state.

  #[local]Definition R (x y : ∑ (c : typing_state) (_ : context) (_ : tstate_input c), term) :=
    R_aux
      (Datatypes.pair (x.π2.π2.π2) x.π1)
      (Datatypes.pair (y.π2.π2.π2) y.π1).
  
  #[local]Lemma R_acc : well_founded R.
  Proof.
    intros x.
    unfold R, R_aux.
    constructor.
    intros y h.
    eapply acc_A_B_lexprod in h.
  - remember (Datatypes.pair ((y.π2).π2).π2 y.π1) as y' eqn:e.
    induction h as [y'' h ih] in y, e |- *. subst.
    constructor. intros [v ρ] hr.
    eapply ih. 2: reflexivity.
    assumption.
  - eapply well_founded_term_subterm.
  - apply well_founded_lt_state.
  - apply well_founded_lt_state. 
  Qed.

Definition wf_input (s : typing_state) Γ : tstate_input s -> Type :=
  match s with
  | check_state => fun A => [Γ |-[de] A]
  | _ => fun _ => True
  end.

Theorem typing_terminates (s : typing_state) (Γ : context) (v : tstate_input s) (t : term) :
  [|-[de] Γ] ->
  wf_input s Γ v ->
  domain (typing conv) (s;Γ;v;t).
Proof.
  intros HΓ Hv.
  set (x := (s;Γ;v;t)).
  change s with (x.π1) in Hv.
  change Γ with (x.π2.π1) in HΓ, Hv.
  change v with (x.π2.π2.π1) in Hv.
  pose proof (Hacc := R_acc x).
  clearbody x.
  clear s Γ v t.
  induction Hacc as [x H IH] in HΓ, Hv |- * ; cbn in *.
  apply compute_domain. funelim_typing ; cbn in *; try easy.
  all: match goal with 
      | H : (_;_;_) = (_;_;_) |- _ => injection H; clear H; intros; subst
  end.

  - split.
    + apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    + intros [[]|] ; cbn ; try easy.
      intros ?%implem_typing_sound%algo_typing_sound_generic ; tea.
      split ; cbn.
      2: now intros [[]|] ; cbn.
      apply IH ; cbn ; try easy.
      1: left ; cbn ; now do 2 econstructor.
      econstructor ; tea.
      econstructor.
      now destruct s.
  - split.
    + apply IH ; cbn ; try easy.
     left ; cbn ; now do 2 econstructor.
    + intros [|] ; cbn ; try easy.
      intros ?%implem_typing_sound%algo_typing_sound_generic ; tea.
      split.
      2: intros [] ; now cbn.
      apply IH ; cbn ; try easy.
      1: left ; cbn ; now do 2 econstructor.
      now econstructor.
  - split.
    + apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    + intros [[]|] ; cbn ; try easy.
      intros Hf%implem_typing_sound%algo_typing_sound_generic ; tea.
      destruct (grade_eqb _ _) eqn:Hg ; cbn ; [|easy].
      apply grade_eqb_true in Hg ; subst.
      split.
      2: intros [] ; now cbn.
      apply IH ; cbn ; tea.
      1: left ; cbn ; now do 2 econstructor.
      eapply prod_ty_inv.
      boundary.
  - split.
    + apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    + intros [[]|] ; now cbn.
  - split.
    1:{
      apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    }
    intros [[]|] ; cbn ; try easy.
    intros Hn%implem_typing_sound%algo_typing_sound_generic ; tea.
    set (Γ' := _ ,, tNat).
    assert ([|-[de] Γ']) by (now econstructor ; [|econstructor]). 
    split.
    1:{
      apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    }
    intros [|] ; cbn ; [|easy].
    intros ?%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    2: intros [|] ; cbn ; intros _ ; split; [|intros []] ; try (cbn ; easy).
    + apply IH ; cbn ; try easy.
      1: left ; cbn ; now do 2 econstructor.
      eapply typing_subst1 ; tea.
      now econstructor.
    + apply IH ; cbn ; try easy.
      1: left ; cbn ; now do 2 econstructor.
      now eapply elimSuccHypTy_ty.
  - split.
    1:{
      apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    }
    intros [[]|] ; cbn ; try easy.
    intros Hn%implem_typing_sound%algo_typing_sound_generic ; tea.
    set (Γ' := _ ,, tEmpty).
    assert ([|-[de] Γ']) by (now econstructor ; [|econstructor]). 
    split.
    1:{
      apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    }
    intros [|] ; now cbn.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros Hn%implem_typing_sound%algo_typing_sound_generic ; tea; split.
    set (Γ' := _ ,, _); assert [|-[de] Γ'] by (econstructor; tea; destruct s; now econstructor).
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    set (Γ' := _ ,, _); assert [|-[de] Γ'] by (econstructor; tea; destruct s; now econstructor).
    split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HB%implem_typing_sound%algo_typing_sound_generic ; tea; split.
    1: apply IH ; cbn ; tea; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros Ha%implem_typing_sound%algo_typing_sound_generic ; tea; split.
    match goal with
    | _ : [ ?Γ |-[de] _ : _] |- _ => assert [Γ|-[de] B[a..]] by now eapply typing_subst1
    end.
    1: apply IH ; cbn ; tea; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy; intros _; destruct (grade_eqb _ _); cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy; intros _; destruct (grade_eqb _ _); cbn; easy.
  - split; cycle -1.
    1: intros [t|]; cbn; [|easy]; intros hA%implem_typing_sound%algo_typing_sound_generic; tea.
    1: destruct t; cbn; try easy.
    1: assert [Γ0 |-[de] A] by (destruct s; now econstructor).
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hx%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; cycle -1.
    1: intros [|]; cbn; easy.
    all: eapply IH; cbn; tea; try easy.
    all: left; cbn; do 2 constructor.
  - split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hA%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; cycle -1.
    1: intros [|]; cbn; easy.
    all: eapply IH; cbn; tea; try easy.
    all: left; cbn; do 2 constructor.
  - split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hA%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hx%implem_typing_sound%algo_typing_sound_generic; tea.
    1: rewrite <- !(Weakening.wk1_ren_on Γ0 A).
    1: assert [ |-[ de ] (Γ0,, A),, tId A⟨@Weakening.wk1 Γ0 A⟩ x⟨@Weakening.wk1 Γ0 A⟩ (tRel 0)]
      by now eapply idElimMotiveCtx.
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hP%implem_typing_sound%algo_typing_sound_generic; tea.
    1: assert [Γ0 |-[ de ] P[tRefl A x .: x..]].
    1:{ 
      eapply typing_subst2; tea; cbn.
      rewrite 2!Weakening.wk1_ren_on, 2!shift_one_eq.
      now econstructor.
    }
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hhr%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hy%implem_typing_sound%algo_typing_sound_generic; tea.
    1: assert [Γ0 |-[ de ] tId A x y] by now econstructor.
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros he%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; cycle -1.
    all: eapply IH; cbn; tea; try easy; left; cbn; do 2 constructor.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros Hn%implem_typing_sound%algo_typing_sound_generic ; tea; split.
    set (Γ' := _ ,, _); assert [|-[de] Γ'] by (econstructor; tea; destruct s; now econstructor).
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    set (Γ' := _ ,, _); assert [|-[de] Γ'] by (econstructor; tea; destruct s; now econstructor).
    split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HB%implem_typing_sound%algo_typing_sound_generic ; tea; split.
    1: apply IH ; cbn ; tea; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros Ha%implem_typing_sound%algo_typing_sound_generic ; tea; split.
    match goal with
    | _ : [ ?Γ |-[de] _ : _] |- _ => assert [Γ|-[de] B[a..]] by now eapply typing_subst1
    end.
    1: apply IH ; cbn ; tea; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [t|]; cbn; try easy.
    intros Hn%implem_typing_sound%algo_typing_sound_generic ; tea.
    destruct t; cbn; try easy.
    destruct (grade_eqb _ _) eqn:Hg ; cbn ; [|easy].
    apply grade_eqb_true in Hg ; subst.
    match type of Hn with [?Δ |-[de] _ : ?T] =>
      assert [Δ |-[de] T] as HΣ by boundary ;
      assert [|-[de] Δ,, T] by gen_typing end.
    pose proof HΣ as [HA HB]%sigW_ty_inv.
    match type of HB with [?Δ' |-[de] ?B'] => assert [|-[de] Δ',, B'] by (econstructor ; tea ; econstructor ; tea) end.
    split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [|] ; cbn ; [|easy].
    intros HC%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    2: intros [|]; cbn; easy.
    apply IH ; cbn ; try easy.
    1: left ; cbn ; now do 2 econstructor.
    now eapply prodRecMotive_ty.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor. }
    intros [[]|]; cbn; try easy.
    intros Hhd%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
        all: now econstructor. }
    intros [[]|]; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    assert [|-[de] Γ0,, tList A] by (econstructor; tea; now econstructor).
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor. }
    intros [[]|]; cbn; try easy.
    intros HP%implem_typing_sound%algo_typing_sound_generic ; tea.
    assert [Γ0 |-[de] P[(tNil A)..]] by (eapply typing_subst1; tea; now econstructor).
    assert [Γ0 |-[de] elimConsHypTy gp gq gr A P] by now eapply elimConsHypTy_ty.
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor. }
    intros [[]|]; cbn; try easy.
    intros Hhn%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
}
    intros [[]|]; cbn; try easy.
    intros Hhc%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
        all: now econstructor. }
    intros [[]|]; cbn; easy.
  - split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
        now eapply wfTypeProp. }
    intros [[]|]; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    set (Γ' := _ ,, _); assert [|-[de] Γ'] by (econstructor; tea).
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
        now eapply wfTypeProp. }
    intros [[]|]; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    set (Γ' := _ ,, _); assert [|-[de] Γ'] by (econstructor; tea).
    split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [t|]; cbn; [|easy]; intros _.
    destruct t; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [t|]; cbn; [|easy].
    intros Hf%implem_typing_sound%algo_typing_sound_generic ; tea.
    destruct t; cbn; try easy.
    assert [Γ0 |-[de] t : tProp] as HP by (eapply prf_ty_inv ; boundary).
    split.
    1: eapply wh_red_complete ; [eexists (isterm _) ; cbn ; exact HP|now eapply tm_norm].
    intros rP [Hred Hw]%red_sound.
    destruct rP; cbn; try easy.
    eapply subject_reduction, RedConvTeC in Hred ; tea.
    assert [Γ0 |-[de] tPall rP1 rP2 : tProp] as (?&[]&?)%termGen' by boundary.
    split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; easy.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [[]|]; cbn; try easy.
    intros HA%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
        eapply DeclarativeTyping.wfTypePrf ; now eapply pFalse_wf. }
    intros [[]|]; cbn; easy.
  - split.
    + apply IH ; cbn ; try easy.
      1: now right ; cbn.
    + intros [|] ; cbn ; [|easy].
      intros ?%implem_typing_sound%algo_typing_sound_generic ; cbn in * ; tea.
      split.
      2: easy.
      eapply implem_terminates ; tea.
      boundary.
  - split.
    + apply IH ; cbn ; try easy.
      right; now cbn.
    + intros [|] ; cbn ; [|easy].
      intros ?%implem_typing_sound%algo_typing_sound_generic ; cbn in * ; tea.
      split.
      2: easy.
      eapply wh_red_complete.
      1: exists istype.
      2: eapply ty_norm.
      all: now cbn ; boundary.
  - split.
    1:{
      apply IH ; cbn ; try easy.
      left ; cbn ; now do 2 econstructor.
    }
    intros [|] ; cbn ; try easy.
    intros ?%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    2: intros []; now cbn.
    apply IH ; cbn ; try easy.
    1: left ; cbn ; now do 2 econstructor.
    now econstructor.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [|] ; cbn ; try easy.
    intros ?%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    2: intros []; now cbn.
    apply IH ; cbn ; try easy.
    1: left ; cbn ; now do 2 econstructor.
    now econstructor.
  - split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hA%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; cycle -1.
    1: intros [|]; cbn; [|easy]; intros hx%implem_typing_sound%algo_typing_sound_generic; tea.
    1: split; [|easy].
    all: eapply IH; cbn; tea; try easy.
    all: left; do 2 constructor.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros [|] ; cbn ; try easy.
    intros ?%implem_typing_sound%algo_typing_sound_generic ; tea.
    split.
    2: intros []; now cbn.
    apply IH ; cbn ; try easy.
    1: left ; cbn ; now do 2 econstructor.
    now econstructor.
  - split.
    1: apply IH; cbn; try easy; left; cbn; now do 2 econstructor.
    intros []; now cbn.
  - split.
    1:{ apply IH; cbn; try easy. 1: left; cbn; now do 2 econstructor.
        now eapply wfTypeProp. }
    intros []; now cbn.
  - split; cycle -1.
    1: intros [t|]; cbn; [|easy]; intros hA%implem_typing_sound%algo_typing_sound_generic; tea.
    1: destruct t; cbn; try easy.
    eapply IH; cbn; tea; try easy; right; now cbn.
Qed.

End TypingTerminates.