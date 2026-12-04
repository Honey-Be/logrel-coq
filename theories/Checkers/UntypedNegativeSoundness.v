(** * LogRel.Checkers.UntypedNegativeSoundness: implementation failure implies negation of untyped conversion. *)
From Stdlib Require Import Nat Lia Arith.
From Equations Require Import Equations.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties AlgorithmicTypingProperties UntypedConvSoundness.

From LogRel.Checkers Require Import Functions Views Soundness CtxAccessCorrectness ReductionCorrectness.
From PartialFun Require Import Monad PartialFun MonadExn.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.
Set Structural Injection.

Import DeclarativeTypingProperties.

(** ** Preliminary lemmas *)

Section Preliminaries.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de}
    `{!TermConstructorsInj de} `{!ConvNeutralConv de}.

  Lemma convtm_red' Γ A A' t t' u u' :
    [t ⤳* t'] ->
    [u ⤳* u'] ->
    [A ⤳* A'] ->
    [Γ |-[de] t ≅ u : A] ->
    [Γ |-[de] t' ≅ u' : A'].
  Proof.
    intros.
    econstructor.
    2: eapply subject_reduction_type ; boundary.
    etransitivity.
    2: etransitivity ; [eassumption|..].
    1: symmetry.
    all: eapply subject_reduction ; tea ; boundary.
  Qed.

  Lemma pair_conv_fst {g g'} Γ A A' B B' t t' u u' T :
    [Γ |-[ de ] tPair g A B t u ≅ tPair g' A' B' t' u' : T] ->
    [Γ |- t ≅ t' : A].
  Proof.
    intros Hty.
    eapply convtm_red'.
    3: reflexivity.
    1-2: eapply redalg_one_step, fstPair.
    econstructor.
    eapply convtm_conv ; tea.
    eapply boundary_tm_conv_l in Hty as (?&[->]&?)%termGen'.
    now symmetry.
  Qed.

  Lemma pair_conv_snd {g g'} Γ A A' B B' t t' u u' T :
    [Γ |-[ de ] tPair g A B t u ≅ tPair g' A' B' t' u' : T] ->
    [Γ |- u ≅ u' : B[t..]].
  Proof.
    intros Hty.
    eapply convtm_red'.
    3: reflexivity.
    1-2: eapply redalg_one_step, sndPair.
    econstructor.
    1: econstructor.
    1: eapply convtm_conv ; tea.
    all: eapply boundary_tm_conv_l in Hty as (?&[->]&?)%termGen'.
    1:  now symmetry.
    eapply typing_subst1.
    2: constructor ; boundary.
    constructor ; boundary.
  Qed.

  Lemma pair_conv_fst_ne {g} Γ A B t u n' T :
    [Γ |-[ de ] tPair g A B t u ≅ n' : T] ->
    [Γ |- t ≅ tFst g n' : A].
  Proof.
    intros Hty.
    eapply convtm_red'.
    2,3: reflexivity.
    1: eapply redalg_one_step, fstPair.
    econstructor.
    eapply convtm_conv ; tea.
    eapply boundary_tm_conv_l in Hty as (?&[->]&?)%termGen'.
    now symmetry.
  Qed.

  Lemma pair_conv_snd_ne {g} Γ A B t u n' T :
    [Γ |-[ de ] tPair g A B t u ≅ n' : T] ->
    [Γ |- u ≅ tSnd g n' : B[t..]].
  Proof.
    intros Hty.
    eapply convtm_red'.
    2,3: reflexivity.
    1: eapply redalg_one_step, sndPair.
    econstructor.
    1: econstructor.
    1: eapply convtm_conv ; tea.
    all: eapply boundary_tm_conv_l in Hty as (?&[->]&?)%termGen'.
    1:  now symmetry.
    eapply typing_subst1.
    2: constructor ; boundary.
    constructor ; boundary.
  Qed.

  Lemma pair_conv_ne_fst {g'} Γ n A' B' t' u' T :
    [Γ |-[ de ] n ≅ tPair g' A' B' t' u' : T] ->
    [Γ |- tFst g' n ≅ t' : A'].
  Proof.
    intros Hty.
    eapply convtm_red'.
    1,3: reflexivity.
    1: eapply redalg_one_step, fstPair.
    econstructor.
    eapply convtm_conv ; tea.
    eapply boundary_tm_conv_r in Hty as (?&[->]&?)%termGen'.
    now symmetry.
  Qed.

  Lemma pair_conv_ne_snd {g'} Γ n A' B' t' u' T :
    [Γ |-[ de ] n ≅ tPair g' A' B' t' u' : T] ->
    [Γ |- tSnd g' n ≅ u' : B'[t'..]].
  Proof.
    intros Hty.
    eapply convtm_red'.
    1,3: reflexivity.
    1: eapply redalg_one_step, sndPair.
    econstructor.
    1: econstructor.
    1: eapply convtm_conv ; tea.
    2: eapply typing_subst1.
    2: now eapply pair_conv_ne_fst.
    all: eapply boundary_tm_conv_r in Hty as (?&[->]&?)%termGen'.
    1: now symmetry.
    constructor ; boundary.
  Qed.

  Lemma pairW_conv_comps {g g'} Γ A B a b A' B' a' b' T :
    [Γ |-[de] tPairW g A B a b ≅ tPairW g' A' B' a' b' : T] ->
    [Γ |-[de] a ≅ a' : A] × [Γ |-[de] b ≅ b' : B[a..]].
  Proof.
    intros Hty.
    pose proof Hty as (?&[-> ????]&HT)%boundary_tm_conv_l%termGen'.
    assert [Γ |-[de] tPairW g A B a b ≅ tPairW g' A' B' a' b' : tSigW g A B] as Hty'.
    { eapply TermConv ; [exact Hty|now eapply TypeSym]. }
    pose proof (pairW_conv_inj _ _ _ _ _ _ PairWPairW PairWPairW Hty') as Hv.
    cbn in Hv ; prod_hyp_splitter ; now split.
  Qed.

  Lemma cons_conv_comps Γ A hd tl A' hd' tl' T :
    [Γ |-[de] tCons A hd tl ≅ tCons A' hd' tl' : T] ->
    [Γ |-[de] hd ≅ hd' : A] × [Γ |-[de] tl ≅ tl' : tList A].
  Proof.
    intros Hty.
    pose proof Hty as (?&[-> ???]&HT)%boundary_tm_conv_l%termGen'.
    assert [Γ |-[de] tCons A hd tl ≅ tCons A' hd' tl' : tList A] as Hty'.
    { eapply TermConv ; [exact Hty|now eapply TypeSym]. }
    pose proof (list_conv_inj _ _ _ _ ConsList ConsList Hty') as Hv.
    cbn in Hv ; prod_hyp_splitter ; now split.
  Qed.

End Preliminaries.

(** ** Negative soundness of untyped conversion *)

Section ConvSoundNeg.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de}
    `{!TermConstructorsInj de} `{!ConvNeutralConv de}.

  #[universes(polymorphic)]Definition uconv_sound_neg_pre
  (x : conv_state × term × term) : Type :=
  match x with
  | (tm_state,t,u) => ∑ Γ A, [Γ |- t ∈ A] × [Γ |- u ∈ A]
  | (tm_red_state,t,u) => ∑ Γ A, [× whnf t, whnf u & ([Γ |- t ∈ A] × [Γ |- u ∈ A])]
  | (ne_state,m,n) => ∑ Γ, [× whne m, whne n & (well_typed Γ m × well_typed Γ n)]
  | (_,_,_) => True
  end.

  #[universes(polymorphic)]Definition uconv_sound_neg_type
  (x : conv_state × term × term)
  (r : exn errors unit)
  (p : uconv_sound_neg_pre x) : Type :=
  match x, p, r with
  | _, _, (success _) => True
  | (tm_state,t,u), (Γ;(A;_)), (exception _) =>  ¬ [Γ |-[de] t ≅ u ∈ A]
  | (tm_red_state,t,u), (Γ;(A;_)), (exception _) => ¬ [Γ |-[de] t ≅ u ∈ A]
  | (ne_state,m,n), (Γ;_), (exception _) => ¬ ∑ T, [Γ |-[de] m ~ n : T]
  | (_,_,_),_,_ => True
  end.

  Ltac view_grade :=
    match goal with
    | e : _ = prods2 ?g _ _ _ _ _ |- _ => exact g
    | e : _ = sigs2 ?g _ _ _ _ _ |- _ => exact g
    | e : _ = lams2 ?g _ _ _ _ _ |- _ => exact g
    | e : _ = pairs2 ?g _ _ _ _ _ _ _ _ _ |- _ => exact g
    | e : _ = ne_apps ?g _ _ _ _ _ |- _ => exact g
    | e : _ = lam_ne2 ?g _ _ _ |- _ => exact g
    | e : _ = ne_lam2 _ ?g _ _ |- _ => exact g
    | e : _ = pair_ne2 ?g _ _ _ _ _ |- _ => exact g
    | e : _ = ne_pair2 _ ?g _ _ _ _ |- _ => exact g
    | e : _ = ne_fsts ?g _ _ _ |- _ => exact g
    | e : _ = ne_snds ?g _ _ _ |- _ => exact g
    | e : _ = sigWs2 ?g _ _ _ _ _ |- _ => exact g
    | e : _ = pairWs2 ?g _ _ _ _ _ _ _ _ _ |- _ => exact g
    | e : _ = ne_prodRecs _ ?g _ _ _ _ _ _ _ _ |- _ => exact g
    end.

  Ltac view_grade_r :=
    match goal with e : _ = ne_prodRecs ?r _ _ _ _ _ _ _ _ _ |- _ => exact r end.

  Ltac view_grade_lp :=
    match goal with e : _ = ne_listElims ?g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact g end.
  Ltac view_grade_lq :=
    match goal with e : _ = ne_listElims _ ?g _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact g end.
  Ltac view_grade_lr :=
    match goal with e : _ = ne_listElims _ _ ?g _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact g end.

  Ltac view_grade_p :=
    match goal with e : _ = ne_nats ?gp _ _ _ _ _ _ _ _ _ _ _ |- _ => exact gp end.
  Ltac view_grade_q :=
    match goal with e : _ = ne_nats _ ?gq _ _ _ _ _ _ _ _ _ _ |- _ => exact gq end.

  Ltac grade_mismatch :=
    cbn;
    repeat match goal with Hg : grade_eqb _ _ = false |- _ => apply grade_eqb_false in Hg end;
    first
    [ intros ?%prod_ty_inj_grade; congruence
    | intros ?%sig_ty_inj_grade; congruence
    | intros ?%code_conv_grade_prod; congruence
    | intros ?%code_conv_grade_sig; congruence
    | intros ?%sigW_ty_inj_grade; congruence
    | intros ?%code_conv_grade_sigW; congruence
    | intros ?%pairW_conv_grade; congruence
    | intros ?%lam_conv_grade; congruence
    | intros ?%pair_conv_grade; congruence
    | let H := fresh "H" in
      intros [? H%neuConvGen]; cbn in H; prod_hyp_splitter; congruence
    | exfalso; match goal with H : [_ |-[de] ?T] |- _ =>
        let X := fresh "X" in pose proof H as X; eapply type_isType in X; [|tea];
        solve [inversion X; subst;
          repeat match goal with H' : isPosType _ |- _ => inversion H'; clear H'
                            | H' : whne _ |- _ => inversion H'; clear H' end] end ].

  Ltac grade_split :=
    match goal with
    | |- context [andb (grade_eqb ?a ?b) (andb (grade_eqb ?c ?d) (grade_eqb ?e ?f))] =>
      let Hg := fresh "Hg" in let Hg' := fresh "Hg" in let Hg'' := fresh "Hg" in
      destruct (grade_eqb a b) eqn:Hg, (grade_eqb c d) eqn:Hg', (grade_eqb e f) eqn:Hg''; cbn;
      [ apply grade_eqb_true in Hg, Hg', Hg''; subst | grade_mismatch .. ]
    | |- context [andb (grade_eqb ?a ?b) (grade_eqb ?c ?d)] =>
      let Hg := fresh "Hg" in let Hg' := fresh "Hg" in
      destruct (grade_eqb a b) eqn:Hg, (grade_eqb c d) eqn:Hg'; cbn;
      [ apply grade_eqb_true in Hg, Hg'; subst | grade_mismatch .. ]
    | |- context [grade_eqb ?a ?b] =>
      let Hg := fresh "Hg" in
      destruct (grade_eqb a b) eqn:Hg; cbn;
      [ apply grade_eqb_true in Hg; subst | grade_mismatch ]
    | _ => idtac
    end.

  Lemma _implem_uconv_neg_sound :
    funrect _uconv uconv_sound_neg_pre uconv_sound_neg_type.
  Proof.
    intros x pre.
    funelim (_uconv x) ; cbn in pre |- * ; try easy.

    3: simp uconv_ne ; cbn ; destruct (build_ne_view2 _ _) eqn:e ; cbn ; try easy.
    2: simp uconv_tm_red ; cbn ; destruct (build_nf_view2 _ _) eqn:e ; cbn ; try easy.
    1: simp uconv_tm ; cbn.

    all:
      repeat (match goal with | H : ∑ _, _ |- _ => destruct H as [? pre] end) ;
      repeat (match goal with | A : class |- _ => destruct A ; cbn in * end) ; try easy.
    all: grade_split.

    - intros T' []%red_sound V' []%red_sound.
      eapply typeConvRed_prem2 in pre ; tea.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] _ Hnty ; cbn in * ; [easy|..].
      intros Hty.
      eapply Hnty.
      etransitivity.
      2: etransitivity ; tea.
      1: symmetry.
      all: eapply RedConvTyC, subject_reduction_type ; eauto.
      all: boundary.

    - intros ? []%red_sound ? []%red_sound.
      eapply termConvRed_prem3 in pre ; tea.
      2: reflexivity.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] _ Hnty ; cbn in * ; [easy|..].
      intros Hty.
      eapply Hnty.
      eapply TermConv ; refold.
      2: constructor ; boundary.
      etransitivity.
      2: etransitivity ; [eassumption|..].
      1: symmetry.
      all: eapply RedConvTeC, subject_reduction ; [..|eassumption].
      all: boundary.

    - epose proof pre as [? ? [[]%(typePiCongAlg_prem0 (gr:=ltac:(view_grade)))]%dup].
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] Hty ? ; cbn in *.
      2: now intros []%prod_ty_inj.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [Hty _] ; cbn in Hty.
      edestruct (typePiCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] _ Hty' ; [easy|..].
      intros []%prod_ty_inj.
      eapply Hty', stability1 ; eauto.

    - epose proof pre as [?? [[(?&[-> _ _]&?)%termGen' _]]%dup].
      assert ([projT1 |-[ de ] tProd g' A B : U] × [projT1 |-[ de ] tProd g' A' B' : U]) as pre''.
      {
        split.
        all: eapply ty_conv ; [eauto|..].
        all: now symmetry.
      }
      edestruct (termPiCongAlg_prem0 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2:{
        intros ?.
        eapply Hnty, prod_tm_inj.
        econstructor ; now symmetry.
      }
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?]; tea.
      edestruct (termPiCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      intros ?.
      eapply Hnty', stability1.
      1: now econstructor.
      eapply prod_tm_inj.
      now eapply convtm_conv ; [..|symmetry].

    - epose proof pre as [? ? [[]%(typeSigCongAlg_prem0 (gr:=ltac:(view_grade)))]%dup].
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] Hty ? ; cbn in *.
      2: now intros []%sig_ty_inj.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [Hty _] ; cbn in Hty.
      edestruct (typeSigCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] _ Hty' ; [easy|..].
      intros []%sig_ty_inj.
      now eapply Hty'.

    - epose proof pre as [?? [pre' [(?&[-> _ _]&?)%termGen' _]]%dup].
      assert ([projT1 |-[ de ] tSig g' A B : U] × [projT1 |-[ de ] tSig g' A' B' : U]) as pre''.
      {
        split.
        all: eapply ty_conv ; [eauto|..].
        all: now symmetry.
      }
      edestruct (termSigCongAlg_prem0 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2:{
        intros ?.
        eapply Hnty, sig_tm_inj.
        now econstructor ; [..|symmetry].
      }
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?]; tea.
      edestruct (termSigCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      intros ?.
      eapply Hnty', sig_tm_inj.
      now eapply convtm_conv ; [..|symmetry].

    - epose proof pre as [_ _ [pre' []%typeIdCongAlg_prem0]%dup].
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] Hty ? ; cbn.
      2: now intros [? _]%id_ty_inj.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [? _] ; eauto.
      edestruct typeIdCongAlg_prem1 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty' ? ; cbn in *.
      2: now intros []%id_ty_inj.
      eapply implem_uconv_graph, uconv_sound_decl in Hty' ; tea.
      edestruct typeIdCongAlg_prem2 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] ? Hty'' ; cbn in * ; [easy|..].
      now intros []%id_ty_inj.

    - epose proof pre as [?? [pre' [(?&[-> _ _]&?)%termGen' _]]%dup].
      assert ([projT1 |-[ de ] tId A x y : U] × [projT1 |-[ de ] tId A' x' y' : U]) as pre''.
      {
        split.
        all: eapply ty_conv ; [eauto|..].
        all: now symmetry.
      }
      edestruct termIdCongAlg_prem0 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2: now eintros ?%convtm_conv%id_tm_inj ; [..|now symmetry] ; eauto.
      eapply implem_uconv_graph, uconv_sound_decl in Hty ; eauto.
      edestruct termIdCongAlg_prem1 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty'%implem_uconv_graph Hnty' ; cbn in *.
      2: now eintros ?%convtm_conv%id_tm_inj ; [..|now symmetry] ; eauto.
      eapply uconv_sound_decl in Hty' ; tea.
      edestruct termIdCongAlg_prem2 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty, type_class_ty.
      intros [|] ? Hty'' ; cbn in * ; [easy|..].
      now eintros ?%convtm_conv%id_tm_inj ; [..|now symmetry] ; eauto.

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Ht as HtT ; tea.
      inversion HtT ; inversion H.

    - edestruct (LamCongUAlg_prem0 (gr:=ltac:(view_grade))) as (?&[]) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in * ; [easy|..].
      eintros Hty'%convtm_conv ; [..|now symmetry].
      eapply Hnty.
      eapply convtm_red'.
      3: reflexivity.
      1,2: now eapply redalg_one_step, eta_expand_beta.
      eapply convtm_meta_conv.
      3: reflexivity.
      2: shelve.
      econstructor.
      2: now do 2 econstructor ; [boundary|econstructor].
      erewrite <- !wk1_ren_on.
      erewrite wk_prod.
      eapply typing_wk ; boundary.
      Unshelve.
      now bsimpl.

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Ht as HtT ; tea.
      inversion HtT ; inversion H.

    - edestruct (LamNeUAlg_prem0 (gr:=ltac:(view_grade))) as (?&[]) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in * ; [easy|..].
      eintros Hty'%convtm_conv ; [..|now symmetry].
      eapply Hnty.
      eapply convtm_red'.
      3: reflexivity.
      1: now eapply redalg_one_step, eta_expand_beta.
      1: reflexivity.
      eapply convtm_meta_conv.
      3: reflexivity.
      2: shelve.
      econstructor.
      2: now do 2 econstructor ; [boundary|econstructor].
      erewrite <- !wk1_ren_on.
      erewrite wk_prod.
      eapply typing_wk ; boundary.
      Unshelve.
      now bsimpl.

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Hu as HuT ; tea.
      inversion HuT ; inversion H.

    - edestruct (NeLamUAlg_prem0 (gr:=ltac:(view_grade))) as (?&[]) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in * ; [easy|..].
      eintros Hty'%convtm_conv ; [..|now symmetry].
      eapply Hnty.
      eapply convtm_red'.
      3: reflexivity.
      2: now eapply redalg_one_step, eta_expand_beta.
      1: reflexivity.
      eapply convtm_meta_conv.
      3: reflexivity.
      2: shelve.
      econstructor.
      2: now do 2 econstructor ; [boundary|econstructor].
      erewrite <- !wk1_ren_on.
      erewrite wk_prod.
      eapply typing_wk ; boundary.
      Unshelve.
      now bsimpl.

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Hu as HuT ; tea.
      inversion HuT ; inversion H.

    - epose proof pre as [?? [pre' [(?&[->]&?)%termGen']]%dup].
      edestruct termSuccCongAlg_prem0.
      1: split ; eapply ty_conv ; eauto ; now symmetry.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] ? Hty ; cbn in * ; [easy|..].
      eintros Hconv%convtm_conv ; [..|now symmetry].
      unshelve eapply nat_conv_inj in Hconv.
      1-2: now constructor.
      now cbn in Hconv.

    - destruct pre as [wt wu [Ht Hu]].
      epose proof Ht as Ht'%type_isType ; tea.
      inversion Ht' ; inversion H.

    - edestruct (PairCongUAlg_prem0 (gr:=ltac:(view_grade))) as [] ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2: now eintros ?%pair_conv_fst.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?].
      edestruct (PairCongUAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      now eintros ?%pair_conv_snd.

    - destruct pre as [wt wu [Ht Hu]].
      epose proof Ht as Ht'%type_isType ; tea.
      inversion Ht' ; inversion H.

    - edestruct (PairNeUAlg_prem0 (gr:=ltac:(view_grade))) as [] ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2: now eintros ?%pair_conv_fst_ne.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?].
      edestruct (PairNeUAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      now eintros ?%pair_conv_snd_ne.

    - destruct pre as [wt wu [Ht Hu]].
      epose proof Hu as Hu'%type_isType ; tea.
      inversion Hu' ; inversion H.

    - edestruct (NePairUAlg_prem0 (gr:=ltac:(view_grade))) as [] ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2: now eintros ?%pair_conv_ne_fst.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?].
      edestruct (NePairUAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      now eintros ?%pair_conv_ne_snd.

    - epose proof pre as [? ? [[]%(typeSigWCongAlg_prem0 (gr:=ltac:(view_grade)))]%dup].
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] Hty ? ; cbn in *.
      2: now intros []%sigW_ty_inj.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [Hty _] ; cbn in Hty.
      edestruct (typeSigWCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] _ Hty' ; [easy|..].
      intros []%sigW_ty_inj.
      now eapply Hty'.

    - epose proof pre as [?? [pre' [(?&[-> _ _]&?)%termGen' _]]%dup].
      assert ([projT1 |-[ de ] tSigW g' A B : U] × [projT1 |-[ de ] tSigW g' A' B' : U]) as pre''.
      {
        split.
        all: eapply ty_conv ; [eauto|..].
        all: now symmetry.
      }
      edestruct (termSigWCongAlg_prem0 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2:{
        intros ?.
        eapply Hnty, sigW_tm_inj.
        now econstructor ; [..|symmetry].
      }
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?]; tea.
      edestruct (termSigWCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      intros ?.
      eapply Hnty', sigW_tm_inj.
      now eapply convtm_conv ; [..|symmetry].

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Ht as HtT ; tea.
      inversion HtT ; inversion H.

    - destruct pre as [wt wu Hpre].
      pose proof Hpre as [HΣ Hpre']%PairWCongUAlg_retype.
      edestruct (termPairWCongAlg_prem0 (gr:=ltac:(view_grade))) as [] ; [exact Hpre'|].
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2: now intros [? _]%pairW_conv_comps.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?] ; eauto.
      edestruct (termPairWCongAlg_prem1 (gr:=ltac:(view_grade))) ; [eauto|exact Hpre'|].
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      now intros [_ ?]%pairW_conv_comps.

    - epose proof pre as [? ? [[]%typeListCongAlg_prem0]%dup].
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] ? Hnty ; cbn in * ; [easy|..].
      intros ?%list_ty_inj.
      now apply Hnty.

    - epose proof pre as [?? [[(?&[-> _]&?)%termGen' _]]%dup].
      assert ([projT1 |-[ de ] tList A : U] × [projT1 |-[ de ] tList A' : U]) as pre''.
      {
        split.
        all: eapply ty_conv ; [eauto|..].
        all: now symmetry.
      }
      edestruct termListCongAlg_prem0 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] ? Hnty ; cbn in * ; [easy|..].
      intros ?.
      eapply Hnty, list_tm_inj.
      now econstructor ; [..|symmetry].

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Ht as HtT ; tea.
      inversion HtT ; inversion H.

    - destruct pre as [wt wu Hpre].
      pose proof Hpre as [HL Hpre']%ConsCongUAlg_retype.
      edestruct termConsCongAlg_prem0 as [] ; [exact Hpre'|].
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty ; cbn in *.
      2: now intros [? _]%cons_conv_comps.
      eapply implem_uconv_graph, uconv_sound_decl in Hty as [_ ?] ; eauto.
      edestruct termConsCongAlg_prem1 ; [eauto|exact Hpre'|].
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hty Hnty' ; cbn in * ; [easy|..].
      now intros [_ ?]%cons_conv_comps.

    - destruct pre as [? ? ?].
      eapply nf_view2_neutral_can in e as [wt%not_can_whne wu%not_can_whne] ; tea.
      edestruct typeNeuConvAlg_prem2 ; cycle 2 ; tea.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] _ Hnty ; cbn in * ; [easy|..].
      unshelve eintros ?%ty_conv_inj.
      1-2: now constructor.
      cbn in *.
      eauto.
      eapply Hnty.
      eexists.
      now eapply conv_neu_conv.

    - destruct pre as [? ? ?].
      eapply nf_view2_neutral_can in e as [wt%not_can_whne wu%not_can_whne] ; tea.
      unshelve eexists.
      1: now repeat eexists.
      cbn in *.
      intros [|] _ Hnty ; cbn in * ; eauto.
      intros ?.
      eapply Hnty.
      eexists.
      now eapply conv_neu_conv.

    - destruct pre as [wt wu [Ht Hu]].
      eapply type_isType in Ht, Hu ; tea.
      unshelve eintros H_view%ty_conv_inj ; tea.
      eapply mismatch2_hd_view_ty in e.
      now erewrite e in H_view.

    - intros Hty.
      assert (whne t -> whne u -> False) by
       (now intros ; eapply mismatch2_hd_view_ne ; cycle -1).
      eapply mismatch2_hd_view_tm in e as [e|[e|[e|[e|e]]]] ; eauto.
      + destruct e as (nft&nfu&e).
        enough (type_hd_view _ nft nfu) as Hhd by now rewrite e in Hhd.
        apply ty_conv_inj.
        econstructor.
        econstructor ; tea.
        destruct nft.
        all: try solve [eapply boundary_tm_conv_l in Hty as (?&Hgen&?)%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst ; try solve [now symmetry]].
        destruct nfu ; [..|easy].
        all: solve [eapply boundary_tm_conv_r in Hty as (?&Hgen&?)%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst ; try solve [now symmetry]].
      + destruct e as (nft&nfu&e).
        enough (nat_hd_view _ nft nfu) as Hhd by now rewrite e in Hhd.
        apply nat_conv_inj.
        econstructor ; tea.
        destruct nft.
        all: try solve [eapply boundary_tm_conv_l in Hty as (?&Hgen&?)%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst ; try solve [now symmetry]].
        destruct nfu ; [..|easy].
        all: solve [eapply boundary_tm_conv_r in Hty as (?&Hgen&?)%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst ; try solve [now symmetry]].

      + destruct e as (nft&nfu&e).
        enough (∑ Γ A x y, id_hd_view Γ A x y nft nfu) as (?&?&?&?&?Hhd)
          by now rewrite e in Hhd.
        destruct nft.
        * epose proof Hty as (?&Hgen&?)%boundary_tm_conv_l%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst.
          do 4 eexists.
          eapply id_conv_inj.
          econstructor ; tea.
          now symmetry.
        * destruct nfu ; [..|easy].
          epose proof Hty as (?&Hgen&?)%boundary_tm_conv_r%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst.
          do 4 eexists.
          eapply id_conv_inj.
          econstructor ; tea.
          now symmetry.

      + destruct e as (nft&nfu&e).
        enough (∑ Γ g A B, pairW_hd_view Γ g A B nft nfu) as (?&?&?&?&?Hhd)
          by now rewrite e in Hhd.
        destruct nft.
        * epose proof Hty as (?&Hgen&?)%boundary_tm_conv_l%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst.
          do 4 eexists.
          eapply pairW_conv_inj.
          econstructor ; tea.
          now symmetry.
        * destruct nfu ; [..|easy].
          epose proof Hty as (?&Hgen&?)%boundary_tm_conv_r%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst.
          do 4 eexists.
          eapply pairW_conv_inj.
          econstructor ; tea.
          now symmetry.

      + destruct e as (nft&nfu&e).
        enough (∑ Γ A, list_hd_view Γ A nft nfu) as (?&?&?Hhd)
          by now rewrite e in Hhd.
        destruct nft.
        1-2: epose proof Hty as (?&Hgen&?)%boundary_tm_conv_l%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst ;
          do 2 eexists ; eapply list_conv_inj ; econstructor ; tea ; now symmetry.
        destruct nfu ; [..|easy].
        all: epose proof Hty as (?&Hgen&?)%boundary_tm_conv_r%termGen' ;
          cbn in Hgen ; try easy ; prod_hyp_splitter ; subst ;
          do 2 eexists ; eapply list_conv_inj ; econstructor ; tea ; now symmetry.

    - destruct (Nat.eqb_spec n n') ; cbn ; try easy.
      intros [? (?&[[= ->]])%neuConvGen].
      eauto.

    - edestruct (neuAppCongAlg_prem0 (gr:=ltac:(view_grade))) ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in *.
      2: now intros [? (?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hty as [? Hty] ; eauto.
      eapply AppCongUAlg_bridge in Hty as (?&?&[? Hty]) ; eauto.
      edestruct (neuAppCongAlg_prem1 (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros  [|] _ Hnty' ; [easy|..].
      intros [? (?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply Hnty'.
      econstructor ; tea.
      eapply prod_ty_inj, conv_neu_typing ; tea.
      boundary.

    - edestruct (neuNatElimCong_prem0 (gp:=ltac:(view_grade_p)) (gq:=ltac:(view_grade_q))) ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in *.
      2: now intros [? (?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hty as [? Hty] ; eauto.
      eapply NatElimCongUAlg_bridge in Hty as [? Hty] ; eauto.
      edestruct (neuNatElimCong_prem1 (gp:=ltac:(view_grade_p)) (gq:=ltac:(view_grade_q))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros  [|] HP%implem_uconv_graph Hnty' ; cbn.
      2: now intros [? (?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in HP as [? _].
      edestruct (neuNatElimCong_prem2 (gp:=ltac:(view_grade_p)) (gq:=ltac:(view_grade_q))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros  [|] Hz%implem_uconv_graph ? ; cbn.
      2: now intros [? (?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hz as [_ ?].
      edestruct (neuNatElimCong_prem3 (gp:=ltac:(view_grade_p)) (gq:=ltac:(view_grade_q))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros  [|] Hs%implem_uconv_graph ? ; cbn ; [easy|..].
      now intros [? (?&?&?&?&[[=]])%neuConvGen] ; subst.

    - edestruct neuEmptyElimCong_prem0 ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in *.
      2: now intros [? (?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hty as [? Hty] ; eauto.
      eapply EmptyElimCongUAlg_bridge in Hty as [? Hty] ; eauto.
      edestruct neuEmptyElimCong_prem1 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros  [|] HP%implem_uconv_graph Hnty' ; cbn ; [easy|..].
      now intros [? (?&?&[[=]])%neuConvGen] ; subst.

    - edestruct (neuFstCongAlg_prem0 (gr:=ltac:(view_grade))) ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in * ; [easy|..].
      now intros [? (?&?&?&[[=]])%neuConvGen] ; subst.

    - edestruct (neuSndCongAlg_prem0 (gr:=ltac:(view_grade))) ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in * ; [easy|..].
      now intros [? (?&?&?&[[=]])%neuConvGen] ; subst.

    - edestruct neuIdElimCong_prem0 ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in *.
      2: now intros [? (?&?&?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hty as [? Hty] ; eauto.
      eapply IdElimCongUAlg_bridge in Hty as (?&?&?&[? Hty]) ; eauto.
      edestruct neuIdElimCong_prem1 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros  [|] HP%implem_uconv_graph Hnty' ; cbn.
      2: now intros [? (?&?&?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in HP as [? _].
      edestruct neuIdElimCong_prem2 ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros  [|] Hz%implem_uconv_graph ? ; cbn ; [easy|..].
      now intros [? (?&?&?&?&?&?&[[=]])%neuConvGen] ; subst.

    - edestruct (neuProdRecCong_prem0 (r:=ltac:(view_grade_r)) (gr:=ltac:(view_grade))) ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in *.
      2: now intros [? (?&?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hty as [? Hty] ; eauto.
      eapply ProdRecCongUAlg_bridge in Hty as (?&?&[? Hty]) ; eauto.
      edestruct (neuProdRecCong_prem1 (r:=ltac:(view_grade_r)) (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros  [|] HC%implem_uconv_graph Hnty' ; cbn.
      2:{
        intros [? (?&?&?&?&?&[[=] HC' Hn' Hu' ?])%neuConvGen] ; subst.
        apply Hnty'.
        eapply prodRec_conv_transport ; [|eassumption|eassumption].
        eapply conv_neu_typing ; [eassumption|].
        now eapply boundary_neu_conv_r.
      }
      eapply uconv_sound_decl in HC as [? _].
      edestruct (neuProdRecCong_prem2 (r:=ltac:(view_grade_r)) (gr:=ltac:(view_grade))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros  [|] Hu%implem_uconv_graph Hnty'' ; cbn ; [easy|..].
      intros [? (?&?&?&?&?&[[=] HC' Hn' Hu' ?])%neuConvGen] ; subst.
      apply Hnty''.
      eapply prodRec_conv_transport ; [|eassumption|eassumption].
      eapply conv_neu_typing ; [eassumption|].
      now eapply boundary_neu_conv_r.

    - edestruct (neuListElimCong_prem0 (gp:=ltac:(view_grade_lp)) (gq:=ltac:(view_grade_lq)) (gr:=ltac:(view_grade_lr))) ; eauto.
      destruct pre as [wn wn' []].
      inversion wn ; inversion wn' ; subst.
      unshelve eexists.
      1: eexists ; now split.
      intros [|] Hty%implem_uconv_graph Hnty ; cbn in *.
      2: now intros [? (?&?&?&?&?&[[=]])%neuConvGen] ; subst.
      eapply uconv_sound_decl in Hty as [? Hty] ; eauto.
      eapply ListElimCongUAlg_bridge in Hty as (?&[? Hty]) ; eauto.
      edestruct (neuListElimCong_prem1 (gp:=ltac:(view_grade_lp)) (gq:=ltac:(view_grade_lq)) (gr:=ltac:(view_grade_lr))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using type_class_ty.
      intros [|] HP%implem_uconv_graph Hnty' ; cbn.
      2:{
        intros [? (?&?&?&?&?&[[=] HA' HP' Hhn' Hhc' Hn' ?])%neuConvGen] ; subst.
        now apply Hnty'.
      }
      eapply uconv_sound_decl in HP as [? _].
      edestruct (neuListElimCong_prem2 (gp:=ltac:(view_grade_lp)) (gq:=ltac:(view_grade_lq)) (gr:=ltac:(view_grade_lr))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hhn%implem_uconv_graph Hnty'' ; cbn.
      2:{
        intros [? (?&?&?&?&?&[[=] HA' HP' Hhn' Hhc' Hn' ?])%neuConvGen] ; subst.
        now apply Hnty''.
      }
      eapply uconv_sound_decl in Hhn as [_ ?].
      edestruct (neuListElimCong_prem3 (gp:=ltac:(view_grade_lp)) (gq:=ltac:(view_grade_lq)) (gr:=ltac:(view_grade_lr))) ; eauto.
      unshelve eexists.
      1: repeat eexists ; eauto using term_class_ty.
      intros [|] Hhc%implem_uconv_graph Hnty''' ; cbn ; [easy|..].
      intros [? (?&?&?&?&?&[[=] HA' HP' Hhn' Hhc' Hn' ?])%neuConvGen] ; subst.
      now apply Hnty'''.

    - intros [? ?%neuConvGen].
      destruct t ; cbn in * ; try solve [easy].
      all: prod_hyp_splitter ; subst.
      all: simp build_ne_view2 in e ; cbn in *.
      all: congruence.

  Qed.

  Corollary implem_uconv_sound_neg Γ T V e :
    graph uconv (Γ,T,V) (exception e) ->
    [Γ |-[de] T] -> [Γ |-[de] V] ->
    ¬ [Γ |-[de] T ≅ V].
  Proof.
    intros Hgraph **.
    eapply (funrec_graph _
      (fun '(Γ',T',V') => [Γ' |-[de] T'] × [Γ' |-[de] V'])
      (fun '(Γ',T',V') r => match r with | success _ => True | exception _ => ¬ [Γ' |-[de] T' ≅ V'] end)) in Hgraph ; try easy.

    intros (?&?&?) [].
    funelim (uconv _) ; cbn.
    inversion_clear eqargs.
    intros [] ; cbn ; [easy|].
    unshelve eintros ?%funrect_graph.
    5: now apply _implem_uconv_neg_sound.
    - cbn. eexists _, istype ; cbn ; easy.
    - now cbn in *.
  Qed.

End ConvSoundNeg.