(** * LogRel.TypingProperties.TypeInjectivityConsequences: properties around injectivity and no-confusion of type constructors and many consequences, including subject reduction. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

(** ** Direct consequences of type constructors injectivity *)
(** Various specialized and easy-to-use versions of the general theorem. *)

Section TypeConstructors.
  Context `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Corollary conv_univ_l Γ T :
    isType T ->
    [Γ |- U ≅ T] ->
    T = U.
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    now destruct nfT, Hconv.
  Qed.

  Corollary red_compl_univ_l Γ T :
    [Γ |- U ≅ T] ->
    [Γ |- T ⤳* U].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: now gen_typing.
    enough (T' = U) as -> by easy.
    eapply conv_univ_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_univ_r Γ T :
    isType T ->
    [Γ |- T ≅ U ] ->
    T = U.
  Proof.
    intros.
    eapply conv_univ_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_univ_r Γ T :
    [Γ |- T ≅ U] ->
    [Γ |- T ⤳* U].
  Proof.
    intros.
    eapply red_compl_univ_l.
    now symmetry.
  Qed.

  Corollary conv_prop_l Γ T :
    isType T ->
    [Γ |- tProp ≅ T] ->
    T = tProp.
  Proof.
    intros HT Hconv.
    unshelve eapply ty_conv_inj in Hconv; [constructor|exact HT|].
    destruct HT; cbn in Hconv; easy.
  Qed.

  Corollary red_compl_prop_l Γ T :
    [Γ |- tProp ≅ T] ->
    [Γ |- T ⤳* tProp].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: constructor.
    enough (T' = tProp) as -> by easy.
    eapply conv_prop_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_prop_r Γ T :
    isType T ->
    [Γ |- T ≅ tProp] ->
    T = tProp.
  Proof.
    intros.
    eapply conv_prop_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_prop_r Γ T :
    [Γ |- T ≅ tProp] ->
    [Γ |- T ⤳* tProp].
  Proof.
    intros.
    eapply red_compl_prop_l.
    now symmetry.
  Qed.

  Corollary conv_prf_l Γ P T :
    isType T ->
    [Γ |- tPrf P ≅ T] ->
    ∑ P', T = tPrf P' × [Γ |- P ≅ P' : tProp].
  Proof.
    intros HT Hconv.
    unshelve eapply ty_conv_inj in Hconv; [constructor|exact HT|].
    destruct HT; cbn in Hconv; try easy.
    all: eexists; split; [reflexivity|exact Hconv].
  Qed.

  Corollary red_compl_prf_l Γ P T :
    [Γ |- tPrf P ≅ T] ->
    ∑ P', [Γ |- T ⤳* tPrf P'] × [Γ |- P ≅ P' : tProp].
  Proof.
    intros [? [T' [r w]]%red_ty_complete_l]%dup.
    2: constructor.
    edestruct (conv_prf_l Γ P T') as [P' [-> HP]]; tea.
    1: etransitivity ; [eassumption|now eapply RedConvTyC].
    now eexists.
  Qed.

  Corollary conv_nat_l Γ T :
    isType T ->
    [Γ |- tNat ≅ T] ->
    T = tNat.
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    now destruct nfT, Hconv.
  Qed.

  Corollary red_compl_nat_l Γ T :
    [Γ |- tNat ≅ T] ->
    [Γ |- T ⤳* tNat].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: now gen_typing.
    enough (T' = tNat) as -> by easy.
    eapply conv_nat_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_nat_r Γ T :
    isType T ->
    [Γ |- T ≅ tNat] ->
    T = tNat.
  Proof.
    intros.
    eapply conv_nat_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_nat_r Γ T :
    [Γ |- T ≅ tNat] ->
    [Γ |- T ⤳* tNat].
  Proof.
    intros.
    eapply red_compl_nat_l.
    now symmetry.
  Qed.

  Corollary conv_empty_l Γ T :
    isType T ->
    [Γ |- tEmpty ≅ T] ->
    T = tEmpty.
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    now destruct nfT, Hconv.
  Qed.

  Corollary red_compl_empty_l Γ T :
    [Γ |- tEmpty ≅ T] ->
    [Γ |- T ⤳* tEmpty].
  Proof.
    intros [? [T' []]%red_ty_complete_l]%dup.
    2: now gen_typing.
    enough (T' = tEmpty) as -> by easy.
    eapply conv_empty_l ; eauto.
    etransitivity ; [eassumption|now eapply RedConvTyC].
  Qed.

  Corollary conv_empty_r Γ T :
    isType T ->
    [Γ |- T ≅ tEmpty] ->
    T = tEmpty.
  Proof.
    intros.
    eapply conv_empty_l ; eauto.
    now symmetry.
  Qed.

  Corollary red_compl_empty_r Γ T :
    [Γ |- T ≅ tEmpty] ->
    [Γ |- T ⤳* tEmpty].
  Proof.
    intros.
    eapply red_compl_empty_l.
    now symmetry.
  Qed.

  Corollary prod_ty_inj {gr gr'} Γ A B  A' B' :
    [Γ |- tProd gr A B ≅ tProd gr' A' B'] ->
    [Γ |- A' ≅ A] × [Γ,, A' |- B ≅ B'].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    destruct Hty; now split.
  Qed.

  Corollary prod_ty_inj_grade {gr gr'} Γ A B  A' B' :
    [Γ |- tProd gr A B ≅ tProd gr' A' B'] -> gr' = gr.
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now destruct Hty.
  Qed.

  Corollary conv_prod_l {gr} Γ A B T :
    isType T ->
    [Γ |- tProd gr A B ≅ T] ->
    ∑ A' B', [× T = tProd gr A' B', [Γ |- A' ≅ A] & [Γ,, A' |- B ≅ B']].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    eauto.
  Qed.

  Corollary red_compl_prod_l {gr} Γ A B T :
    [Γ |- tProd gr A B ≅ T] ->
    ∑ A' B', [× [Γ |- T ⤳* tProd gr A' B'], [Γ |- A' ≅ A] & [Γ,, A' |- B ≅ B']].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tProd gr A B ≅ T'] as Hconv by 
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_prod_r {gr} Γ A B T :
    isType T ->
    [Γ |- T ≅ tProd gr A B] ->
    ∑ A' B', [× T = tProd gr A' B', [Γ |- A ≅ A'] & [Γ,, A |- B' ≅ B]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    eauto.
  Qed.

  Corollary red_compl_prod_r {gr} Γ A B T :
    [Γ |- T ≅ tProd gr A B] ->
    ∑ A' B', [× [Γ |- T ⤳* tProd gr A' B'], [Γ |- A ≅ A'] & [Γ,, A |- B' ≅ B]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_r]%dup.
    2: now gen_typing.
    assert [Γ |- T' ≅ tProd gr A B] as Hconv by 
      (etransitivity ; [now eapply TypeSym, RedConvTyC|eassumption]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary sig_ty_inj {gr gr'} Γ A B  A' B' :
    [Γ |- tSig gr A B ≅ tSig gr' A' B'] ->
    [Γ |- A ≅ A'] × [Γ,, A |- B ≅ B'].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    destruct Hty; now split.
  Qed.

  Corollary sig_ty_inj_grade {gr gr'} Γ A B  A' B' :
    [Γ |- tSig gr A B ≅ tSig gr' A' B'] -> gr = gr'.
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now destruct Hty.
  Qed.


  Corollary conv_sig_l {gr} Γ A B T :
    isType T ->
    [Γ |- tSig gr A B ≅ T] ->
    ∑ A' B', [× T = tSig gr A' B', [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    eauto.
  Qed.

  Corollary red_compl_sig_l {gr} Γ A B T :
    [Γ |- tSig gr A B ≅ T] ->
    ∑ A' B', [× [Γ |- T ⤳* tSig gr A' B'], [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tSig gr A B ≅ T'] as Hconv by 
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_sig_r {gr} Γ A B T :
    isType T ->
    [Γ |- T ≅ tSig gr A B] ->
    ∑ A' B', [× T = tSig gr A' B', [Γ |- A' ≅ A] & [Γ,, A' |- B' ≅ B]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    eauto.
  Qed.

  Corollary red_compl_sig_r {gr} Γ A B T :
    [Γ |- T ≅ tSig gr A B] ->
    ∑ A' B', [× [Γ |- T ⤳* tSig gr A' B'], [Γ |- A' ≅ A] & [Γ,, A' |- B' ≅ B]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_r]%dup.
    2: now gen_typing.
    assert [Γ |- T' ≅ tSig gr A B] as Hconv by 
      (etransitivity ; [now eapply TypeSym, RedConvTyC|eassumption]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary sigW_ty_inj {gr gr'} Γ A B  A' B' :
    [Γ |- tSigW gr A B ≅ tSigW gr' A' B'] ->
    [Γ |- A ≅ A'] × [Γ,, A |- B ≅ B'].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    destruct Hty; now split.
  Qed.

  Corollary sigW_ty_inj_grade {gr gr'} Γ A B  A' B' :
    [Γ |- tSigW gr A B ≅ tSigW gr' A' B'] -> gr = gr'.
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now destruct Hty.
  Qed.


  Corollary conv_sigW_l {gr} Γ A B T :
    isType T ->
    [Γ |- tSigW gr A B ≅ T] ->
    ∑ A' B', [× T = tSigW gr A' B', [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    eauto.
  Qed.

  Corollary red_compl_sigW_l {gr} Γ A B T :
    [Γ |- tSigW gr A B ≅ T] ->
    ∑ A' B', [× [Γ |- T ⤳* tSigW gr A' B'], [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tSigW gr A B ≅ T'] as Hconv by 
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_sigW_r {gr} Γ A B T :
    isType T ->
    [Γ |- T ≅ tSigW gr A B] ->
    ∑ A' B', [× T = tSigW gr A' B', [Γ |- A' ≅ A] & [Γ,, A' |- B' ≅ B]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    eauto.
  Qed.

  Corollary red_compl_sigW_r {gr} Γ A B T :
    [Γ |- T ≅ tSigW gr A B] ->
    ∑ A' B', [× [Γ |- T ⤳* tSigW gr A' B'], [Γ |- A' ≅ A] & [Γ,, A' |- B' ≅ B]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_r]%dup.
    2: now gen_typing.
    assert [Γ |- T' ≅ tSigW gr A B] as Hconv by 
      (etransitivity ; [now eapply TypeSym, RedConvTyC|eassumption]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 2 eexists ; split.
    all: eassumption.
  Qed.

  Corollary list_ty_inj {Γ A A'} :
    [Γ |- tList A ≅ tList A'] -> [Γ |- A ≅ A'].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    exact Hty.
  Qed.

  Corollary conv_list_l Γ A T :
    isType T ->
    [Γ |- tList A ≅ T] ->
    ∑ A', T = tList A' × [Γ |- A ≅ A'].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT; cbn in Hconv; try easy.
    all: eauto.
  Qed.

  Corollary red_compl_list_l Γ A T :
    [Γ |- tList A ≅ T] ->
    ∑ A', [Γ |- T ⤳* tList A'] × [Γ |- A ≅ A'].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tList A ≅ T'] as Hconv by
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT; cbn in Hconv; try easy.
    all: eexists; split; eassumption.
  Qed.

  Corollary conv_list_r Γ A T :
    isType T ->
    [Γ |- T ≅ tList A] ->
    ∑ A', T = tList A' × [Γ |- A' ≅ A].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT; cbn in Hconv; try easy.
    all: eauto.
  Qed.

  Corollary red_compl_list_r Γ A T :
    [Γ |- T ≅ tList A] ->
    ∑ A', [Γ |- T ⤳* tList A'] × [Γ |- A' ≅ A].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_r]%dup.
    2: now gen_typing.
    assert [Γ |- T' ≅ tList A] as Hconv by
      (etransitivity ; [now eapply TypeSym, RedConvTyC|eassumption]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT; cbn in Hconv; try easy.
    all: eexists; split; eassumption.
  Qed.

  Corollary id_ty_inj {Γ A A' x x' y y'} :
    [Γ |- tId A x y ≅ tId A' x' y'] ->
    [× [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]].
  Proof.
    intros Hty.
    unshelve eapply ty_conv_inj in Hty.
    1-2: constructor.
    now eassumption.
  Qed.

  Corollary conv_id_l Γ A x y T :
    isType T ->
    [Γ |- tId A x y ≅ T] ->
    ∑ A' x' y', [× T = tId A' x' y', [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]].
  Proof.
    unshelve eintros nfT [? Hconv%ty_conv_inj]%dup.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    repeat esplit ; eauto.
  Qed.

  Corollary red_compl_id_l Γ A x y T :
    [Γ |- tId A x y ≅ T] ->
    ∑ A' x' y', [× [Γ |- T ⤳* tId A' x' y'], [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]].
  Proof.
    intros [? [T' [? nfT]]%red_ty_complete_l]%dup.
    2: now gen_typing.
    assert [Γ |- tId A x y ≅ T'] as Hconv by 
      (etransitivity ; [eassumption|now eapply RedConvTyC]).
    unshelve eapply ty_conv_inj in Hconv.
    1-2: now gen_typing.
    destruct nfT, Hconv; try subst.
    do 3 eexists ; split.
    all: eassumption.
  Qed.

  Corollary conv_id_r Γ A x y T :
    isType T ->
    [Γ |- T ≅ tId A x y] ->
    ∑ A' x' y', [× T = tId A' x' y', [Γ |- A' ≅ A], [Γ |- x' ≅ x : A] & [Γ |- y' ≅ y : A]].
  Proof.
    intros ? Hconv.
    symmetry in Hconv.
    eapply conv_id_l in Hconv as (?&?&?&[->]) ; eauto.
    do 3 eexists ; now split.
  Qed.
  
  Corollary red_compl_id_r Γ A x y T :
    [Γ |- T ≅ tId A x y] ->
    ∑ A' x' y', [× [Γ |- T ⤳* tId A' x' y'], [Γ |- A' ≅ A], [Γ |- x' ≅ x : A] & [Γ |- y' ≅ y : A]].
  Proof.
    intros hconv.
    symmetry in hconv.
    eapply red_compl_id_l in hconv as (?&?&?&[]).
    do 3 eexists ; now split.
  Qed.

End TypeConstructors.

Section TermConstructors.
  Context `{!TermConstructorsInj de}.

  Lemma prod_tm_inj {gr} Γ A B A' B' :
    [Γ |-[de] tProd gr A B ≅ tProd gr A' B' : U] ->
    [Γ |-[de] A' ≅ A : U] × [Γ,,A' |-[de] B ≅ B' : U].
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    cbn in *; prod_hyp_splitter; now split.
  Qed.

  Lemma sig_tm_inj {gr} Γ A B A' B' :
    [Γ |-[de] tSig gr A B ≅ tSig gr A' B' : U] ->
    [Γ |-[de] A ≅ A' : U] × [Γ,,A |-[de] B ≅ B' : U].
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    cbn in *; prod_hyp_splitter; now split.
  Qed.

  Lemma sigW_tm_inj {gr} Γ A B A' B' :
    [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B' : U] ->
    [Γ |-[de] A ≅ A' : U] × [Γ,,A |-[de] B ≅ B' : U].
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    cbn in *; prod_hyp_splitter; now split.
  Qed.

  Lemma list_tm_inj Γ A A' :
    [Γ |-[de] tList A ≅ tList A' : U] ->
    [Γ |-[de] A ≅ A' : U].
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    now cbn in *.
  Qed.

  Lemma id_tm_inj Γ A x y A' x' y' :
    [Γ |-[de] tId A x y ≅ tId A' x' y' : U] ->
    [× [Γ |-[de] A ≅ A' : U], [Γ |-[de] x ≅ x' : A] & [Γ |-[de] y ≅ y' : A]].
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    now cbn in *.
  Qed.

  (** Graded fork: convertible type codes have equal grades. *)
  Lemma prod_tm_inj_grade {gr gr'} Γ A B A' B' :
    [Γ |-[de] tProd gr A B ≅ tProd gr' A' B' : U] -> gr' = gr.
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    cbn in *; prod_hyp_splitter; now subst.
  Qed.

  Lemma sig_tm_inj_grade {gr gr'} Γ A B A' B' :
    [Γ |-[de] tSig gr A B ≅ tSig gr' A' B' : U] -> gr' = gr.
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    cbn in *; prod_hyp_splitter; now subst.
  Qed.

  Lemma sigW_tm_inj_grade {gr gr'} Γ A B A' B' :
    [Γ |-[de] tSigW gr A B ≅ tSigW gr' A' B' : U] -> gr' = gr.
  Proof.
    unshelve eintros ?%univ_conv_inj.
    1-2: now econstructor.
    cbn in *; prod_hyp_splitter; now subst.
  Qed.

End TermConstructors.

(** ** Subject reduction *)

Section SubjectReduction.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Theorem subject_reduction_one Γ A t t' :
      [Γ |- t : A] ->
      [t ⤳ t'] ->
      [Γ |- t ≅ t' : A].
  Proof.
    intros Hty Hred.
    induction Hred in Hty, A |- *.
    - apply termGen' in Hty as (?&((?&?&[-> Hty])&Heq)).
      apply termGen' in Hty as (?&((?&[->])&Heq')).
      pose proof (prod_ty_inj_grade _ _ _ _ _ Heq'); subst.
      eapply prod_ty_inj in Heq' as [? HeqB].

      econstructor.
      1: econstructor ; gen_typing.
      etransitivity ; tea.
      eapply typing_subst1 ; tea.
      now econstructor.
    - apply termGen' in Hty as (?&((?&?&[->])&Heq)).
      econstructor ; tea.
      econstructor.
      + now eapply IHHred.
      + now econstructor.
    - apply termGen' in Hty as [?[[->]?]].
      econstructor; tea.
      econstructor.
      1-3: now econstructor.
      now eapply IHHred.
    - apply termGen' in Hty as [?[[->]?]].
      now do 2 econstructor.
    - apply termGen' in Hty as [?[[-> ???(?&[->]&?)%termGen']?]].
      now do 2 econstructor.
    - apply termGen' in Hty as [?[[->]?]].
      econstructor ; tea.
      econstructor.
      1: now econstructor.
      now eapply IHHred.
    - apply termGen' in Hty as [? [[?[?[->]]]]].
      eapply TermConv; tea ; refold.
      now econstructor.
    - apply termGen' in Hty as [?[[?[?[-> h]]]]].
      apply termGen' in h as [?[[->] u]].
      pose proof (sig_ty_inj_grade _ _ _ _ _ u); subst gr'.
      destruct (sig_ty_inj _ _ _ _ _ u).
      eapply TermConv; refold.
      1: econstructor ; tea.
      now etransitivity.
    - apply termGen' in Hty as [? [[?[?[->]]]]].
      eapply TermConv; tea ; refold.
      now econstructor.
    - apply termGen' in Hty as [?[[?[?[-> h]]]]].
      apply termGen' in h as [?[[->] u]].
      pose proof (sig_ty_inj_grade _ _ _ _ _ u); subst gr'.
      destruct (sig_ty_inj _ _ _ _ _ u).
      assert [Γ |- B[(tFst gr (tPair gr A0 B a b))..] ≅ A].
      1:{ etransitivity; tea. eapply typing_subst1; tea.
        eapply TermConv; refold. 2: now symmetry.
        eapply TermRefl; refold; gen_typing.
      }
      eapply TermConv; tea; refold.
      now econstructor.
    - apply termGen' in Hty as [? [[-> ????? h]]].
      apply termGen' in h as [? [[->] h']].
      pose proof h' as []%id_ty_inj.
      econstructor; tea.
      econstructor; tea.
      + now econstructor. 
      + now econstructor.
      + eapply TermConv; refold; [etransitivity; tea|]; now symmetry.
      + eapply TermConv; refold; now symmetry.
    - apply termGen' in Hty as [? [[-> ????? h]]].
      econstructor; tea; econstructor; tea.
      all: now first [eapply TypeRefl |eapply TermRefl| eauto].
    - apply termGen' in Hty as [? [[A0 [B0 [-> hA hB hC ht hu]]] Heq]].
      eapply TermConv; [|exact Heq]; refold.
      eapply TermProdRecCong; tea.
      + now eapply TypeRefl.
      + now eapply IHHred.
      + now eapply TermRefl.
    - apply termGen' in Hty as [? [[Aw [Bw [-> hAw hBw hC hp hu]]] Heq]].
      apply termGen' in hp as [? [[-> hA hB ha hb] hΣ]].
      pose proof (sigW_ty_inj_grade _ _ _ _ _ hΣ); subst gr'.
      destruct (sigW_ty_inj _ _ _ _ _ hΣ) as [eA eB].
      assert [Γ |- a ≅ a : A0] by now eapply TermRefl.
      eapply TermConv; [|exact Heq]; refold.
      eapply (TermProdRecBeta (A := Aw) (B := Bw) (A' := A0) (B' := B)); tea.
      + now eapply TypeSym.
      + now eapply wfTermConv.
      + eapply wfTermConv; tea.
        now eapply typing_subst1.
    - apply termGen' in Hty as [? [[-> hA hP hhn hhc hl] Heq]].
      eapply TermConv; [|exact Heq]; refold.
      eapply TermListElimCong; tea.
      + now eapply TypeRefl.
      + now eapply TypeRefl.
      + now eapply TermRefl.
      + now eapply TermRefl.
      + now eapply IHHred.
    - apply termGen' in Hty as [? [[-> hA hP hhn hhc hl] Heq]].
      apply termGen' in hl as [? [[-> hA'] hL]].
      eapply TermConv; [|exact Heq]; refold.
      eapply TermListElimNil; tea.
      now eapply TypeSym, list_ty_inj.
    - apply termGen' in Hty as [? [[-> hA hP hhn hhc hl] Heq]].
      apply termGen' in hl as [? [[-> hA' hx hxs] hL]].
      pose proof (list_ty_inj hL) as eA.
      eapply TermConv; [|exact Heq]; refold.
      eapply TermListElimCons; tea.
      + now eapply TypeSym.
      + now eapply wfTermConv.
      + now eapply wfTermConv.
  Qed.

  Theorem subject_reduction_one_type Γ A A' :
    [Γ |- A] ->
    [A ⤳ A'] ->
    [Γ |- A ≅ A'].
  Proof.
    intros Hty Hred.
    destruct Hred.
    all: inversion Hty ; subst ; clear Hty ; refold.
    all: econstructor.
    all: eapply subject_reduction_one ; tea.
    all: now econstructor.
  Qed.

  Theorem subject_reduction Γ t t' A :
    [Γ |- t : A] ->
    [t ⤳* t'] ->
    [Γ |- t ⤳* t' : A].
  Proof.
    intros Hty Hr; split ; refold.
    - assumption.
    - assumption.
    - induction Hr.
      + now constructor.
      + eapply subject_reduction_one in o ; tea.
        etransitivity ; tea.
        eapply IHHr.
        now boundary.
  Qed.

  Theorem subject_reduction_type Γ A A' :
  [Γ |- A] ->
  [A ⤳* A'] ->
  [Γ |- A ⤳* A'].
  Proof.
    intros Hty Hr; split; refold.
    - assumption.
    - assumption.
    - induction Hr.
      + now constructor.
      + eapply subject_reduction_one_type in o ; tea.
        etransitivity ; tea.
        eapply IHHr.
        now boundary.
  Qed.

  Corollary subject_reduction_raw Γ t t' A :
    [t ⤳* t'] ->
    [Γ |-[de] t : A] ->
    [Γ |-[de] t' : A].
  Proof.
  eintros Hty ?%subject_reduction ; tea.
  boundary.
  Qed.

  Corollary subject_reduction_raw_ty Γ A A' :
    [A ⤳* A'] ->
    [Γ |-[de] A] ->
    [Γ |-[de] A'].
  Proof.
  eintros Hty ?%subject_reduction_type ; tea.
  boundary.
  Qed.

  Corollary conv_red_l Γ A A' A'' : [Γ |-[de] A' ≅ A''] -> [A' ⤳* A] -> [Γ |-[de] A ≅ A''].
  Proof.
    intros Hconv **.
    etransitivity ; tea.
    symmetry.
    eapply RedConvTyC, subject_reduction_type ; tea.
    boundary.
  Qed.

End SubjectReduction.

(** ** Classification of weak-head normal forms *)

(** Characterizes the possible weak-head normal forms at a given type. *)

Section WhClassification.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.


  Lemma Uterm_isType Γ A :
    [Γ |-[de] A : U] ->
    whnf A ->
    isType A.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try solve [now econstructor].
    all: exfalso.
    all: eapply termGen' in Hty ; cbn in *.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ U] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: try now cbn in Hconv.
  Qed.
  
  Lemma type_isType Γ A :
    [Γ |-[de] A] ->
    whnf A ->
    isType A.
  Proof.
    intros [] ; refold; cycle -1.
    1: intros; now eapply Uterm_isType.
    all: econstructor.
  Qed.

  Lemma fun_isFun {gr} Γ A B t:
    [Γ |-[de] t : tProd gr A B] ->
    whnf t ->
    isFun t.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try now econstructor.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tProd _ _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma sig_isPair {gr} Γ A B t:
    [Γ |-[de] t : tSig gr A B] ->
    whnf t ->
    isPair t.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try now econstructor.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tSig _ _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  (** Graded fork: a canonical form at a graded type carries that type's grade. *)
  Lemma lam_ty_grade {g gr} Γ A' t A B :
    [Γ |-[de] tLambda g A' t : tProd gr A B] -> g = gr.
  Proof.
    intros (?&(?&[-> ??])&Hconv)%termGen'.
    now eapply prod_ty_inj_grade in Hconv.
  Qed.

  Lemma pair_ty_grade {g gr} Γ A' B' a b A B :
    [Γ |-[de] tPair g A' B' a b : tSig gr A B] -> g = gr.
  Proof.
    intros (?&[-> ????]&Hconv)%termGen'.
    symmetry; now eapply sig_ty_inj_grade in Hconv.
  Qed.

  Lemma pairW_ty_grade {g gr} Γ A' B' a b A B :
    [Γ |-[de] tPairW g A' B' a b : tSigW gr A B] -> g = gr.
  Proof.
    intros (?&[-> ????]&Hconv)%termGen'.
    now eapply sigW_ty_inj_grade in Hconv.
  Qed.

  (** Graded fork: convertible canonical forms of a common type have equal grades. *)
  Lemma lam_conv_grade {g g'} Γ A t A' t' T :
    [Γ |-[de] tLambda g A t ≅ tLambda g' A' t' : T] -> g' = g.
  Proof.
    intros H.
    pose proof H as (?&(?&[-> ??])&H1)%boundary_tm_conv_l%termGen'.
    pose proof H as (?&(?&[-> ??])&H2)%boundary_tm_conv_r%termGen'.
    assert (Hs : [Γ |-[de] tProd g _ _ ≅ tProd g' _ _]) by (etransitivity; [exact H1|symmetry; exact H2]).
    eapply prod_ty_inj_grade in Hs.
    now rewrite Hs.
  Qed.

  Lemma pair_conv_grade {g g'} Γ A B a b A' B' a' b' T :
    [Γ |-[de] tPair g A B a b ≅ tPair g' A' B' a' b' : T] -> g' = g.
  Proof.
    intros H.
    pose proof H as (?&[-> ????]&H1)%boundary_tm_conv_l%termGen'.
    pose proof H as (?&[-> ????]&H2)%boundary_tm_conv_r%termGen'.
    assert (Hs : [Γ |-[de] tSig g _ _ ≅ tSig g' _ _]) by (etransitivity; [exact H1|symmetry; exact H2]).
    eapply sig_ty_inj_grade in Hs.
    now rewrite Hs.
  Qed.

  Lemma pairW_conv_grade {g g'} Γ A B a b A' B' a' b' T :
    [Γ |-[de] tPairW g A B a b ≅ tPairW g' A' B' a' b' : T] -> g' = g.
  Proof.
    intros H.
    pose proof H as (?&[-> ????]&H1)%boundary_tm_conv_l%termGen'.
    pose proof H as (?&[-> ????]&H2)%boundary_tm_conv_r%termGen'.
    assert (Hs : [Γ |-[de] tSigW g _ _ ≅ tSigW g' _ _]) by (eapply TypeTrans; [exact H1|eapply TypeSym; exact H2]).
    eapply sigW_ty_inj_grade in Hs.
    now rewrite Hs.
  Qed.

  Lemma code_conv_grade_prod `{!TermConstructorsInj de} {g g'} Γ A B A' B' T :
    [Γ |-[de] tProd g A B ≅ tProd g' A' B' : T] -> g' = g.
  Proof.
    intros H.
    pose proof H as (?&[-> ??]&H1)%boundary_tm_conv_l%termGen'.
    eapply (prod_tm_inj_grade Γ).
    eapply TermConv; [exact H|now apply TypeSym].
  Qed.

  Lemma code_conv_grade_sig `{!TermConstructorsInj de} {g g'} Γ A B A' B' T :
    [Γ |-[de] tSig g A B ≅ tSig g' A' B' : T] -> g' = g.
  Proof.
    intros H.
    pose proof H as (?&[-> ??]&H1)%boundary_tm_conv_l%termGen'.
    eapply (sig_tm_inj_grade Γ).
    eapply TermConv; [exact H|now apply TypeSym].
  Qed.

  Lemma code_conv_grade_sigW `{!TermConstructorsInj de} {g g'} Γ A B A' B' T :
    [Γ |-[de] tSigW g A B ≅ tSigW g' A' B' : T] -> g' = g.
  Proof.
    intros H.
    pose proof H as (?&[-> ??]&H1)%boundary_tm_conv_l%termGen'.
    eapply (sigW_tm_inj_grade Γ).
    eapply TermConv; [exact H|now apply TypeSym].
  Qed.

  Lemma nat_isNat Γ t:
    [Γ |-[de] t : tNat] ->
    whnf t ->
    isNat t.
  Proof.
    intros Hty Hwh.
    destruct Hwh.
    all: try now econstructor.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tNat] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma empty_isEmpty Γ t:
    [Γ |-[de] t : tEmpty] ->
    whnf t ->
    whne t.
  Proof.
    intros Hty Hwh.
    destruct Hwh ; try easy.
    all: eapply termGen' in Hty ; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy.
    all: subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tEmpty] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma id_isId Γ t {A x y} :
    [Γ |-[de] t : tId A x y] ->
    whnf t ->
    isId t.
  Proof.
    intros Hty wh; destruct wh.
    all: try now econstructor.
    all: eapply termGen' in Hty; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy; subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tId _ _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end; try econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma sigW_isPairW Γ t {gr A B} :
    [Γ |-[de] t : tSigW gr A B] ->
    whnf t ->
    isPairW t.
  Proof.
    intros Hty wh; destruct wh.
    all: try now econstructor.
    all: eapply termGen' in Hty; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy; subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tSigW _ _ _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end; try econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma list_isList Γ t {A} :
    [Γ |-[de] t : tList A] ->
    whnf t ->
    isList t.
  Proof.
    intros Hty wh; destruct wh.
    all: try now econstructor.
    all: eapply termGen' in Hty; cbn in *.
    all: exfalso.
    all: prod_hyp_splitter ; try easy; subst.
    all:
      match goal with
        H : [_ |-[de] _ ≅ tList _] |- _ => unshelve eapply ty_conv_inj in H as Hconv
      end; try econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma neutral_isNeutral Γ A t :
    [Γ |-[de] t : A] ->
    whne A ->
    whnf t ->
    whne t.
  Proof.
    intros (?&Hgen&Hconv)%termGen' HwA Hwh.
    set (iA := NeType HwA).
    destruct Hwh ; cbn in * ; try easy.
    all: exfalso.
    all: prod_hyp_splitter.
    all: subst.
    all: unshelve eapply ty_conv_inj in Hconv ; tea.
    all: try now econstructor.
    all: now cbn in Hconv.
  Qed.

  Lemma isType_ty Γ T t :
    [Γ |-[de] t : T] ->
    isType t ->
    isCanonical t ->
    [Γ |-[de] U ≅ T].
  Proof.
    intros Hty HisT Hcan.
    all: inversion HisT ; subst ; clear HisT ; cycle -1.
    1: now edestruct can_whne_exclusive.
    all: eapply termGen' in Hty as (?&[]&?); subst.
    all: eassumption.
  Qed.

End WhClassification.

Lemma idElimConv {Γ A x P hr y e A' x' P' hr' e' y' T A'' x'' y''}
  `{!TypingSubst de} `{!TypeConstructorsInj de}:
  well_typed (ta := de) Γ (tIdElim A x P hr y e) ->
  well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
  (forall T', [Γ |-[de] e : T'] -> [Γ |-[de] T ≅ T']) ->
  (forall T', [Γ |-[de] e' : T'] -> [Γ |-[de] T ≅ T']) ->
  [Γ |-[de] T ≅ tId A'' x'' y''] ->
  whnf T ->
  ∑ AT xT yT,
  [× T = tId AT xT yT,
    [Γ |-[de] A ≅ A'], [Γ |-[de] A ≅ AT], [Γ |-[de] A ≅ A''],
    [Γ |-[de] x ≅ x' : A], [Γ |-[de] x ≅ xT : A], [Γ |-[de] x ≅ x'' : A],
    [Γ |-[de] y ≅ y' : A], [Γ |-[de] y ≅ yT : A] & [Γ |-[de] y ≅ y'' : A]].
Proof.
  intros [? [? [[-> ????? he]]]%termGen'] [? [? [[-> ????? he']]]%termGen'] hty hty' htyconv ?.
  specialize (hty _ he) as (?&?&?&[-> ])%conv_id_r.
  2: now eapply type_isType ; boundary.
  specialize (hty' _ he') as []%id_ty_inj ; tea.
  eapply id_ty_inj in htyconv as [].
  do 3 eexists ; split.
  1: reflexivity.
  - etransitivity ; now symmetry.
  - now symmetry.
  - etransitivity ; now symmetry.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
  - now symmetry.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
  - now symmetry.
  - etransitivity ; symmetry ; tea ; symmetry ; now econstructor.
Qed.

(** ** Annotations of weak pairs *)

Section PairWAnnot.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  (** A weak pair can be re-annotated with any convertible Σ type. *)
  Lemma pairW_annot_conv {Γ gr A B A' B' a b} :
    [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
    [Γ |- a : A] -> [Γ |- b : B[a..]] ->
    [Γ |- tPairW gr A B a b ≅ tPairW gr A' B' a b : tSigW gr A B].
  Proof.
    intros hA hB hA' hB' hΣ ha hb.
    destruct (sigW_ty_inj _ _ _ _ _ hΣ) as [eA eB].
    assert [Γ |- a ≅ a : A] by now eapply TermRefl.
    eapply TermPairWCong; tea.
    - eapply TypeRefl; now constructor.
    - now eapply TermRefl.
    - now eapply wfTermConv.
    - eapply wfTermConv; tea.
      now eapply typing_subst1.
  Qed.

  Lemma prodRecMotive_conv_annot {Γ gr A B A' B' C C'} :
    [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
    [Γ,, tSigW gr A B |- C ≅ C'] ->
    [Γ,, A,, B |- prodRecMotive gr A B C ≅ prodRecMotive gr A' B' C'].
  Proof.
    intros hA hB hA' hB' hΣ hC.
    assert [|- Γ] by boundary.
    assert [|- Γ,, A] by now econstructor.
    assert [|- Γ,, A,, B] by now econstructor.
    pose proof (Hσ := prodRecMotive_well_subst (gr := gr) hA hB).
    eapply ty_conv_subst; [tea| |exact hC].
    inversion Hσ as [|? ? ? Htail Hhd]; subst.
    econstructor.
    1: now eapply subst_refl.
    cbn; unfold pairWVars.
    pose (ρ := wk_step B (@wk1 Γ A)).
    assert (HA1 : [Γ,, A,, B |- A⟨ρ⟩]) by now eapply wft_wk.
    assert [|- Γ,, A,, B,, A⟨ρ⟩] by now econstructor.
    assert (HB1 : [Γ,, A,, B,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩]) by now eapply wft_wk.
    assert (HA2 : [Γ,, A,, B |- A'⟨ρ⟩]) by now eapply wft_wk.
    assert [|- Γ,, A,, B,, A'⟨ρ⟩] by now econstructor.
    assert (HB2 : [Γ,, A,, B,, A'⟨ρ⟩ |- B'⟨wk_up A' ρ⟩]) by now eapply wft_wk.
    assert (hΣ' : [Γ,, A,, B |- (tSigW gr A B)⟨ρ⟩ ≅ (tSigW gr A' B')⟨ρ⟩]) by now eapply typing_wk.
    assert (eA : A⟨ρ⟩ = A⟨↑⟩⟨↑⟩) by (unfold ρ; now bsimpl).
    assert (eB : B⟨wk_up A ρ⟩ = B⟨upRen_term_term ↑⟩⟨upRen_term_term ↑⟩) by (unfold ρ; now bsimpl).
    assert (eA' : A'⟨ρ⟩ = A'⟨↑⟩⟨↑⟩) by (unfold ρ; now bsimpl).
    assert (eB' : B'⟨wk_up A' ρ⟩ = B'⟨upRen_term_term ↑⟩⟨upRen_term_term ↑⟩) by (unfold ρ; now bsimpl).
    rewrite <- eB, <- eA, <- eB', <- eA'.
    eapply convtm_meta_conv.
    1: eapply pairW_annot_conv; tea.
    + eapply typing_meta_conv.
      1: econstructor; tea; do 2 econstructor.
      now rewrite eA.
    + eapply typing_meta_conv.
      1: econstructor; tea; econstructor.
      rewrite eB; asimpl; rewrite rinstInst'_term; apply ext_term; now intros [|].
    + rewrite eB, eA; cbn; f_equal; asimpl; rewrite ?rinstInst'_term; apply ext_term; now intros [|].
    + reflexivity.
    Unshelve. all: exact de.
  Qed.

  (** Moving the motive and the branch of a weak Σ eliminator along a conversion of
      the weak Σ type. *)
  Lemma prodRec_conv_transport {Γ gr A B A' B' C C' u u'} :
    [Γ |-[de] tSigW gr A' B' ≅ tSigW gr A B] ->
    [Γ,, tSigW gr A' B' |-[de] C ≅ C'] ->
    [Γ,, A',, B' |-[de] u ≅ u' : prodRecMotive gr A' B' C] ->
    [Γ,, tSigW gr A B |-[de] C ≅ C'] × [Γ,, A,, B |-[de] u ≅ u' : prodRecMotive gr A B C].
  Proof.
    intros eΣ HC Hu.
    assert [Γ |-[de] tSigW gr A B] as HΣ by boundary.
    assert [Γ |-[de] tSigW gr A' B'] as HΣ' by boundary.
    pose proof HΣ as [HA HB]%sigW_ty_inv.
    pose proof HΣ' as [HA' HB']%sigW_ty_inv.
    assert [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B'] as eΣ' by (now eapply TypeSym).
    pose proof eΣ' as [eA eB]%sigW_ty_inj.
    assert [Γ,, tSigW gr A B |-[de] C ≅ C'] as HC2.
    { eapply stability ; [eassumption|].
      eapply conv_ccons ; tea.
      eapply ctx_refl ; boundary. }
    split ; [exact HC2|].
    eapply TermConv.
    + eapply stability ; [eassumption|].
      eapply conv_ccons ; [eapply conv_ccons|] ; tea.
      eapply ctx_refl ; boundary.
    + assert [Γ,, tSigW gr A B |-[de] C] by boundary.
      eapply TypeSym, (prodRecMotive_conv_annot (C := C) (C' := C)) ; tea.
      now eapply TypeRefl.
  Qed.

  (** Moving the branch of a weak Σ eliminator along a conversion of the weak Σ type. *)
  Lemma prodRec_ty_transport {Γ gr A B A' B' C u} :
    [Γ |-[de] tSigW gr A B ≅ tSigW gr A' B'] ->
    [Γ,, tSigW gr A B |-[de] C] ->
    [Γ,, A',, B' |-[de] u : prodRecMotive gr A' B' C] ->
    [Γ,, A,, B |-[de] u : prodRecMotive gr A B C].
  Proof.
    intros eΣ HC Hu.
    assert [Γ |-[de] tSigW gr A B] as HΣ by boundary.
    assert [Γ |-[de] tSigW gr A' B'] as HΣ' by boundary.
    pose proof HΣ as [HA HB]%sigW_ty_inv.
    pose proof HΣ' as [HA' HB']%sigW_ty_inv.
    pose proof eΣ as [eA eB]%sigW_ty_inj.
    eapply wfTermConv.
    + eapply stability ; [eassumption|].
      eapply conv_ccons ; [eapply conv_ccons|] ; tea.
      eapply ctx_refl ; boundary.
    + eapply TypeSym, (prodRecMotive_conv_annot (C := C) (C' := C)) ; tea.
      now eapply TypeRefl.
  Qed.

End PairWAnnot.
