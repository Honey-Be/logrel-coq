(** * LogRel.TypingProperties.SubstConsequences: consequences of stability by substitution. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition.

(** Many lemmas in this file, prefixed by an underscore, have extraneous premises, which we cannot remove immediately because of circular dependencies. The stronger version which one wants to use is the one without underscore. *)

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

Section MoreSubst.

  Context `{!TypingSubst de}.

  Lemma ctx_refl Γ :
    [|- Γ] ->
    [|- Γ ≅ Γ].
  Proof.
    induction 1.
    all: constructor; tea.
    now econstructor.
  Qed.

  Lemma subst_wk (Γ Δ Δ' : context) (ρ : Δ' ≤ Δ) σ :
    [|- Δ'] ->
    [Δ |-s σ : Γ] ->
    [Δ' |-s σ⟨ρ⟩ : Γ].
  Proof.
    intros ?.
    induction 1 as [|σ Γ A].
    1: now econstructor.
    econstructor.
    - asimpl ; cbn in * ; asimpl.
      eassumption.
    - asimpl ; cbn in * ; asimpl.
      unfold funcomp.
      eapply typing_meta_conv.
      1: eapply typing_wk ; eassumption.
      asimpl.
      reflexivity.
  Qed.

  Corollary well_subst_up (Γ Δ : context) A σ :
    [Δ |- A] ->
    [Δ |-s σ : Γ] ->
    [Δ ,, A |-s σ⟨↑⟩ : Γ].
  Proof.
    intros HA Hσ.
    eapply subst_wk with (ρ := wk_step A wk_id) in Hσ.
    - eapply well_subst_ext ; [|eassumption].
      bsimpl.
      now reflexivity.
    - econstructor.
      all: gen_typing.
  Qed.

  Lemma id_subst (Γ : context) :
    [|- Γ] ->
    [Γ |-s tRel : Γ].
  Proof.
    induction 1.
    all: econstructor.
    - eapply well_subst_ext.
      2: now eapply well_subst_up.
      now asimpl.
    - eapply typing_meta_conv.
      1: now do 2 econstructor.
      cbn ; now renamify.
  Qed.

  Lemma subst_refl (Γ Δ : context) σ :
    [Γ |-s σ : Δ] ->
    [Γ |-s σ ≅ σ : Δ].
  Proof.
    induction 1.
    all: econstructor ; tea.
    now eapply TermRefl.
  Qed.

  Theorem typing_subst1 Γ T :
  (forall (t : term), [Γ |- t : T] ->
    forall (A : term), [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall (t : term), [Γ |- t : T] ->
    forall (A u : term), [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A B : term), [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t'..]]) ×
  (forall (t t' : term), [Γ |- t ≅ t' : T] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t'..] : A[t..]]).
  Proof.
    repeat match goal with |- _ × _ => split end.
    all: intros * Ht * Hty.
    all: assert ([|- Γ]) by gen_typing.
    all: assert ([Γ |-s tRel : Γ]) as Hsubst by now eapply id_subst.
    3-4: apply subst_refl in Hsubst.
    all: first [eapply ty_subst| eapply tm_subst | eapply ty_conv_subst | eapply tm_conv_subst] ; tea.
    all: econstructor ; cbn ; refold ; now asimpl.
  Qed.

  Theorem typing_substmap1 Γ T :
  (forall (t : term), [Γ ,, T |- t : T⟨↑⟩] ->
    forall (A : term), [Γ,, T |- A] -> 
      [Γ,, T |- A[t]⇑]) ×
  (forall (t : term), [Γ ,, T |- t : T⟨↑⟩] ->
    forall (A u : term), [Γ,, T |- u : A] -> 
      [Γ,, T |- u[t]⇑ : A[t]⇑]) ×
  (forall (t t' : term), [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    forall (A B : term), [Γ,, T |- A ≅ B] ->
      [Γ,, T |- A[t]⇑ ≅ B[t']⇑]) ×
  (forall (t t' : term), [Γ ,, T |- t ≅ t' : T⟨↑⟩] ->
    forall (A u v : term), [Γ,, T |- u ≅ v : A] -> 
      [Γ,, T |- u[t]⇑ ≅ v[t']⇑ : A[t]⇑]).
  Proof.
    repeat match goal with |- _ × _ => split end.
    all: intros * Ht * Hty.
    all: assert ([|- Γ,, T] × [|- Γ]) as [] by (split; repeat boundary).
    all : assert (Hsubst : [Γ ,, T |-s ↑ >> tRel : Γ])
            by (change (?x >> ?y) with y⟨x⟩; eapply well_subst_up; [boundary| now eapply id_subst]).
    3-4: apply subst_refl in Hsubst.
    all: first [eapply ty_subst| eapply tm_subst | eapply ty_conv_subst | eapply tm_conv_subst] ; tea.
    all: econstructor ; cbn ; refold; bsimpl; try rewrite <- rinstInst'_term; tea.
  Qed.

  Lemma scons2_well_subst {Γ A B} : 
    (forall a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ |-s (b .: a ..) : (Γ ,, A),, B])
    × (forall a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] -> [Γ |-s (b .: a..) ≅ (b' .: a'..) : (Γ ,, A),, B]).
  Proof.
    assert (h : forall (a : term) σ, ↑ >> (a .: σ) =1 σ) by reflexivity.
    assert (h' : forall a σ t, t[↑ >> (a .: σ)] = t[σ]) by (intros; now setoid_rewrite h).
    split; intros; econstructor.
    - asimpl; econstructor.
      2: cbn; rewrite h'; now asimpl.
      asimpl; eapply id_subst; gen_typing.
    - cbn; now rewrite h'.
    - asimpl; econstructor.
      2: cbn; rewrite h'; now asimpl.
      asimpl; eapply subst_refl; eapply id_subst; gen_typing.
    - cbn; now rewrite h'.
  Qed.

  Lemma typing_subst2 {Γ A B} :
    [|- Γ] ->
    (forall P a b, [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ,, A,, B |- P] -> [Γ |- P[b .: a ..]])
    × (forall P P' a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : B[a..]] -> [Γ,, A ,, B |- P ≅ P'] -> [Γ |- P[b .: a..] ≅ P'[b' .: a'..]]).
  Proof.
    intros;split; intros.
    1: eapply ty_subst ; tea.
    2: eapply ty_conv_subst ; tea.
    all: now eapply scons2_well_subst.
  Qed.

  Lemma conv_well_subst1 (Γ : context) A A' :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    [Γ,, A |-s tRel : Γ,, A'].
  Proof.
    intros HA HA' Hconv.
    econstructor.
    - change (↑ >> tRel) with (tRel⟨↑⟩).
      eapply well_subst_up ; tea.
      now eapply id_subst ; gen_typing.
    - refold.
      eapply wfTermConv.
      1: constructor; [gen_typing|now econstructor].
      rewrite <- rinstInst'_term; do 2 erewrite <- wk1_ren_on; eapply typing_wk; tea.
      gen_typing.
  Qed.

  Theorem _stability1 (Γ : context) A A' :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
    × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
    × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
    × (forall (T t u : term),
          [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
  Proof.
    intros * ? ? Hconv.
    eapply (conv_well_subst1 _) in Hconv ; tea.
    pose proof (Hconv' := Hconv).
    apply subst_refl in Hconv'.
    assert [|- Γ,, A] by gen_typing.
    repeat match goal with |- _ × _ => split end.
    all: intros * Hty.
    4: eapply tm_conv_subst in Hty.
    3: eapply ty_conv_subst in Hty.
    2: eapply tm_subst in Hty.
    1: eapply ty_subst in Hty.
    all: repeat (rewrite idSubst_term in Hty ; [..|reflexivity]).
    all: eassumption.
  Qed.

  Lemma _conv_well_subst (Γ Δ : context) :
    [|- Γ] ->
    [ |- Γ ≅ Δ] ->
    [Γ |-s tRel : Δ].
  Proof.
    intros HΓ.
    induction 1 as [| * ? HA] in HΓ |- *.
    - now econstructor.
    - assert [Γ |- A] by now inversion HΓ.
      assert [|- Γ] by now inversion HΓ.
      econstructor ; tea.
      + eapply well_subst_ext, well_subst_up ; eauto.
        reflexivity.
      + eapply wfTermConv.
        1: econstructor; [gen_typing| now econstructor].
        rewrite <- rinstInst'_term; do 2 erewrite <- wk1_ren_on.
        now eapply typing_wk.
  Qed.

End MoreSubst.

(** Stability and symmetry with redundant hypothesis on the well-formed contexts *)

Section Stability.

  Context `{!TypingSubst de}.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-Δ] -> [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem _stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter; intros Γ * Hty; red.
    1: easy.
    all: intros ?? Hconv; eapply (_conv_well_subst _) in Hconv ; tea.
    all: pose proof (Hconv' := Hconv); apply  subst_refl in Hconv'.
    4: eapply tm_conv_subst in Hty.
    3: eapply ty_conv_subst in Hty.
    2: eapply tm_subst in Hty.
    1: eapply ty_subst in Hty.
    all: tea.
    all: repeat (rewrite idSubst_term in Hty ; [..|reflexivity]).
    all: eassumption.
  Qed.

  Definition _convCtxSym {Γ Δ} : [|- Δ] -> [|- Γ] -> [|- Δ ≅ Γ] -> [|- Γ ≅ Δ].
  Proof.
    induction 3.
    all: constructor; inversion H; inversion H0; subst; refold.
    1: now eauto.
    eapply _stability ; tea.
    1: now symmetry.
    now eauto.
  Qed.

End Stability.

Section ElimSuccHyp.

  Context `{!TypingSubst de}.

  Lemma elimSuccHypTy_ty {gp gq} Γ P :
    [|- Γ] ->
    [Γ,, tNat |- P] ->
    [Γ |-[ de ] elimSuccHypTy gp gq P].
  Proof.
    intros HΓ HP.
    unfold elimSuccHypTy.
    econstructor.
    1: now econstructor.
    eapply wft_simple_arr.
    1: now eapply HP.
    eapply ty_subst ; eauto.
    1: boundary.
    econstructor.
    - bsimpl.
      eapply well_subst_ext.
      2: eapply well_subst_up.
      3: eapply id_subst ; tea.
      2: now econstructor.
      now bsimpl.
    - cbn.
      econstructor.
      eapply typing_meta_conv.
      1: now do 2 econstructor ; tea ; econstructor.
      reflexivity.
  Qed.

  Lemma elimSuccHypTy_conv {gp gq} Γ P P' :
    [|- Γ] ->
    [Γ,, tNat |- P] ->
    [Γ,, tNat |- P ≅ P' ] ->
    [Γ |- elimSuccHypTy gp gq P ≅ elimSuccHypTy gp gq P'].
  Proof.
    intros.
    unfold elimSuccHypTy.
    constructor.
    2: constructor.
    1-2: now constructor.
    eapply convty_simple_arr; tea.
    eapply typing_substmap1; tea.
    do 2 constructor; refine (wfVar _ (in_here _ _)).
    constructor; boundary.
  Qed.

End ElimSuccHyp.

(** ** The motive of [prodrec] *)
Section ProdRecMotive.

  Context `{!TypingSubst de}.

  Lemma prodRecMotive_well_subst {gr Γ A B} :
    [Γ |- A] ->
    [Γ,, A |- B] ->
    [Γ,, A,, B |-s (pairWVars gr A B .: (↑ >> (↑ >> tRel))) : Γ,, tSigW gr A B].
  Proof.
    intros HA HB.
    assert [|- Γ] by boundary.
    assert [|- Γ,, A] by now econstructor.
    assert [|- Γ,, A,, B] by now econstructor.
    pose (ρ := wk_step B (@wk1 Γ A)).
    assert (HA' : [Γ,, A,, B |- A⟨ρ⟩]) by now eapply wft_wk.
    assert [|- Γ,, A,, B,, A⟨ρ⟩] by now econstructor.
    assert (HB' : [Γ,, A,, B,, A⟨ρ⟩ |- B⟨wk_up A ρ⟩]) by now eapply wft_wk.
    assert (eA : A⟨ρ⟩ = A⟨↑⟩⟨↑⟩) by (unfold ρ; now bsimpl).
    assert (eB : B⟨wk_up A ρ⟩ = B⟨upRen_term_term ↑⟩⟨upRen_term_term ↑⟩) by (unfold ρ; now bsimpl).
    econstructor.
    - eapply well_subst_ext.
      2: eapply well_subst_up; [tea|].
      2: eapply well_subst_up; [tea|].
      2: now eapply id_subst.
      now bsimpl.
    - cbn; unfold pairWVars; rewrite <- eA, <- eB.
      eapply typing_meta_conv.
      1: eapply wfTermPairW; tea.
      + eapply typing_meta_conv.
        1: econstructor; tea; do 2 econstructor.
        now rewrite eA.
      + eapply typing_meta_conv.
        1: econstructor; tea; econstructor.
        rewrite eB; asimpl; rewrite rinstInst'_term; apply ext_term; now intros [|].
      + rewrite eB, eA; cbn; f_equal; asimpl; rewrite ?rinstInst'_term; apply ext_term; now intros [|].
    Unshelve. all: exact de.
  Qed.

  Lemma prodRecMotive_ty {gr Γ A B C} :
    [Γ |- A] ->
    [Γ,, A |- B] ->
    [Γ,, tSigW gr A B |- C] ->
    [Γ,, A,, B |- prodRecMotive gr A B C].
  Proof.
    intros; assert [|- Γ] by boundary.
    eapply ty_subst; [econstructor; tea; now econstructor| now eapply prodRecMotive_well_subst | tea].
  Qed.

  Lemma prodRecMotive_conv {gr Γ A B C C'} :
    [Γ |- A] ->
    [Γ,, A |- B] ->
    [Γ,, tSigW gr A B |- C ≅ C'] ->
    [Γ,, A,, B |- prodRecMotive gr A B C ≅ prodRecMotive gr A B C'].
  Proof.
    intros; assert [|- Γ] by boundary.
    eapply ty_conv_subst; [econstructor; tea; now econstructor| | tea].
    eapply subst_refl; now eapply prodRecMotive_well_subst.
  Qed.

End ProdRecMotive.

(** ** The cons hypothesis of the list eliminator (graded fork, stage I4) *)
Section ElimConsHyp.

  Context `{!TypingSubst de}.

  Lemma consCtx_wf {Γ A} :
    [Γ |- A] ->
    [|- Γ,, A,, tList A⟨↑⟩] × [Γ,, A |- A⟨↑⟩] × [Γ,, A,, tList A⟨↑⟩ |- A⟨↑⟩⟨↑⟩].
  Proof.
    intros HA.
    assert [|- Γ] by boundary.
    assert [|- Γ,, A] by now econstructor.
    assert (HA1 : [Γ,, A |- A⟨↑⟩]) by (rewrite <- (wk1_ren_on Γ A A); now eapply wft_wk).
    assert [|- Γ,, A,, tList A⟨↑⟩] by (econstructor; tea; now econstructor).
    split; [|split]; tea.
    rewrite <- (wk1_ren_on (Γ,, A) (tList A⟨↑⟩) A⟨↑⟩); now eapply wft_wk.
  Qed.

  Lemma consMotive_well_subst {Γ A t} :
    [Γ |- A] ->
    [Γ,, A,, tList A⟨↑⟩ |- t : tList A⟨↑⟩⟨↑⟩] ->
    [Γ,, A,, tList A⟨↑⟩ |-s (t .: (↑ >> (↑ >> tRel))) : Γ,, tList A].
  Proof.
    intros HA Ht.
    pose proof (consCtx_wf HA) as (? & HA1 & ?).
    assert [|- Γ] by boundary.
    econstructor.
    - eapply well_subst_ext.
      2: eapply well_subst_up; [now econstructor|].
      2: eapply well_subst_up; [tea|].
      2: now eapply id_subst.
      now bsimpl.
    - cbn; eapply typing_meta_conv; [exact Ht|]; f_equal; asimpl; now rewrite rinstInst'_term.
  Qed.

  Lemma consMotive_well_subst_conv {Γ A t t'} :
    [Γ |- A] ->
    [Γ,, A,, tList A⟨↑⟩ |- t : tList A⟨↑⟩⟨↑⟩] ->
    [Γ,, A,, tList A⟨↑⟩ |- t ≅ t' : tList A⟨↑⟩⟨↑⟩] ->
    [Γ,, A,, tList A⟨↑⟩ |-s (t .: (↑ >> (↑ >> tRel))) ≅ (t' .: (↑ >> (↑ >> tRel))) : Γ,, tList A].
  Proof.
    intros HA Ht0 Ht.
    pose proof (h := consMotive_well_subst HA Ht0).
    apply subst_refl in h; inversion h; subst.
    econstructor; tea.
    cbn; eapply convtm_meta_conv; [exact Ht| |reflexivity]; f_equal; asimpl; now rewrite rinstInst'_term.
  Qed.

  Lemma consVars_ty {Γ A} :
    [Γ |- A] ->
    [Γ,, A,, tList A⟨↑⟩ |- consVars A : tList A⟨↑⟩⟨↑⟩].
  Proof.
    intros HA; pose proof (consCtx_wf HA) as (? & HA1 & HA2).
    unfold consVars; econstructor; tea.
    - eapply typing_meta_conv.
      1: econstructor; tea; do 2 econstructor.
      cbn; now bsimpl.
    - eapply typing_meta_conv.
      1: econstructor; tea; econstructor.
      reflexivity.
  Qed.

  Lemma rel0_ty {Γ A} :
    [Γ |- A] ->
    [Γ,, A,, tList A⟨↑⟩ |- tRel 0 : tList A⟨↑⟩⟨↑⟩].
  Proof.
    intros HA; pose proof (consCtx_wf HA) as (? & HA1 & HA2).
    eapply typing_meta_conv.
    1: econstructor; tea; econstructor.
    reflexivity.
  Qed.

  Lemma elimConsHypTy_ty {gp gq gr Γ A P} :
    [Γ |- A] ->
    [Γ,, tList A |- P] ->
    [Γ |- elimConsHypTy gp gq gr A P].
  Proof.
    intros HA HP.
    pose proof (consCtx_wf HA) as (? & HA1 & HA2).
    unfold elimConsHypTy; econstructor; tea; econstructor.
    1: now econstructor.
    eapply wft_simple_arr.
    all: eapply ty_subst; tea; eapply consMotive_well_subst; tea.
    1: now eapply rel0_ty.
    now eapply consVars_ty.
  Qed.

  Lemma elimConsHypTy_conv {gp gq gr Γ A A' P P'} :
    [Γ |- A] ->
    [Γ |- A ≅ A'] ->
    [Γ,, tList A |- P] ->
    [Γ,, tList A |- P ≅ P'] ->
    [Γ |- elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' P'].
  Proof.
    intros HA HAA' HP HPP'.
    pose proof (consCtx_wf HA) as (? & HA1 & HA2).
    assert [|- Γ] by boundary.
    assert [|- Γ,, A] by now econstructor.
    assert (eA1 : [Γ,, A |- A⟨↑⟩ ≅ A'⟨↑⟩]) by (rewrite <- (wk1_ren_on Γ A A), <- (wk1_ren_on Γ A A'); now eapply convty_wk).
    assert (eA2 : [Γ,, A,, tList A⟨↑⟩ |- A⟨↑⟩⟨↑⟩ ≅ A'⟨↑⟩⟨↑⟩]).
    { rewrite <- (wk1_ren_on (Γ,, A) (tList A⟨↑⟩) A⟨↑⟩), <- (wk1_ren_on (Γ,, A) (tList A⟨↑⟩) A'⟨↑⟩); now eapply convty_wk. }
    unfold elimConsHypTy; econstructor; tea; econstructor.
    1: now econstructor.
    1: now econstructor.
    eapply convty_simple_arr.
    - eapply ty_subst; tea; eapply consMotive_well_subst; tea; now eapply rel0_ty.
    - eapply ty_conv_subst; tea; eapply consMotive_well_subst_conv; tea.
      1: now eapply rel0_ty.
      now eapply TermRefl, rel0_ty.
    - eapply ty_conv_subst; tea; eapply consMotive_well_subst_conv; tea.
      1: now eapply consVars_ty.
      unfold consVars; eapply (TermConsCong (A' := A⟨↑⟩⟨↑⟩) (A'' := A'⟨↑⟩⟨↑⟩)); tea.
      1: now eapply TypeRefl.
      + eapply TermRefl, typing_meta_conv.
        1: econstructor; tea; do 2 econstructor.
        cbn; now bsimpl.
      + eapply TermRefl, typing_meta_conv.
        1: econstructor; tea; econstructor.
        reflexivity.
  Unshelve. all: exact de.
  Qed.

  Lemma consApp_ty {gp gq gr Γ A P hc hd tl r} :
    [Γ |- A] ->
    [Γ,, tList A |- P] ->
    [Γ |- hc : elimConsHypTy gp gq gr A P] ->
    [Γ |- hd : A] ->
    [Γ |- tl : tList A] ->
    [Γ |- r : P[tl..]] ->
    [Γ |- tApp gr (tApp gq (tApp gp hc hd) tl) r : P[(tCons A hd tl)..]].
  Proof.
    intros HA HP Hhc Hhd Htl Hr.
    assert [|- Γ] by boundary.
    assert (h1 := wfTermApp Hhc Hhd).
    rewrite consHyp_inst1 in h1.
    assert (h2 := wfTermApp h1 Htl).
    rewrite consHyp_inst2 in h2.
    assert [Γ |- tCons A hd tl : tList A] by now econstructor.
    eapply ty_simple_app; [| |exact h2|exact Hr].
    all: eapply typing_subst1; tea.
  Qed.

End ElimConsHyp.


(** *** Typing lemmas *)
(** Weak versions necessary to prove the boundary lemmas. Stronger versions follow. *)

Lemma idElimMotiveCtx {Γ A x} : 
[Γ |- A] ->
[Γ |- x : A] ->
[|- (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
Proof.
  intros; assert [|- Γ] by boundary.
  assert [|- Γ,, A] by now econstructor.
  econstructor; tea.
  econstructor.
  1: now eapply wft_wk.
  1:  eapply ty_wk; tea; econstructor; tea.
  rewrite wk1_ren_on; now eapply ty_var0.
Qed.

Lemma _idElimMotiveCtxConv `{!TypingSubst de} {Γ Γ' A A' x x'} :
[|- Γ ≅ Γ'] ->
[Γ |- A ≅ A'] ->
[Γ |- x ≅ x' : A] ->
[ |- (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)] ->
[ |- (Γ',, A'),, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0)] ->
[ |- (Γ',, A'),, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) ≅ (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
Proof.
  intros.
  assert [|- Γ] by boundary.
  assert [Γ |- A] by boundary.
  assert [Γ' |- A'] by boundary.
  eapply _convCtxSym ; tea.
  econstructor.
  1: econstructor; tea; now eapply ctx_refl.
  erewrite (wk1_irr (t:=A')), (wk1_irr (t:=x')) ; econstructor.
  1,2: eapply typing_wk; tea; gen_typing.
  rewrite wk1_ren_on; eapply TermRefl; now eapply ty_var0.
Qed.

(** ** Stage OB: typing of the reducts of observational equality

  The reducts of [tEq], [tEqTy], [tCast] and of J on a Forded reflexivity proof are well typed.
  These lemmas are the boundaries of the stage OB rules; they are proved before [boundary], from
  the premises of each rule. *)

Ltac obs_leaf := asimpl; rewrite ?rinstInst'_term;
  first [reflexivity
        | (eapply ext_term; intros [|[|n]]; reflexivity)
        | (etransitivity; [|apply instId'_term]; eapply ext_term; intros [|[|n]]; reflexivity)].

Lemma obs_sub_up1 B c : B[c .: (↑ >> tRel)] = B⟨upRen_term_term ↑⟩[c..].
Proof. obs_leaf. Qed.

Lemma obs_sub_up2 B c :
  B[c .: (↑ >> (↑ >> tRel))] = B⟨upRen_term_term ↑⟩⟨upRen_term_term ↑⟩[c..].
Proof. obs_leaf. Qed.

Lemma obs_sub_up22 P a b :
  P[b .: (a .: (↑ >> tRel))] = P⟨upRen_term_term (upRen_term_term ↑)⟩[b .: a..].
Proof. obs_leaf. Qed.

Section ObsTyping.
  Context `{!TypingSubst de}.

  Lemma obs_subst1_ty Γ A a T : [Γ |- a : A] -> [Γ,, A |- T] -> [Γ |- T[a..]].
  Proof. intros ha hT; exact (fst (typing_subst1 Γ A) a ha T hT). Qed.

  Lemma obs_subst1 Γ A a t T : [Γ |- a : A] -> [Γ,, A |- t : T] -> [Γ |- t[a..] : T[a..]].
  Proof. intros ha ht; exact (fst (snd (typing_subst1 Γ A)) a ha T t ht). Qed.

  Lemma obs_wk1 Γ A t T : [Γ |- A] -> [Γ |- t : T] -> [Γ,, A |- t⟨↑⟩ : T⟨↑⟩].
  Proof.
    intros hA ht; rewrite <- (wk1_ren_on Γ A t), <- (wk1_ren_on Γ A T).
    apply ty_wk; [apply wfc_cons; [exact (wfc_wft hA)|exact hA]|exact ht].
  Qed.

  Lemma obs_wft_up1 Γ A B T : [Γ |- A] -> [Γ |- B] -> [Γ,, B |- T] ->
    [Γ,, A,, B⟨↑⟩ |- T⟨upRen_term_term ↑⟩].
  Proof.
    intros hA hB hT.
    assert (hΓA : [|- Γ,, A]) by (apply wfc_cons; [exact (wfc_wft hA)|exact hA]).
    assert (hc : [|- Γ,, A,, B⟨@wk1 Γ A⟩]) by (apply wfc_cons; [exact hΓA|exact (wft_wk _ hΓA hB)]).
    pose proof (wft_wk (wk_up B (@wk1 Γ A)) hc hT) as h.
    rewrite !wk_up_wk1_ren_on, wk1_ren_on in h; exact h.
  Qed.

  Lemma obs_wkup1 Γ A B t T : [Γ |- A] -> [Γ |- B] -> [Γ,, B |- t : T] ->
    [Γ,, A,, B⟨↑⟩ |- t⟨upRen_term_term ↑⟩ : T⟨upRen_term_term ↑⟩].
  Proof.
    intros hA hB ht.
    assert (hΓA : [|- Γ,, A]) by (apply wfc_cons; [exact (wfc_wft hA)|exact hA]).
    assert (hc : [|- Γ,, A,, B⟨@wk1 Γ A⟩]) by (apply wfc_cons; [exact hΓA|exact (wft_wk _ hΓA hB)]).
    pose proof (ty_wk (wk_up B (@wk1 Γ A)) hc ht) as h.
    rewrite !wk_up_wk1_ren_on, wk1_ren_on in h; exact h.
  Qed.

  Lemma obs_prop_wk1 Γ A P : [Γ |- A] -> [Γ |- P : tProp] -> [Γ,, A |- P⟨↑⟩ : tProp].
  Proof. intros hA hP; exact (obs_wk1 _ _ _ _ hA hP). Qed.

  Lemma obs_rel0_prop Γ : [|- Γ] -> [Γ,, tProp |- tRel 0 : tProp].
  Proof. intros h; exact (ty_var0 (wfTypeProp h)). Qed.

  Lemma obs_pFalse Γ : [|- Γ] -> [Γ |- pFalse : tProp].
  Proof. intros h; exact (wfTermPall (wfTypeProp h) (obs_rel0_prop _ h)). Qed.

  Lemma obs_pImp Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pImp P Q : tProp].
  Proof. intros hP hQ; exact (wfTermPall (wfTypePrf hP) (obs_prop_wk1 _ _ _ (wfTypePrf hP) hQ)). Qed.

  Lemma obs_pTrue Γ : [|- Γ] -> [Γ |- pTrue : tProp].
  Proof.
    intros h; pose proof (obs_rel0_prop _ h) as hX.
    exact (wfTermPall (wfTypeProp h) (obs_pImp _ _ _ hX hX)).
  Qed.

  Lemma obs_pAnd Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pAnd P Q : tProp].
  Proof.
    intros hP hQ; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
    pose proof (obs_prop_wk1 _ _ _ hp hP) as hP1; pose proof (obs_prop_wk1 _ _ _ hp hQ) as hQ1.
    pose proof (obs_rel0_prop _ hΓ) as hX.
    exact (wfTermPall hp (obs_pImp _ _ _ (obs_pImp _ _ _ hP1 (obs_pImp _ _ _ hQ1 hX)) hX)).
  Qed.

  Lemma obs_pIff Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pIff P Q : tProp].
  Proof. intros hP hQ; exact (obs_pAnd _ _ _ (obs_pImp _ _ _ hP hQ) (obs_pImp _ _ _ hQ hP)). Qed.

  Lemma obs_papp_imp Γ P Q f p : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- f : tPrf (pImp P Q)] -> [Γ |- p : tPrf P] -> [Γ |- tPapp f p : tPrf Q].
  Proof.
    intros hP hQ hf hp.
    pose proof (wfTermPapp (wfTypePrf hP) (obs_prop_wk1 _ _ _ (wfTypePrf hP) hQ) hf hp) as h.
    rewrite shift_subst1 in h; exact h.
  Qed.

  Lemma obs_plam_imp Γ P Q t : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ,, tPrf P |- t : tPrf Q⟨↑⟩] -> [Γ |- tPlam (tPrf P) t : tPrf (pImp P Q)].
  Proof.
    intros hP hQ ht.
    exact (wfTermPlam (wfTypePrf hP) (obs_prop_wk1 _ _ _ (wfTypePrf hP) hQ) ht).
  Qed.

  Lemma obs_and_inst Γ P Q R e : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- R : tProp] ->
    [Γ |- e : tPrf (pAnd P Q)] -> [Γ |- tPapp e R : tPrf (pImp (pImp P (pImp Q R)) R)].
  Proof.
    intros hP hQ hR he; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
    pose proof (obs_prop_wk1 _ _ _ hp hP) as hP1; pose proof (obs_prop_wk1 _ _ _ hp hQ) as hQ1.
    pose proof (obs_rel0_prop _ hΓ) as hX.
    pose proof (wfTermPapp hp (obs_pImp _ _ _ (obs_pImp _ _ _ hP1 (obs_pImp _ _ _ hQ1 hX)) hX) he hR)
      as h1.
    rewrite !pImp_subst, !shift_subst1 in h1; exact h1.
  Qed.

  Lemma obs_K Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- tPlam (tPrf P) (tPlam (tPrf Q⟨↑⟩) (tRel 1)) : tPrf (pImp P (pImp Q P))].
  Proof.
    intros hP hQ; pose proof (wfTypePrf hP) as hP'.
    apply obs_plam_imp; [exact hP|exact (obs_pImp _ _ _ hQ hP)|]; rewrite pImp_ren.
    pose proof (obs_prop_wk1 _ _ _ hP' hQ) as hQ1; pose proof (obs_prop_wk1 _ _ _ hP' hP) as hP1.
    apply obs_plam_imp; [exact hQ1|exact hP1|].
    exact (obs_wk1 _ _ _ _ (wfTypePrf hQ1) (ty_var0 hP')).
  Qed.

  Lemma obs_K2 Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- tPlam (tPrf P) (tPlam (tPrf Q⟨↑⟩) (tRel 0)) : tPrf (pImp P (pImp Q Q))].
  Proof.
    intros hP hQ; pose proof (wfTypePrf hP) as hP'.
    apply obs_plam_imp; [exact hP|exact (obs_pImp _ _ _ hQ hQ)|]; rewrite pImp_ren.
    pose proof (obs_prop_wk1 _ _ _ hP' hQ) as hQ1.
    apply obs_plam_imp; [exact hQ1|exact hQ1|].
    exact (ty_var0 (wfTypePrf hQ1)).
  Qed.

  Lemma obs_pFst Γ P Q e : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- e : tPrf (pAnd P Q)] -> [Γ |- pFst P Q e : tPrf P].
  Proof.
    intros hP hQ he; unfold pFst.
    exact (obs_papp_imp _ _ _ _ _ (obs_pImp _ _ _ hP (obs_pImp _ _ _ hQ hP)) hP
      (obs_and_inst _ _ _ _ _ hP hQ hP he) (obs_K _ _ _ hP hQ)).
  Qed.

  Lemma obs_pSnd Γ P Q e : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- e : tPrf (pAnd P Q)] -> [Γ |- pSnd P Q e : tPrf Q].
  Proof.
    intros hP hQ he; unfold pSnd.
    exact (obs_papp_imp _ _ _ _ _ (obs_pImp _ _ _ hP (obs_pImp _ _ _ hQ hQ)) hQ
      (obs_and_inst _ _ _ _ _ hP hQ hQ he) (obs_K2 _ _ _ hP hQ)).
  Qed.

  (** Proofs of equalities. *)
  Lemma obs_eqSym Γ A a b e : [Γ |- A] -> [Γ |- a : A] -> [Γ |- b : A] ->
    [Γ |- e : tPrf (tEq A a b)] -> [Γ |- eqSym A a b e : tPrf (tEq A b a)].
  Proof.
    intros hA ha hb he; unfold eqSym.
    assert (hP : [Γ,, A |- tEq A⟨↑⟩ (tRel 0) a⟨↑⟩ : tProp])
      by (apply wfTermEq; [exact (wft_wk1 hA hA)|exact (ty_var0 hA)|exact (obs_wk1 _ _ _ _ hA ha)]).
    assert (hd : [Γ |- tEqRefl A a : tPrf (tEq A⟨↑⟩ (tRel 0) a⟨↑⟩)[a..]])
      by (eapply typing_meta_conv; [now eapply wfTermEqRefl|cbn; now rewrite !shift_subst1]).
    pose proof (wfTermEqTransp hA ha hP hb he hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  Lemma obs_eqTrans Γ A a b c e1 e2 : [Γ |- A] -> [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- c : A] ->
    [Γ |- e1 : tPrf (tEq A a b)] -> [Γ |- e2 : tPrf (tEq A b c)] ->
    [Γ |- eqTrans A a b c e1 e2 : tPrf (tEq A a c)].
  Proof.
    intros hA ha hb hc he1 he2; unfold eqTrans.
    assert (hP : [Γ,, A |- tEq A⟨↑⟩ a⟨↑⟩ (tRel 0) : tProp])
      by (apply wfTermEq; [exact (wft_wk1 hA hA)|exact (obs_wk1 _ _ _ _ hA ha)|exact (ty_var0 hA)]).
    assert (hd : [Γ |- e1 : tPrf (tEq A⟨↑⟩ a⟨↑⟩ (tRel 0))[b..]])
      by (eapply typing_meta_conv; [exact he1|cbn; now rewrite !shift_subst1]).
    pose proof (wfTermEqTransp hA hb hP hc he2 hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  Lemma obs_eqAp Γ A B a b f e : [Γ |- A] -> [Γ |- B] -> [Γ,, A |- f : B⟨↑⟩] ->
    [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- e : tPrf (tEq A a b)] ->
    [Γ |- eqAp A B a b f e : tPrf (tEq B f[a..] f[b..])].
  Proof.
    intros hA hB hf ha hb he; unfold eqAp.
    assert (hfa : [Γ |- f[a..] : B])
      by (eapply typing_meta_conv; [exact (obs_subst1 _ _ _ _ _ ha hf)|now rewrite shift_subst1]).
    assert (hP : [Γ,, A |- tEq B⟨↑⟩ f[a..]⟨↑⟩ f : tProp])
      by (apply wfTermEq; [exact (wft_wk1 hA hB)|exact (obs_wk1 _ _ _ _ hA hfa)|exact hf]).
    assert (hd : [Γ |- tEqRefl B f[a..] : tPrf (tEq B⟨↑⟩ f[a..]⟨↑⟩ f)[a..]])
      by (eapply typing_meta_conv; [now eapply wfTermEqRefl|cbn; now rewrite !shift_subst1]).
    pose proof (wfTermEqTransp hA ha hP hb he hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  Lemma obs_eqTyAp Γ A a b B e : [Γ |- A] -> [Γ,, A |- B] ->
    [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- e : tPrf (tEq A a b)] ->
    [Γ |- eqTyAp A a b B e : tPrf (tEqTy B[a..] B[b..])].
  Proof.
    intros hA hB ha hb he; unfold eqTyAp.
    assert (hBa : [Γ |- B[a..]]) by exact (obs_subst1_ty _ _ _ _ ha hB).
    assert (hP : [Γ,, A |- tEqTy B[a..]⟨↑⟩ B : tProp])
      by (apply wfTermEqTy; [exact (wft_wk1 hA hBa)|exact hB]).
    assert (hd : [Γ |- tEqTyRefl B[a..] : tPrf (tEqTy B[a..]⟨↑⟩ B)[a..]])
      by (eapply typing_meta_conv; [now eapply wfTermEqTyRefl|cbn; now rewrite !shift_subst1]).
    pose proof (wfTermEqTransp hA ha hP hb he hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  (** Reducts of [tEq] and [tEqTy]. *)
  Lemma obs_eqPi Γ gr A B f g : [Γ |- A] -> [Γ,, A |- B] ->
    [Γ |- f : tProd gr A B] -> [Γ |- g : tProd gr A B] -> [Γ |- eqPi gr A B f g : tProp].
  Proof.
    intros hA hB hf hg; unfold eqPi.
    exact (wfTermPall hA (wfTermEq hB (typing_eta _ _ _ _ hA hB hf) (typing_eta _ _ _ _ hA hB hg))).
  Qed.

  Lemma obs_eqSigLike Γ A B a b a' b' : [Γ |- A] -> [Γ,, A |- B] ->
    [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ |- a' : A] -> [Γ |- b' : B[a'..]] ->
    [Γ |- eqSigLike A B a b a' b' : tProp].
  Proof.
    intros hA hB ha hb ha' hb'; unfold eqSigLike.
    assert (hE : [Γ |- tEq A a a' : tProp]) by now apply wfTermEq.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (obs_subst1_ty _ _ _ _ ha hB) as hBa.
    pose proof (obs_subst1_ty _ _ _ _ ha' hB) as hBa'.
    assert (hq : [Γ,, tPrf (tEq A a a') |- eqTyAp A⟨↑⟩ a⟨↑⟩ a'⟨↑⟩ B⟨upRen_term_term ↑⟩ (tRel 0)
      : tPrf (tEqTy B[a..]⟨↑⟩ B[a'..]⟨↑⟩)]).
    { eapply typing_meta_conv.
      1: eapply obs_eqTyAp.
      1: exact (wft_wk1 hE' hA).
      1: exact (obs_wft_up1 _ _ _ _ hE' hA hB).
      1: exact (obs_wk1 _ _ _ _ hE' ha).
      1: exact (obs_wk1 _ _ _ _ hE' ha').
      1: exact (ty_var0 hE').
      now asimpl. }
    apply obs_pAnd; [exact hE|].
    apply wfTermPall; [exact hE'|].
    apply wfTermEq; [exact (wft_wk1 hE' hBa')| |exact (obs_wk1 _ _ _ _ hE' hb')].
    exact (wfTermCast (wft_wk1 hE' hBa) (wft_wk1 hE' hBa') hq (obs_wk1 _ _ _ _ hE' hb)).
  Qed.

  Lemma obs_wft_subst_up2 Γ X Y A B c : [Γ |- X] -> [Γ,, X |- Y] -> [Γ |- A] -> [Γ,, A |- B] ->
    [Γ,, X,, Y |- c : A⟨↑⟩⟨↑⟩] -> [Γ,, X,, Y |- B[c .: (↑ >> (↑ >> tRel))]].
  Proof.
    intros hX hY hA hB hc.
    pose proof (obs_wft_up1 _ _ _ _ hX hA hB) as hB1.
    pose proof (wft_wk1 hX hA) as hA1.
    pose proof (obs_wft_up1 _ _ _ _ hY hA1 hB1) as hB2.
    rewrite obs_sub_up2.
    exact (obs_subst1_ty _ _ _ _ hc hB2).
  Qed.

  Lemma obs_cast10 Γ X A A' : [Γ |- A] -> [Γ |- A'] -> X = tPrf (tEqTy A A') ->
    [Γ,, X,, A⟨↑⟩ |- tCast A⟨↑⟩⟨↑⟩ A'⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0) : A'⟨↑⟩⟨↑⟩].
  Proof.
    intros hA hA' ->.
    assert (hE : [Γ |- tEqTy A A' : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (wft_wk1 hE' hA) as hA1.
    exact (wfTermCast (wft_wk1 hA1 hA1) (wft_wk1 hA1 (wft_wk1 hE' hA'))
      (obs_wk1 _ _ _ _ hA1 (ty_var0 hE')) (ty_var0 hA1)).
  Qed.

  Lemma obs_eqTyPiRest Γ A B A' B' : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- eqTyPiRest A B A' B' : tProp].
  Proof.
    intros hA hB hA' hB'; unfold eqTyPiRest.
    assert (hE : [Γ |- tEqTy A' A : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (wft_wk1 hE' hA') as hA'1.
    pose proof (obs_cast10 _ _ _ _ hA' hA eq_refl) as hc.
    pose proof (obs_wft_subst_up2 _ _ _ _ _ _ hE' hA'1 hA hB hc) as hBs.
    pose proof (obs_wft_up1 _ _ _ _ hE' hA' hB') as hB'1.
    exact (wfTermPall hE' (wfTermPall hA'1 (wfTermEqTy hBs hB'1))).
  Qed.

  Lemma obs_eqTySigRest Γ A B A' B' : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- eqTySigRest A B A' B' : tProp].
  Proof.
    intros hA hB hA' hB'; unfold eqTySigRest.
    assert (hE : [Γ |- tEqTy A A' : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (wft_wk1 hE' hA) as hA1.
    pose proof (obs_cast10 _ _ _ _ hA hA' eq_refl) as hc.
    pose proof (obs_wft_subst_up2 _ _ _ _ _ _ hE' hA1 hA' hB' hc) as hB's.
    pose proof (obs_wft_up1 _ _ _ _ hE' hA hB) as hB1.
    exact (wfTermPall hE' (wfTermPall hA1 (wfTermEqTy hB1 hB's))).
  Qed.

  Lemma obs_eqTyIdRest Γ A x y A' x' y' : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
    [Γ |- A'] -> [Γ |- x' : A'] -> [Γ |- y' : A'] -> [Γ |- eqTyIdRest A x y A' x' y' : tProp].
  Proof.
    intros hA hx hy hA' hx' hy'; unfold eqTyIdRest.
    assert (hE : [Γ |- tEqTy A A' : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (wft_wk1 hE' hA) as hA1; pose proof (wft_wk1 hE' hA') as hA'1.
    apply wfTermPall; [exact hE'|].
    apply obs_pAnd; apply wfTermEq; try exact hA'1.
    - exact (wfTermCast hA1 hA'1 (ty_var0 hE') (obs_wk1 _ _ _ _ hE' hx)).
    - exact (obs_wk1 _ _ _ _ hE' hx').
    - exact (wfTermCast hA1 hA'1 (ty_var0 hE') (obs_wk1 _ _ _ _ hE' hy)).
    - exact (obs_wk1 _ _ _ _ hE' hy').
  Qed.

  Lemma obs_prf_ty_inv Γ P : [Γ |- tPrf P] -> [Γ |- P : tProp].
  Proof.
    intros Hty.
    inversion Hty ; subst ; refold.
    - easy.
    - eapply _termGen in H as (?&[]&_) ; subst; easy.
  Qed.

  Lemma obs_eqTyRed Γ A B : isHeadType A -> isHeadType B -> [Γ |- A] -> [Γ |- B] ->
    [Γ |- eqTyRed A B : tProp].
  Proof.
    intros hA hB tA tB; pose proof (wfc_wft tA) as hΓ.
    destruct hA, hB; cbn; try exact (obs_pFalse _ hΓ); try exact (obs_pTrue _ hΓ).
    - destruct (Nat.eqb gr gr0); [|exact (obs_pFalse _ hΓ)].
      apply prod_ty_inv in tA as [], tB as [].
      apply obs_pAnd; [now apply wfTermEqTy|now apply obs_eqTyPiRest].
    - destruct (Nat.eqb gr gr0); [|exact (obs_pFalse _ hΓ)].
      apply sig_ty_inv in tA as [], tB as [].
      apply obs_pAnd; [now apply wfTermEqTy|now apply obs_eqTySigRest].
    - apply id_ty_inv in tA as [], tB as [].
      apply obs_pAnd; [now apply wfTermEqTy|now apply obs_eqTyIdRest].
    - destruct (Nat.eqb gr gr0); [|exact (obs_pFalse _ hΓ)].
      apply sigW_ty_inv in tA as [], tB as [].
      apply obs_pAnd; [now apply wfTermEqTy|now apply obs_eqTySigRest].
    - apply list_ty_inv in tA, tB; now apply wfTermEqTy.
    - apply obs_prf_ty_inv in tA, tB; now apply obs_pIff.
  Qed.

  (** Substitutions under one or two binders. *)
  Lemma obs_wft_subst_up1 Γ X A B c : [Γ |- X] -> [Γ |- A] -> [Γ,, A |- B] ->
    [Γ,, X |- c : A⟨↑⟩] -> [Γ,, X |- B[c .: (↑ >> tRel)]].
  Proof.
    intros hX hA hB hc.
    pose proof (obs_wft_up1 _ _ _ _ hX hA hB) as hB1.
    rewrite obs_sub_up1.
    exact (obs_subst1_ty _ _ _ _ hc hB1).
  Qed.

  Lemma obs_wft_up2 Γ X A B P : [Γ |- X] -> [Γ |- A] -> [Γ,, A |- B] -> [Γ,, A,, B |- P] ->
    [Γ,, X,, A⟨↑⟩,, B⟨upRen_term_term ↑⟩ |- P⟨upRen_term_term (upRen_term_term ↑)⟩].
  Proof.
    intros hX hA hB hP.
    pose proof (wft_wk1 hX hA) as hA1.
    pose proof (obs_wft_up1 _ _ _ _ hX hA hB) as hB1.
    assert (hc : [|- Γ,, X,, A⟨↑⟩,, B⟨upRen_term_term ↑⟩])
      by (apply wfc_cons; [apply wfc_cons; [exact (wfc_wft hA1)|exact hA1]|exact hB1]).
    rewrite <- (wk1_ren_on Γ X A), <- (wk_up_wk1_ren_on Γ A X B) in hc.
    pose proof (wft_wk (wk_up B (wk_up A (@wk1 Γ X))) hc hP) as h.
    replace P⟨upRen_term_term (upRen_term_term ↑)⟩ with P⟨wk_up B (wk_up A (@wk1 Γ X))⟩
      by now bsimpl.
    rewrite <- (wk1_ren_on Γ X A), <- (wk_up_wk1_ren_on Γ A X B).
    exact h.
  Qed.

  Lemma obs_subst2_up Γ X A B P a b : [Γ |- X] -> [Γ |- A] -> [Γ,, A |- B] -> [Γ,, A,, B |- P] ->
    [Γ,, X |- a : A⟨↑⟩] -> [Γ,, X |- b : B⟨upRen_term_term ↑⟩[a..]] ->
    [Γ,, X |- P[b .: (a .: (↑ >> tRel))]].
  Proof.
    intros hX hA hB hP ha hb.
    pose proof (obs_wft_up2 _ _ _ _ _ hX hA hB hP) as hP2.
    rewrite obs_sub_up22.
    exact (fst (typing_subst2 (A := A⟨↑⟩) (B := B⟨upRen_term_term ↑⟩) (wfc_ty ha)) _ _ _ ha hb hP2).
  Qed.

  Lemma obs_subst2_up_conv Γ X A B P a a' b b' : [Γ |- X] -> [Γ |- A] -> [Γ,, A |- B] ->
    [Γ,, A,, B |- P] ->
    [Γ,, X |- a ≅ a' : A⟨↑⟩] -> [Γ,, X |- b ≅ b' : B⟨upRen_term_term ↑⟩[a..]] ->
    [Γ,, X |- P[b .: (a .: (↑ >> tRel))] ≅ P[b' .: (a' .: (↑ >> tRel))]].
  Proof.
    intros hX hA hB hP ha hb.
    pose proof (obs_wft_up2 _ _ _ _ _ hX hA hB hP) as hP2.
    rewrite !obs_sub_up22.
    exact (snd (typing_subst2 (A := A⟨↑⟩) (B := B⟨upRen_term_term ↑⟩)
      (wfc_cons (wfc_wft hX) hX)) _ _ _ _ _ _ ha hb (TypeRefl hP2)).
  Qed.

  (** Reducts of [tCast]. *)
  Lemma castPi_eq1 A B A' B' D :
    (tPall A'⟨↑⟩ (tEqTy B[(tCast A'⟨↑⟩⟨↑⟩ A⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]
      B'⟨upRen_term_term ↑⟩))⟨upRen_term_term ↑⟩[D..]
    = tPall A'⟨↑⟩ (tEqTy B[(tCast A'⟨↑⟩⟨↑⟩ A⟨↑⟩⟨↑⟩ D⟨↑⟩ (tRel 0)) .: (↑ >> (↑ >> tRel))]
      B'⟨upRen_term_term ↑⟩).
  Proof. cbn; f_equal; [|f_equal]; obs_leaf. Qed.

  Lemma castPi_eq2 A B A' B' D :
    (tEqTy B[(tCast A'⟨↑⟩⟨↑⟩ A⟨↑⟩⟨↑⟩ D⟨↑⟩ (tRel 0)) .: (↑ >> (↑ >> tRel))]
      B'⟨upRen_term_term ↑⟩)[(tRel 0)..]
    = tEqTy B[(tCast A'⟨↑⟩ A⟨↑⟩ D (tRel 0)) .: (↑ >> tRel)] B'.
  Proof. cbn; f_equal; obs_leaf. Qed.

  Lemma obs_castPi Γ gr A B A' B' e f : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (eqTyPi A B A' B')] -> [Γ |- f : tProd gr A B] ->
    [Γ |- castPi gr A B A' B' e f : tProd gr A' B'].
  Proof.
    intros hA hB hA' hB' he hf; unfold castPi; cbv zeta.
    assert (hE : [Γ |- tEqTy A' A : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (obs_eqTyPiRest _ _ _ _ _ hA hB hA' hB') as hR.
    assert (hdom : [Γ |- castPiDom A B A' B' e : tPrf (tEqTy A' A)])
      by (unfold castPiDom; exact (obs_pFst _ _ _ _ hE hR he)).
    pose proof (obs_pSnd _ _ _ _ hE hR he) as hsnd.
    generalize (castPiDom A B A' B' e) hdom; clear hdom; intros dom hdom.
    generalize (pSnd (tEqTy A' A) (eqTyPiRest A B A' B') e) hsnd; clear hsnd; intros snd hsnd.
    pose proof (wft_wk1 hA' hA') as hA'1; pose proof (wft_wk1 hA' hA) as hA1.
    pose proof (obs_wk1 _ _ _ _ hA' hdom) as hD.
    set (D := dom⟨↑⟩) in *.
    assert (ha : [Γ,, A' |- tCast A'⟨↑⟩ A⟨↑⟩ D (tRel 0) : A⟨↑⟩])
      by exact (wfTermCast hA'1 hA1 hD (ty_var0 hA')).
    pose proof (obs_wft_subst_up1 _ _ _ _ _ hA' hA hB ha) as hBa.
    (* the proof of equality of the codomains *)
    assert (hbody : [Γ,, tPrf (tEqTy A' A) |- tPall A'⟨↑⟩ (tEqTy B[(tCast A'⟨↑⟩⟨↑⟩ A⟨↑⟩⟨↑⟩ (tRel 1)
      (tRel 0)) .: (↑ >> (↑ >> tRel))] B'⟨upRen_term_term ↑⟩) : tProp]).
    { pose proof (wft_wk1 hE' hA') as hA'E.
      pose proof (obs_cast10 _ _ _ _ hA' hA eq_refl) as hc.
      exact (wfTermPall hA'E (wfTermEqTy (obs_wft_subst_up2 _ _ _ _ _ _ hE' hA'E hA hB hc)
        (obs_wft_up1 _ _ _ _ hE' hA' hB'))). }
    pose proof (obs_wkup1 _ _ _ _ _ hA' hE' hbody) as hbody1.
    pose proof (obs_wk1 _ _ _ _ hA' hsnd) as hsnd1.
    unfold eqTyPiRest in hsnd1.
    pose proof (wfTermPapp (wft_wk1 hA' hE') hbody1 hsnd1 hD) as h1.
    rewrite castPi_eq1 in h1.
    assert (hXY : [Γ,, A',, A'⟨↑⟩ |- tEqTy B[(tCast A'⟨↑⟩⟨↑⟩ A⟨↑⟩⟨↑⟩ D⟨↑⟩ (tRel 0))
      .: (↑ >> (↑ >> tRel))] B'⟨upRen_term_term ↑⟩ : tProp]).
    { pose proof (wft_wk1 hA'1 hA'1) as hA'2.
      assert (hc : [Γ,, A',, A'⟨↑⟩ |- tCast A'⟨↑⟩⟨↑⟩ A⟨↑⟩⟨↑⟩ D⟨↑⟩ (tRel 0) : A⟨↑⟩⟨↑⟩])
        by exact (wfTermCast hA'2 (wft_wk1 hA'1 hA1) (obs_wk1 _ _ _ _ hA'1 hD) (ty_var0 hA'1)).
      exact (wfTermEqTy (obs_wft_subst_up2 _ _ _ _ _ _ hA' hA'1 hA hB hc)
        (obs_wft_up1 _ _ _ _ hA' hA' hB')). }
    pose proof (wfTermPapp hA'1 hXY h1 (ty_var0 hA')) as h2.
    rewrite castPi_eq2 in h2.
    apply wfTermLam; [exact hA'|].
    apply wfTermCast; [exact hBa|exact hB'|exact h2|].
    rewrite obs_sub_up1.
    exact (wfTermApp (obs_wk1 _ _ _ _ hA' hf) ha).
  Qed.

  Lemma castSig_eq1 A B A' B' D :
    (tPall A⟨↑⟩ (tEqTy B⟨upRen_term_term ↑⟩
      B'[(tCast A⟨↑⟩⟨↑⟩ A'⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]))[D..]
    = tPall A (tEqTy B B'[(tCast A⟨↑⟩ A'⟨↑⟩ D⟨↑⟩ (tRel 0)) .: (↑ >> tRel)]).
  Proof. cbn; f_equal; [|f_equal]; obs_leaf. Qed.

  Lemma castSig_eq2 A B A' B' D a :
    (tEqTy B B'[(tCast A⟨↑⟩ A'⟨↑⟩ D⟨↑⟩ (tRel 0)) .: (↑ >> tRel)])[a..]
    = tEqTy B[a..] B'[(tCast A A' D a)..].
  Proof. cbn; f_equal; obs_leaf. Qed.

  Lemma obs_castSigDom Γ A B A' B' e : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (eqTySig A B A' B')] -> [Γ |- castSigDom A B A' B' e : tPrf (tEqTy A A')].
  Proof.
    intros hA hB hA' hB' he; unfold castSigDom.
    assert (hE : [Γ |- tEqTy A A' : tProp]) by now apply wfTermEqTy.
    exact (obs_pFst _ _ _ _ hE (obs_eqTySigRest _ _ _ _ _ hA hB hA' hB') he).
  Qed.

  Lemma obs_castSigFst Γ A B A' B' e a : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (eqTySig A B A' B')] -> [Γ |- a : A] -> [Γ |- castSigFst A B A' B' e a : A'].
  Proof.
    intros hA hB hA' hB' he ha; unfold castSigFst.
    exact (wfTermCast hA hA' (obs_castSigDom _ _ _ _ _ _ hA hB hA' hB' he) ha).
  Qed.

  Lemma obs_castSigSnd Γ A B A' B' e a b : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (eqTySig A B A' B')] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
    [Γ |- castSigSnd A B A' B' e a b : B'[(castSigFst A B A' B' e a)..]].
  Proof.
    intros hA hB hA' hB' he ha hb; unfold castSigSnd, castSigFst.
    assert (hE : [Γ |- tEqTy A A' : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (obs_eqTySigRest _ _ _ _ _ hA hB hA' hB') as hR.
    pose proof (obs_castSigDom _ _ _ _ _ _ hA hB hA' hB' he) as hdom.
    pose proof (obs_pSnd _ _ _ _ hE hR he) as hsnd.
    generalize (castSigDom A B A' B' e) hdom; clear hdom; intros dom hdom.
    generalize (pSnd (tEqTy A A') (eqTySigRest A B A' B') e) hsnd; clear hsnd; intros snd hsnd.
    unfold eqTySigRest in hsnd.
    assert (hbody : [Γ,, tPrf (tEqTy A A') |- tPall A⟨↑⟩ (tEqTy B⟨upRen_term_term ↑⟩
      B'[(tCast A⟨↑⟩⟨↑⟩ A'⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]) : tProp]).
    { pose proof (wft_wk1 hE' hA) as hAE.
      pose proof (obs_cast10 _ _ _ _ hA hA' eq_refl) as hc.
      exact (wfTermPall hAE (wfTermEqTy (obs_wft_up1 _ _ _ _ hE' hA hB)
        (obs_wft_subst_up2 _ _ _ _ _ _ hE' hAE hA' hB' hc))). }
    pose proof (wfTermPapp hE' hbody hsnd hdom) as h1.
    rewrite castSig_eq1 in h1.
    assert (hXY : [Γ,, A |- tEqTy B B'[(tCast A⟨↑⟩ A'⟨↑⟩ dom⟨↑⟩ (tRel 0)) .: (↑ >> tRel)] : tProp]).
    { assert (hc : [Γ,, A |- tCast A⟨↑⟩ A'⟨↑⟩ dom⟨↑⟩ (tRel 0) : A'⟨↑⟩])
        by exact (wfTermCast (wft_wk1 hA hA) (wft_wk1 hA hA') (obs_wk1 _ _ _ _ hA hdom) (ty_var0 hA)).
      exact (wfTermEqTy hB (obs_wft_subst_up1 _ _ _ _ _ hA hA' hB' hc)). }
    pose proof (wfTermPapp hA hXY h1 ha) as h2.
    rewrite castSig_eq2 in h2.
    apply wfTermCast; [exact (obs_subst1_ty _ _ _ _ ha hB)| |exact h2|exact hb].
    exact (obs_subst1_ty _ _ _ _ (wfTermCast hA hA' hdom ha) hB').
  Qed.

  Lemma obs_castSig Γ gr A B A' B' e t : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (eqTySig A B A' B')] -> [Γ |- t : tSig gr A B] ->
    [Γ |- castSig gr A B A' B' e t : tSig gr A' B'].
  Proof.
    intros hA hB hA' hB' he ht; unfold castSig.
    apply wfTermPair; [exact hA'|exact hB'| |].
    - exact (obs_castSigFst _ _ _ _ _ _ _ hA hB hA' hB' he (wfTermFst ht)).
    - exact (obs_castSigSnd _ _ _ _ _ _ _ _ hA hB hA' hB' he (wfTermFst ht) (wfTermSnd ht)).
  Qed.

  Lemma obs_castSigW Γ gr A B A' B' e a b : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] ->
    [Γ,, A' |- B'] -> [Γ |- e : tPrf (eqTySig A B A' B')] -> [Γ |- a : A] -> [Γ |- b : B[a..]] ->
    [Γ |- castSigW gr A B A' B' e a b : tSigW gr A' B'].
  Proof.
    intros hA hB hA' hB' he ha hb; unfold castSigW.
    apply wfTermPairW; [exact hA'|exact hB'| |].
    - exact (obs_castSigFst _ _ _ _ _ _ _ hA hB hA' hB' he ha).
    - exact (obs_castSigSnd _ _ _ _ _ _ _ _ hA hB hA' hB' he ha hb).
  Qed.

  Lemma castId_eq1 A x y A' x' y' q :
    (pAnd (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) x⟨↑⟩) x'⟨↑⟩)
          (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) y⟨↑⟩) y'⟨↑⟩))[q..]
    = pAnd (tEq A' (tCast A A' q x) x') (tEq A' (tCast A A' q y) y').
  Proof. rewrite pAnd_subst; cbn; now rewrite !shift_subst1. Qed.

  Lemma obs_castIdProof Γ A x y A' x' y' e p : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
    [Γ |- A'] -> [Γ |- x' : A'] -> [Γ |- y' : A'] ->
    [Γ |- e : tPrf (eqTyId A x y A' x' y')] -> [Γ |- p : tPrf (tEq A x y)] ->
    [Γ |- castIdProof A x y A' x' y' e p : tPrf (tEq A' x' y')].
  Proof.
    intros hA hx hy hA' hx' hy' he hp; unfold castIdProof; cbv zeta.
    assert (hE : [Γ |- tEqTy A A' : tProp]) by now apply wfTermEqTy.
    pose proof (wfTypePrf hE) as hE'.
    pose proof (obs_eqTyIdRest _ _ _ _ _ _ _ hA hx hy hA' hx' hy') as hR.
    pose proof (obs_pFst _ _ _ _ hE hR he) as hq.
    pose proof (obs_pSnd _ _ _ _ hE hR he) as hsnd.
    generalize (pFst (tEqTy A A') (eqTyIdRest A x y A' x' y') e) hq; clear hq; intros q hq.
    generalize (pSnd (tEqTy A A') (eqTyIdRest A x y A' x' y') e) hsnd; clear hsnd; intros snd hsnd.
    unfold eqTyIdRest in hsnd.
    pose proof (wft_wk1 hE' hA) as hA1; pose proof (wft_wk1 hE' hA') as hA'1.
    assert (hbody : [Γ,, tPrf (tEqTy A A') |-
      pAnd (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) x⟨↑⟩) x'⟨↑⟩)
           (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) y⟨↑⟩) y'⟨↑⟩) : tProp]).
    { apply obs_pAnd; apply wfTermEq; try exact hA'1.
      - exact (wfTermCast hA1 hA'1 (ty_var0 hE') (obs_wk1 _ _ _ _ hE' hx)).
      - exact (obs_wk1 _ _ _ _ hE' hx').
      - exact (wfTermCast hA1 hA'1 (ty_var0 hE') (obs_wk1 _ _ _ _ hE' hy)).
      - exact (obs_wk1 _ _ _ _ hE' hy'). }
    pose proof (wfTermPapp hE' hbody hsnd hq) as hh.
    rewrite castId_eq1 in hh.
    pose proof (wfTermCast hA hA' hq hx) as hcx; pose proof (wfTermCast hA hA' hq hy) as hcy.
    pose proof (wfTermEq hA' hcx hx') as hP1; pose proof (wfTermEq hA' hcy hy') as hP2.
    pose proof (obs_pFst _ _ _ _ hP1 hP2 hh) as hhx.
    pose proof (obs_pSnd _ _ _ _ hP1 hP2 hh) as hhy.
    assert (hap : [Γ |- eqAp A A' x y (tCast A⟨↑⟩ A'⟨↑⟩ q⟨↑⟩ (tRel 0)) p
      : tPrf (tEq A' (tCast A A' q x) (tCast A A' q y))]).
    { eapply typing_meta_conv.
      1: eapply obs_eqAp; tea.
      1: exact (wfTermCast (wft_wk1 hA hA) (wft_wk1 hA hA') (obs_wk1 _ _ _ _ hA hq) (ty_var0 hA)).
      cbn; now rewrite !shift_subst1. }
    eapply obs_eqTrans; tea.
    1: now eapply obs_eqSym.
    now eapply obs_eqTrans.
  Qed.

  (** J on a Forded reflexivity proof. *)
  Lemma idElim_eqMot P r :
    P[scons r (scons (tRel 1) (↑ >> (↑ >> tRel)))] = P⟨upRen_term_term ↑⟩[r..].
  Proof. obs_leaf. Qed.

  Lemma idElim_eqM A x Q P y :
    (tPall (tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0))) (tEqTy Q⟨↑⟩⟨↑⟩
      P[scons (tRefl A⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) (scons (tRel 1) (↑ >> (↑ >> tRel)))]))[y..]
    = tPall (tPrf (tEq A x y))
        (tEqTy Q⟨↑⟩ P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))]).
  Proof.
    cbn; f_equal; [f_equal; f_equal; now rewrite shift_subst1|f_equal; obs_leaf].
  Qed.

  Lemma idElim_eqP Q P A x y p :
    (tEqTy Q⟨↑⟩ P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))])[p..]
    = tEqTy Q P[(tRefl A x y p) .: y..].
  Proof. cbn; f_equal; [apply shift_subst1|obs_leaf]. Qed.

  Lemma idElim_eqPr P r x : P[r .: x..]⟨↑⟩ = P[r⟨↑⟩ .: (x⟨↑⟩ .: (↑ >> tRel))].
  Proof. obs_leaf. Qed.

  Lemma idElim_eqId A x a : (tId A⟨↑⟩ x⟨↑⟩ (tRel 0))⟨upRen_term_term ↑⟩[a..] = tId A⟨↑⟩ x⟨↑⟩ a.
  Proof. cbn; f_equal; obs_leaf. Qed.

  Lemma obs_reflAt Γ A x : [Γ |- A] -> [Γ |- x : A] -> [Γ |- reflAt A x : tId A x x].
  Proof. intros hA hx; unfold reflAt; exact (wfTermRefl hA hx hx (wfTermEqRefl hA hx)). Qed.

  Lemma obs_idMotiveTy Γ A x : [Γ |- A] -> [Γ |- x : A] -> [Γ,, A |- tId A⟨↑⟩ x⟨↑⟩ (tRel 0)].
  Proof. intros hA hx; exact (wftTypeId (wft_wk1 hA hA) (obs_wk1 _ _ _ _ hA hx) (ty_var0 hA)). Qed.

  Lemma obs_idElim_subst Γ A x P a b : [Γ |- A] -> [Γ |- x : A] ->
    [Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |- P] -> [Γ |- a : A] -> [Γ |- b : tId A x a] ->
    [Γ |- P[b .: a..]].
  Proof.
    intros hA hx hP ha hb.
    eapply (fst (typing_subst2 (wfc_wft hA))); tea.
    cbn; now rewrite !shift_subst1.
  Qed.

  Lemma obs_idElim_subst_conv Γ A x P a a' b b' : [Γ |- A] -> [Γ |- x : A] ->
    [Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |- P] -> [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : tId A x a] ->
    [Γ |- P[b .: a..] ≅ P[b' .: a'..]].
  Proof.
    intros hA hx hP ha hb.
    eapply (snd (typing_subst2 (wfc_wft hA))); tea.
    2: now eapply TypeRefl.
    cbn; now rewrite !shift_subst1.
  Qed.

  Lemma obs_idElimMotiveEq Γ A x P : [Γ |- A] -> [Γ |- x : A] ->
    [Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |- P] -> [Γ,, A |- idElimMotiveEq A x P : tProp].
  Proof.
    intros hA hx hP; unfold idElimMotiveEq.
    assert (hE : [Γ,, A |- tEq A⟨↑⟩ x⟨↑⟩ (tRel 0) : tProp])
      by exact (wfTermEq (wft_wk1 hA hA) (obs_wk1 _ _ _ _ hA hx) (ty_var0 hA)).
    pose proof (wfTypePrf hE) as hE'.
    pose proof (obs_idElim_subst _ _ _ _ _ _ hA hx hP hx (obs_reflAt _ _ _ hA hx)) as hPr.
    pose proof (wft_wk1 hE' (wft_wk1 hA hPr)) as hPr2.
    pose proof (obs_idMotiveTy _ _ _ hA hx) as hId.
    pose proof (obs_wft_up1 _ _ _ _ hE' hId hP) as hP1.
    assert (hr : [Γ,, A,, tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0)) |- tRefl A⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)
      : (tId A⟨↑⟩ x⟨↑⟩ (tRel 0))⟨↑⟩])
      by exact (wfTermRefl (wft_wk1 hE' (wft_wk1 hA hA)) (obs_wk1 _ _ _ _ hE' (obs_wk1 _ _ _ _ hA hx))
        (obs_wk1 _ _ _ _ hE' (ty_var0 hA)) (ty_var0 hE')).
    pose proof (obs_subst1_ty _ _ _ _ hr hP1) as hPs.
    rewrite <- idElim_eqMot in hPs.
    exact (wfTermPall hE' (wfTermEqTy hPr2 hPs)).
  Qed.

  Lemma obs_idElimProof Γ A x P y p : [Γ |- A] -> [Γ |- x : A] ->
    [Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |- P] -> [Γ |- y : A] -> [Γ |- p : tPrf (tEq A x y)] ->
    [Γ |- idElimProof A x P y p : tPrf (tEqTy P[(reflAt A x) .: x..] P[(tRefl A x y p) .: y..])].
  Proof.
    intros hA hx hP hy hp; unfold idElimProof.
    pose proof (obs_idElimMotiveEq _ _ _ _ hA hx hP) as hM.
    pose proof (obs_idElim_subst _ _ _ _ _ _ hA hx hP hx (obs_reflAt _ _ _ hA hx)) as hQ.
    pose proof (obs_idMotiveTy _ _ _ hA hx) as hId.
    assert (hExx : [Γ |- tEq A x x : tProp]) by exact (wfTermEq hA hx hx).
    pose proof (wfTypePrf hExx) as hExx'.
    assert (hExy : [Γ |- tEq A x y : tProp]) by exact (wfTermEq hA hx hy).
    pose proof (wfTypePrf hExy) as hExy'.
    pose proof (wft_wk1 hExx' hQ) as hQ1.
    assert (hd0 : [Γ |- tPlam (tPrf (tEq A x x)) (tEqTyRefl P[(reflAt A x) .: x..]⟨↑⟩)
      : tPrf (tPall (tPrf (tEq A x x)) (tEqTy P[(reflAt A x) .: x..]⟨↑⟩ P[(reflAt A x) .: x..]⟨↑⟩))])
      by exact (wfTermPlam hExx' (wfTermEqTy hQ1 hQ1) (wfTermEqTyRefl hQ1)).
    assert (hconv : [Γ,, tPrf (tEq A x x) |- P[(reflAt A x) .: x..]⟨↑⟩
      ≅ P[(tRefl A⟨↑⟩ x⟨↑⟩ x⟨↑⟩ (tRel 0)) .: (x⟨↑⟩ .: (↑ >> tRel))]]).
    { rewrite idElim_eqPr.
      pose proof (obs_wk1 _ _ _ _ hExx' hx) as hx1.
      eapply (obs_subst2_up_conv _ _ A (tId A⟨↑⟩ x⟨↑⟩ (tRel 0))); [exact hExx'|exact hA|exact hId|exact hP| |].
      1: now eapply TermRefl.
      rewrite idElim_eqId; unfold reflAt; cbn.
      eapply TermReflCong.
      1: eapply TypeRefl; exact (wft_wk1 hExx' hA).
      1,2: now eapply TermRefl.
      1: exact (wfTermEqRefl (wft_wk1 hExx' hA) hx1).
      exact (ty_var0 hExx'). }
    assert (hMx : [Γ |- tPrf (tPall (tPrf (tEq A x x)) (tEqTy P[(reflAt A x) .: x..]⟨↑⟩
      P[(reflAt A x) .: x..]⟨↑⟩)) ≅ tPrf (idElimMotiveEq A x P)[x..]]).
    { unfold idElimMotiveEq; rewrite idElim_eqM.
      eapply TypePrfCong, TermPallCong; [exact hExx'|now eapply TypeRefl|].
      eapply TermEqTyCong; tea; now eapply TypeRefl. }
    pose proof (wfTermConv hd0 hMx) as hd.
    pose proof (wfTermEqTransp hA hx hM hy hp hd) as ht.
    assert (hb : [Γ,, tPrf (tEq A x y) |- tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)
      : (tId A⟨↑⟩ x⟨↑⟩ (tRel 0))⟨upRen_term_term ↑⟩[y⟨↑⟩..]]).
    { rewrite idElim_eqId.
      exact (wfTermRefl (wft_wk1 hExy' hA) (obs_wk1 _ _ _ _ hExy' hx) (obs_wk1 _ _ _ _ hExy' hy)
        (ty_var0 hExy')). }
    assert (hbody : [Γ,, tPrf (tEq A x y) |- tEqTy P[(reflAt A x) .: x..]⟨↑⟩
      P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))] : tProp]).
    { apply wfTermEqTy; [exact (wft_wk1 hExy' hQ)|].
      exact (obs_subst2_up _ _ _ _ _ _ _ hExy' hA hId hP (obs_wk1 _ _ _ _ hExy' hy) hb). }
    unfold idElimMotiveEq in ht; rewrite idElim_eqM in ht.
    pose proof (wfTermPapp hExy' hbody ht hp) as h.
    rewrite idElim_eqP in h.
    exact h.
  Qed.

  Lemma obs_idElimFord Γ A x P hr y A' x' y' p : [Γ |- A] -> [Γ |- x : A] ->
    [Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |- P] -> [Γ |- hr : P[(reflAt A x) .: x..]] -> [Γ |- y : A] ->
    [Γ |- A'] -> [Γ |- x' : A] -> [Γ |- y' : A] ->
    [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] -> [Γ |- y ≅ y' : A] -> [Γ |- p : tPrf (tEq A x y)] ->
    [Γ |- idElimFord A x P hr y A' x' y' p : P[(tRefl A' x' y' p) .: y..]].
  Proof.
    intros hA hx hP hhr hy hA' hx' hy' hAA' hxx' hyy' hp; unfold idElimFord.
    pose proof (obs_idElimProof _ _ _ _ _ _ hA hx hP hy hp) as hpf.
    pose proof (obs_idElim_subst _ _ _ _ _ _ hA hx hP hx (obs_reflAt _ _ _ hA hx)) as hQ.
    pose proof (obs_idElim_subst _ _ _ _ _ _ hA hx hP hy (wfTermRefl hA hx hy hp)) as hPy.
    assert (hr' : [Γ |- tRefl A' x' y' p : tId A x y]) by now eapply decl_refl_conv.
    pose proof (obs_idElim_subst _ _ _ _ _ _ hA hx hP hy hr') as hPy'.
    assert (hp' : [Γ |- p : tPrf (tEq A' x' y')])
      by (eapply wfTermConv; [exact hp|]; now eapply TypePrfCong, TermEqCong).
    assert (hconv : [Γ |- P[(tRefl A x y p) .: y..] ≅ P[(tRefl A' x' y' p) .: y..]]).
    { eapply (obs_idElim_subst_conv _ A x); [exact hA|exact hx|exact hP| |].
      1: now eapply TermRefl.
      now eapply TermReflCong. }
    apply wfTermCast; [exact hQ|exact hPy'| |exact hhr].
    eapply wfTermConv; [exact hpf|].
    eapply TypePrfCong, TermEqTyCong; tea; now eapply TypeRefl.
  Qed.

  (** Proofs of [tEqTy] between two type formers with the same head, at the type of their
      reduct. *)
  Lemma obs_eqTy_conv Γ A B : isHeadType A -> isHeadType B -> [Γ |- A] -> [Γ |- B] ->
    forall e, [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (eqTyRed A B)].
  Proof.
    intros hA hB tA tB e he.
    exact (wfTermConv he (TypePrfCong (TermEqTyRed hA hB tA tB))).
  Qed.

  Lemma obs_eqTy_prod Γ gr A B A' B' e : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (tEqTy (tProd gr A B) (tProd gr A' B'))] -> [Γ |- e : tPrf (eqTyPi A B A' B')].
  Proof.
    intros hA hB hA' hB' he.
    pose proof (obs_eqTy_conv _ _ _ HeadProd HeadProd (wfTypeProd hA hB) (wfTypeProd hA' hB') _ he) as h.
    cbn in h; now rewrite PeanoNat.Nat.eqb_refl in h.
  Qed.

  Lemma obs_eqTy_sig Γ gr A B A' B' e : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (tEqTy (tSig gr A B) (tSig gr A' B'))] -> [Γ |- e : tPrf (eqTySig A B A' B')].
  Proof.
    intros hA hB hA' hB' he.
    pose proof (obs_eqTy_conv _ _ _ HeadSig HeadSig (wfTypeSig hA hB) (wfTypeSig hA' hB') _ he) as h.
    cbn in h; now rewrite PeanoNat.Nat.eqb_refl in h.
  Qed.

  Lemma obs_eqTy_sigW Γ gr A B A' B' e : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] -> [Γ,, A' |- B'] ->
    [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr A' B'))] -> [Γ |- e : tPrf (eqTySig A B A' B')].
  Proof.
    intros hA hB hA' hB' he.
    pose proof (obs_eqTy_conv _ _ _ HeadSigW HeadSigW (wfTypeSigW hA hB) (wfTypeSigW hA' hB') _ he)
      as h.
    cbn in h; now rewrite PeanoNat.Nat.eqb_refl in h.
  Qed.

  Lemma obs_eqTy_list Γ A A' e : [Γ |- A] -> [Γ |- A'] ->
    [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] -> [Γ |- e : tPrf (tEqTy A A')].
  Proof.
    intros hA hA' he.
    exact (obs_eqTy_conv _ _ _ HeadList HeadList (wfTypeList hA) (wfTypeList hA') _ he).
  Qed.

  Lemma obs_eqTy_id Γ A x y A' x' y' e : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
    [Γ |- A'] -> [Γ |- x' : A'] -> [Γ |- y' : A'] ->
    [Γ |- e : tPrf (tEqTy (tId A x y) (tId A' x' y'))] -> [Γ |- e : tPrf (eqTyId A x y A' x' y')].
  Proof.
    intros hA hx hy hA' hx' hy' he.
    exact (obs_eqTy_conv _ _ _ HeadId HeadId (wftTypeId hA hx hy) (wftTypeId hA' hx' hy') _ he).
  Qed.

  (** The boundaries of the rules of stage OB, one lemma per rule. *)
  Lemma obs_bd_EqRefl Γ A a : [Γ |- A] -> [Γ |- a : A] -> [Γ |- tPrf (tEq A a a)].
  Proof. intros hA ha; exact (wfTypePrf (wfTermEq hA ha ha)). Qed.

  Lemma obs_bd_EqTyRefl Γ A : [Γ |- A] -> [Γ |- tPrf (tEqTy A A)].
  Proof. intros hA; exact (wfTypePrf (wfTermEqTy hA hA)). Qed.

  Lemma obs_bd_EqTransp Γ A P b : [Γ,, A |- P : tProp] -> [Γ |- b : A] -> [Γ |- tPrf P[b..]].
  Proof. intros hP hb; exact (wfTypePrf (obs_subst1 _ _ _ _ _ hb hP)). Qed.

  Lemma obs_bd_EqCong Γ A A' a a' b b' : [Γ |- A] -> [Γ |- A'] -> [Γ |- A ≅ A'] ->
    [Γ |- a : A] -> [Γ |- a' : A] -> [Γ |- b : A] -> [Γ |- b' : A] ->
    [× [Γ |- tProp], [Γ |- tEq A a b : tProp] & [Γ |- tEq A' a' b' : tProp]].
  Proof.
    intros hA hA' hAA' ha ha' hb hb'; split.
    - exact (wfTypeProp (wfc_wft hA)).
    - exact (wfTermEq hA ha hb).
    - exact (wfTermEq hA' (wfTermConv ha' hAA') (wfTermConv hb' hAA')).
  Qed.

  Lemma obs_bd_EqTyCong Γ A A' B B' : [Γ |- A] -> [Γ |- A'] -> [Γ |- B] -> [Γ |- B'] ->
    [× [Γ |- tProp], [Γ |- tEqTy A B : tProp] & [Γ |- tEqTy A' B' : tProp]].
  Proof.
    intros hA hA' hB hB'; split.
    - exact (wfTypeProp (wfc_wft hA)).
    - exact (wfTermEqTy hA hB).
    - exact (wfTermEqTy hA' hB').
  Qed.

  Lemma obs_bd_CastCong Γ A A' B B' e e' t t' : [Γ |- A] -> [Γ |- B] -> [Γ |- A'] -> [Γ |- B'] ->
    [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] -> [Γ |- e : tPrf (tEqTy A B)] ->
    [Γ |- e' : tPrf (tEqTy A' B')] -> [Γ |- t : A] -> [Γ |- t' : A] ->
    [× [Γ |- B], [Γ |- tCast A B e t : B] & [Γ |- tCast A' B' e' t' : B]].
  Proof.
    intros hA hB hA' hB' hAA' hBB' he he' ht ht'; split.
    - exact hB.
    - exact (wfTermCast hA hB he ht).
    - exact (wfTermConv (wfTermCast hA' hB' he' (wfTermConv ht' hAA')) (TypeSym hBB')).
  Qed.

  Lemma obs_bd_CastRefl Γ A B e t : [Γ |- A] -> [Γ |- B] -> [Γ |- A ≅ B] ->
    [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- t : A] ->
    [× [Γ |- B], [Γ |- tCast A B e t : B] & [Γ |- t : B]].
  Proof.
    intros hA hB hAB he ht; split.
    - exact hB.
    - exact (wfTermCast hA hB he ht).
    - exact (wfTermConv ht hAB).
  Qed.

  Lemma obs_bd_EqUnivRed Γ a b : [Γ |- a : U] -> [Γ |- b : U] ->
    [× [Γ |- tProp], [Γ |- tEq U a b : tProp] & [Γ |- tEqTy a b : tProp]].
  Proof.
    intros ha hb; pose proof (wfc_ty ha) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeU hΓ) ha hb).
    - exact (wfTermEqTy (wfTypeUniv ha) (wfTypeUniv hb)).
  Qed.

  Lemma obs_bd_EqPropRed Γ a b : [Γ |- a : tProp] -> [Γ |- b : tProp] ->
    [× [Γ |- tProp], [Γ |- tEq tProp a b : tProp] & [Γ |- pIff a b : tProp]].
  Proof.
    intros ha hb; pose proof (wfc_ty ha) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeProp hΓ) ha hb).
    - exact (obs_pIff _ _ _ ha hb).
  Qed.

  Lemma obs_bd_EqPrfRed Γ P a b : [Γ |- P : tProp] -> [Γ |- a : tPrf P] -> [Γ |- b : tPrf P] ->
    [× [Γ |- tProp], [Γ |- tEq (tPrf P) a b : tProp] & [Γ |- pTrue : tProp]].
  Proof.
    intros hP ha hb; pose proof (wfc_ty hP) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypePrf hP) ha hb).
    - exact (obs_pTrue _ hΓ).
  Qed.

  Lemma obs_bd_EqEmptyRed Γ a b : [Γ |- a : tEmpty] -> [Γ |- b : tEmpty] ->
    [× [Γ |- tProp], [Γ |- tEq tEmpty a b : tProp] & [Γ |- pTrue : tProp]].
  Proof.
    intros ha hb; pose proof (wfc_ty ha) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeEmpty hΓ) ha hb).
    - exact (obs_pTrue _ hΓ).
  Qed.

  Lemma obs_bd_EqIdRed Γ A x y a b : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
    [Γ |- a : tId A x y] -> [Γ |- b : tId A x y] ->
    [× [Γ |- tProp], [Γ |- tEq (tId A x y) a b : tProp] & [Γ |- pTrue : tProp]].
  Proof.
    intros hA hx hy ha hb; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wftTypeId hA hx hy) ha hb).
    - exact (obs_pTrue _ hΓ).
  Qed.

  Lemma obs_bd_EqPiRed Γ gr A B f g : [Γ |- A] -> [Γ,, A |- B] ->
    [Γ |- f : tProd gr A B] -> [Γ |- g : tProd gr A B] ->
    [× [Γ |- tProp], [Γ |- tEq (tProd gr A B) f g : tProp] & [Γ |- eqPi gr A B f g : tProp]].
  Proof.
    intros hA hB hf hg; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeProd hA hB) hf hg).
    - exact (obs_eqPi _ _ _ _ _ _ hA hB hf hg).
  Qed.

  Lemma obs_bd_EqSigRed Γ gr A B u v : [Γ |- A] -> [Γ,, A |- B] ->
    [Γ |- u : tSig gr A B] -> [Γ |- v : tSig gr A B] ->
    [× [Γ |- tProp], [Γ |- tEq (tSig gr A B) u v : tProp]
      & [Γ |- eqSigLike A B (tFst gr u) (tSnd gr u) (tFst gr v) (tSnd gr v) : tProp]].
  Proof.
    intros hA hB hu hv; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeSig hA hB) hu hv).
    - exact (obs_eqSigLike _ _ _ _ _ _ _ hA hB (wfTermFst hu) (wfTermSnd hu) (wfTermFst hv)
        (wfTermSnd hv)).
  Qed.

  Lemma obs_bd_EqNatZZ Γ : [|- Γ] ->
    [× [Γ |- tProp], [Γ |- tEq tNat tZero tZero : tProp] & [Γ |- pTrue : tProp]].
  Proof.
    intros hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeNat hΓ) (wfTermZero hΓ) (wfTermZero hΓ)).
    - exact (obs_pTrue _ hΓ).
  Qed.

  Lemma obs_bd_EqNatZS Γ n : [Γ |- n : tNat] ->
    [× [Γ |- tProp], [Γ |- tEq tNat tZero (tSucc n) : tProp] & [Γ |- pFalse : tProp]].
  Proof.
    intros hn; pose proof (wfc_ty hn) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeNat hΓ) (wfTermZero hΓ) (wfTermSucc hn)).
    - exact (obs_pFalse _ hΓ).
  Qed.

  Lemma obs_bd_EqNatSZ Γ m : [Γ |- m : tNat] ->
    [× [Γ |- tProp], [Γ |- tEq tNat (tSucc m) tZero : tProp] & [Γ |- pFalse : tProp]].
  Proof.
    intros hm; pose proof (wfc_ty hm) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeNat hΓ) (wfTermSucc hm) (wfTermZero hΓ)).
    - exact (obs_pFalse _ hΓ).
  Qed.

  Lemma obs_bd_EqNatSS Γ m n : [Γ |- m : tNat] -> [Γ |- n : tNat] ->
    [× [Γ |- tProp], [Γ |- tEq tNat (tSucc m) (tSucc n) : tProp] & [Γ |- tEq tNat m n : tProp]].
  Proof.
    intros hm hn; pose proof (wfc_ty hm) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeNat hΓ) (wfTermSucc hm) (wfTermSucc hn)).
    - exact (wfTermEq (wfTypeNat hΓ) hm hn).
  Qed.

  Lemma obs_bd_EqListNN Γ A A1 A2 : [Γ |- A] -> [Γ |- tNil A1 : tList A] -> [Γ |- tNil A2 : tList A] ->
    [× [Γ |- tProp], [Γ |- tEq (tList A) (tNil A1) (tNil A2) : tProp] & [Γ |- pTrue : tProp]].
  Proof.
    intros hA h1 h2; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeList hA) h1 h2).
    - exact (obs_pTrue _ hΓ).
  Qed.

  Lemma obs_bd_EqListNC Γ A A1 A2 h t : [Γ |- A] -> [Γ |- tNil A1 : tList A] ->
    [Γ |- tCons A2 h t : tList A] ->
    [× [Γ |- tProp], [Γ |- tEq (tList A) (tNil A1) (tCons A2 h t) : tProp] & [Γ |- pFalse : tProp]].
  Proof.
    intros hA h1 h2; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeList hA) h1 h2).
    - exact (obs_pFalse _ hΓ).
  Qed.

  Lemma obs_bd_EqListCN Γ A A1 A2 h t : [Γ |- A] -> [Γ |- tCons A1 h t : tList A] ->
    [Γ |- tNil A2 : tList A] ->
    [× [Γ |- tProp], [Γ |- tEq (tList A) (tCons A1 h t) (tNil A2) : tProp] & [Γ |- pFalse : tProp]].
  Proof.
    intros hA h1 h2; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeList hA) h1 h2).
    - exact (obs_pFalse _ hΓ).
  Qed.

  Lemma obs_bd_EqListCC Γ A A1 A2 h t h' t' : [Γ |- A] -> [Γ |- A1] -> [Γ |- A ≅ A1] ->
    [Γ |- h : A] -> [Γ |- t : tList A] -> [Γ |- A2] -> [Γ |- A ≅ A2] ->
    [Γ |- h' : A] -> [Γ |- t' : tList A] ->
    [× [Γ |- tProp], [Γ |- tEq (tList A) (tCons A1 h t) (tCons A2 h' t') : tProp]
      & [Γ |- pAnd (tEq A h h') (tEq (tList A) t t') : tProp]].
  Proof.
    intros hA hA1 hAA1 hh ht hA2 hAA2 hh' ht'; pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeList hA) (decl_cons_conv hA1 hAA1 hh ht)
        (decl_cons_conv hA2 hAA2 hh' ht')).
    - exact (obs_pAnd _ _ _ (wfTermEq hA hh hh') (wfTermEq (wfTypeList hA) ht ht')).
  Qed.

  Lemma obs_bd_EqSigWRed Γ gr A B A1 B1 a1 a2 A2 B2 b1 b2 : [Γ |- A] -> [Γ,, A |- B] ->
    [Γ |- A1] -> [Γ,, A1 |- B1] -> [Γ |- A2] -> [Γ,, A2 |- B2] ->
    [Γ |- tSigW gr A B ≅ tSigW gr A1 B1] -> [Γ |- tSigW gr A B ≅ tSigW gr A2 B2] ->
    [Γ |- a1 : A] -> [Γ |- a2 : B[a1..]] -> [Γ |- a1 : A1] -> [Γ |- a2 : B1[a1..]] ->
    [Γ |- b1 : A] -> [Γ |- b2 : B[b1..]] -> [Γ |- b1 : A2] -> [Γ |- b2 : B2[b1..]] ->
    [× [Γ |- tProp],
      [Γ |- tEq (tSigW gr A B) (tPairW gr A1 B1 a1 a2) (tPairW gr A2 B2 b1 b2) : tProp]
      & [Γ |- eqSigLike A B a1 a2 b1 b2 : tProp]].
  Proof.
    intros hA hB hA1 hB1 hA2 hB2 hc1 hc2 ha1 ha2 ha1' ha2' hb1 hb2 hb1' hb2'.
    pose proof (wfc_wft hA) as hΓ; split.
    - exact (wfTypeProp hΓ).
    - exact (wfTermEq (wfTypeSigW hA hB) (decl_pairW_conv hA1 hB1 hc1 ha1' ha2')
        (decl_pairW_conv hA2 hB2 hc2 hb1' hb2')).
    - exact (obs_eqSigLike _ _ _ _ _ _ _ hA hB ha1 ha2 hb1 hb2).
  Qed.

  Lemma obs_bd_EqTyRed Γ A B : isHeadType A -> isHeadType B -> [Γ |- A] -> [Γ |- B] ->
    [× [Γ |- tProp], [Γ |- tEqTy A B : tProp] & [Γ |- eqTyRed A B : tProp]].
  Proof.
    intros hA hB tA tB; split.
    - exact (wfTypeProp (wfc_wft tA)).
    - exact (wfTermEqTy tA tB).
    - exact (obs_eqTyRed _ _ _ hA hB tA tB).
  Qed.

  Lemma obs_bd_CastPiRed Γ gr A B A' B' e f : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] ->
    [Γ,, A' |- B'] -> [Γ |- e : tPrf (tEqTy (tProd gr A B) (tProd gr A' B'))] ->
    [Γ |- f : tProd gr A B] ->
    [× [Γ |- tProd gr A' B'], [Γ |- tCast (tProd gr A B) (tProd gr A' B') e f : tProd gr A' B']
      & [Γ |- castPi gr A B A' B' e f : tProd gr A' B']].
  Proof.
    intros hA hB hA' hB' he hf; split.
    - exact (wfTypeProd hA' hB').
    - exact (wfTermCast (wfTypeProd hA hB) (wfTypeProd hA' hB') he hf).
    - exact (obs_castPi _ _ _ _ _ _ _ _ hA hB hA' hB' (obs_eqTy_prod _ _ _ _ _ _ _ hA hB hA' hB' he) hf).
  Qed.

  Lemma obs_bd_CastSigRed Γ gr A B A' B' e t : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] ->
    [Γ,, A' |- B'] -> [Γ |- e : tPrf (tEqTy (tSig gr A B) (tSig gr A' B'))] ->
    [Γ |- t : tSig gr A B] ->
    [× [Γ |- tSig gr A' B'], [Γ |- tCast (tSig gr A B) (tSig gr A' B') e t : tSig gr A' B']
      & [Γ |- castSig gr A B A' B' e t : tSig gr A' B']].
  Proof.
    intros hA hB hA' hB' he ht; split.
    - exact (wfTypeSig hA' hB').
    - exact (wfTermCast (wfTypeSig hA hB) (wfTypeSig hA' hB') he ht).
    - exact (obs_castSig _ _ _ _ _ _ _ _ hA hB hA' hB' (obs_eqTy_sig _ _ _ _ _ _ _ hA hB hA' hB' he) ht).
  Qed.

  Lemma obs_bd_CastSigWRed Γ gr A B A' B' e A0 B0 a b : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- A'] ->
    [Γ,, A' |- B'] -> [Γ |- A0] -> [Γ,, A0 |- B0] -> [Γ |- tSigW gr A B ≅ tSigW gr A0 B0] ->
    [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr A' B'))] ->
    [Γ |- a : A] -> [Γ |- b : B[a..]] -> [Γ |- a : A0] -> [Γ |- b : B0[a..]] ->
    [× [Γ |- tSigW gr A' B'],
      [Γ |- tCast (tSigW gr A B) (tSigW gr A' B') e (tPairW gr A0 B0 a b) : tSigW gr A' B']
      & [Γ |- castSigW gr A B A' B' e a b : tSigW gr A' B']].
  Proof.
    intros hA hB hA' hB' hA0 hB0 hc he ha hb ha0 hb0; split.
    - exact (wfTypeSigW hA' hB').
    - exact (wfTermCast (wfTypeSigW hA hB) (wfTypeSigW hA' hB') he
        (decl_pairW_conv hA0 hB0 hc ha0 hb0)).
    - exact (obs_castSigW _ _ _ _ _ _ _ _ _ hA hB hA' hB'
        (obs_eqTy_sigW _ _ _ _ _ _ _ hA hB hA' hB' he) ha hb).
  Qed.

  Lemma obs_bd_CastListNilRed Γ A A' e A0 : [Γ |- A] -> [Γ |- A'] ->
    [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] -> [Γ |- A0] -> [Γ |- A ≅ A0] ->
    [× [Γ |- tList A'], [Γ |- tCast (tList A) (tList A') e (tNil A0) : tList A']
      & [Γ |- tNil A' : tList A']].
  Proof.
    intros hA hA' he hA0 hAA0; split.
    - exact (wfTypeList hA').
    - exact (wfTermCast (wfTypeList hA) (wfTypeList hA') he (decl_nil_conv hA0 hAA0)).
    - exact (wfTermNil hA').
  Qed.

  Lemma obs_bd_CastListConsRed Γ A A' e A0 h tl : [Γ |- A] -> [Γ |- A'] ->
    [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] -> [Γ |- A0] -> [Γ |- A ≅ A0] ->
    [Γ |- h : A] -> [Γ |- tl : tList A] ->
    [× [Γ |- tList A'], [Γ |- tCast (tList A) (tList A') e (tCons A0 h tl) : tList A']
      & [Γ |- tCons A' (tCast A A' e h) (tCast (tList A) (tList A') e tl) : tList A']].
  Proof.
    intros hA hA' he hA0 hAA0 hh htl; split.
    - exact (wfTypeList hA').
    - exact (wfTermCast (wfTypeList hA) (wfTypeList hA') he (decl_cons_conv hA0 hAA0 hh htl)).
    - exact (wfTermCons hA' (wfTermCast hA hA' (obs_eqTy_list _ _ _ _ hA hA' he) hh)
        (wfTermCast (wfTypeList hA) (wfTypeList hA') he htl)).
  Qed.

  Lemma obs_bd_CastIdReflRed Γ A x y A' x' y' e A0 x0 y0 p : [Γ |- A] -> [Γ |- x : A] ->
    [Γ |- y : A] -> [Γ |- A'] -> [Γ |- x' : A'] -> [Γ |- y' : A'] ->
    [Γ |- e : tPrf (tEqTy (tId A x y) (tId A' x' y'))] -> [Γ |- A0] -> [Γ |- x0 : A] ->
    [Γ |- y0 : A] -> [Γ |- A ≅ A0] -> [Γ |- x ≅ x0 : A] -> [Γ |- y ≅ y0 : A] ->
    [Γ |- p : tPrf (tEq A x y)] ->
    [× [Γ |- tId A' x' y'], [Γ |- tCast (tId A x y) (tId A' x' y') e (tRefl A0 x0 y0 p) : tId A' x' y']
      & [Γ |- tRefl A' x' y' (castIdProof A x y A' x' y' e p) : tId A' x' y']].
  Proof.
    intros hA hx hy hA' hx' hy' he hA0 hx0 hy0 hAA0 hxx0 hyy0 hp; split.
    - exact (wftTypeId hA' hx' hy').
    - exact (wfTermCast (wftTypeId hA hx hy) (wftTypeId hA' hx' hy') he
        (decl_refl_conv hA hA0 hx0 hy0 hAA0 hxx0 hyy0 hp)).
    - exact (wfTermRefl hA' hx' hy' (obs_castIdProof _ _ _ _ _ _ _ _ _ hA hx hy hA' hx' hy'
        (obs_eqTy_id _ _ _ _ _ _ _ _ hA hx hy hA' hx' hy' he) hp)).
  Qed.

  Lemma obs_bd_ReflCong Γ A A' x x' y y' p p' : [Γ |- A] -> [Γ |- A'] -> [Γ |- A ≅ A'] ->
    [Γ |- x : A] -> [Γ |- x' : A] -> [Γ |- x ≅ x' : A] ->
    [Γ |- y : A] -> [Γ |- y' : A] -> [Γ |- y ≅ y' : A] ->
    [Γ |- p : tPrf (tEq A x y)] -> [Γ |- p' : tPrf (tEq A' x' y')] ->
    [× [Γ |- tId A x y], [Γ |- tRefl A x y p : tId A x y] & [Γ |- tRefl A' x' y' p' : tId A x y]].
  Proof.
    intros hA hA' hAA' hx hx' hxx' hy hy' hyy' hp hp'; split.
    - exact (wftTypeId hA hx hy).
    - exact (wfTermRefl hA hx hy hp).
    - eapply decl_refl_conv; tea.
      eapply wfTermConv; [exact hp'|].
      eapply TypeSym, TypePrfCong, TermEqCong; tea.
  Qed.

  Lemma obs_bd_IdElimRefl Γ A x P hr y A' x' y' p : [Γ |- A] -> [Γ |- x : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] -> [Γ |- hr : P[(reflAt A x) .: x..]] ->
    [Γ |- y : A] -> [Γ |- A'] -> [Γ |- x' : A] -> [Γ |- y' : A] ->
    [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] -> [Γ |- y ≅ y' : A] -> [Γ |- p : tPrf (tEq A x y)] ->
    [× [Γ |- P[(tRefl A' x' y' p) .: y..]],
      [Γ |- tIdElim A x P hr y (tRefl A' x' y' p) : P[(tRefl A' x' y' p) .: y..]]
      & [Γ |- idElimFord A x P hr y A' x' y' p : P[(tRefl A' x' y' p) .: y..]]].
  Proof.
    intros hA hx hP hhr hy hA' hx' hy' hAA' hxx' hyy' hp.
    assert (hr' : [Γ |- tRefl A' x' y' p : tId A x y]) by now eapply decl_refl_conv.
    pose proof (wfTermIdElim hA hx hP hhr hy hr') as hl.
    rewrite !wk1_ren_on in hP.
    split.
    - exact (obs_idElim_subst _ _ _ _ _ _ hA hx hP hy hr').
    - exact hl.
    - exact (obs_idElimFord _ _ _ _ _ _ _ _ _ _ hA hx hP hhr hy hA' hx' hy' hAA' hxx' hyy' hp).
  Qed.

  Lemma obs_reflAt_conv Γ A A' x x' : [Γ |- A] -> [Γ |- A'] -> [Γ |- x : A] -> [Γ |- x' : A'] ->
    [Γ |- A ≅ A'] -> [Γ |- x ≅ x' : A] -> [Γ |- reflAt A x ≅ reflAt A' x' : tId A x x].
  Proof.
    intros hA hA' hx hx' hAA' hxx'; unfold reflAt.
    eapply TermReflCong; tea.
    - exact (wfTermEqRefl hA hx).
    - exact (wfTermEqRefl hA' hx').
  Qed.

  Lemma obs_bd_IdElim Γ A A' x x' P P' hr hr' y y' e e' : [Γ |- A] -> [Γ |- x : A] ->
    [Γ |- A'] -> [Γ |- A ≅ A'] -> [Γ |- x' : A] -> [Γ |- x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P'] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
    [Γ |- hr : P[(reflAt A x) .: x..]] -> [Γ |- hr' : P[(reflAt A x) .: x..]] ->
    [Γ |- y : A] -> [Γ |- y' : A] -> [Γ |- y ≅ y' : A] ->
    [Γ |- e : tId A x y] -> [Γ |- e' : tId A x y] -> [Γ |- e ≅ e' : tId A x y] ->
    [× [Γ |- P[e .: y..]], [Γ |- tIdElim A x P hr y e : P[e .: y..]]
      & [Γ |- tIdElim A' x' P' hr' y' e' : P[e .: y..]]].
  Proof.
    intros hA hx hA' hAA' hx' hxx' hP hP' hPP' hhr hhr' hy hy' hyy' he he' hee'.
    pose proof (wfc_wft hA) as hΓ.
    pose proof (wfTermConv hx' hAA') as hx''.
    pose proof (idElimMotiveCtx hA hx) as hc1.
    pose proof (idElimMotiveCtx hA' hx'') as hc2.
    pose proof (_idElimMotiveCtxConv (ctx_refl Γ hΓ) hAA' hxx' hc1 hc2) as hcc.
    assert (hP'' : [Γ,, A',, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P']).
    { eapply _stability; [exact hP'|exact hc2|exact hcc]. }
    assert (hsub : forall a a' b b', [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : tId A x a] ->
      [Γ |- P[b .: a..] ≅ P'[b' .: a'..]]).
    { intros a a' b b' ha hb.
      eapply (snd (typing_subst2 (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) hΓ)); tea.
      cbn; now rewrite 2!wk1_ren_on, 2!shift_one_eq. }
    pose proof (hsub _ _ _ _ hxx' (obs_reflAt_conv _ _ _ _ _ hA hA' hx hx'' hAA' hxx')) as hPr.
    pose proof (hsub _ _ _ _ hyy' hee') as hPe.
    assert (hee : [Γ |- tId A x y ≅ tId A' x' y']) by now eapply TypeIdCong.
    split.
    - rewrite !wk1_ren_on in hP; exact (obs_idElim_subst _ _ _ _ _ _ hA hx hP hy he).
    - exact (wfTermIdElim hA hx hP hhr hy he).
    - eapply wfTermConv; [|exact (TypeSym hPe)].
      eapply wfTermIdElim; [exact hA'|exact hx''|exact hP''| | |].
      + exact (wfTermConv hhr' hPr).
      + exact (wfTermConv hy' hAA').
      + exact (wfTermConv he' hee).
  Qed.

End ObsTyping.

(** ** Boundary lemmas *)
(**  From a judgment we can derive well formation of its boundary, eg
  from [Γ |- t : A] we can deduce [Γ |- A]. *)
Section Boundary.
  Context `{!TypingSubst de}.

  Lemma in_ctx_wf Γ n decl :
    [|- Γ] ->
    in_ctx Γ n decl ->
    [Γ |- decl].
  Proof.
    intros HΓ Hin.
    induction Hin.
    - inversion HΓ ; subst ; cbn in * ; refold.
      renToWk.
      now apply typing_wk.
    - inversion HΓ ; subst ; cbn in * ; refold.
      renToWk.
      now eapply typing_wk.
  Qed.

  (** List cases of [boundary], dispatched before the positional bullets. *)
  Ltac list_boundary :=
    intros; prod_hyp_splitter;
    lazymatch goal with
    | |- [?Γ |- U] => assumption
    | |- [?Γ |- (?P)[?l..]] => now eapply typing_subst1
    | |- [?Γ |- tList ?A] => now econstructor
    | |- [?Γ |- tList ?A] × [?Γ |- tList ?A'] => split; now econstructor
    | |- [× [?Γ |- U], [?Γ |- tList ?A : U] & [?Γ |- tList ?A' : U]] =>
        split; [assumption| now econstructor..]
    | |- [× [?Γ |- tList ?A], [?Γ |- tNil ?A' : _] & [?Γ |- tNil ?A'' : _]] =>
        split; [now econstructor| |];
        (eapply wfTermConv; [now eapply wfTermNil| eapply TypeListCong; now eapply TypeSym])
    | |- [× [?Γ |- tList ?A], [?Γ |- tCons ?A' ?hd ?tl : _] & [?Γ |- tCons ?A'' ?hd' ?tl' : _]] =>
        split; [now econstructor| |];
        (eapply wfTermConv; [eapply wfTermCons| eapply TypeListCong; now eapply TypeSym]);
        [assumption
        |eapply wfTermConv; [eassumption|assumption]
        |eapply wfTermConv; [eassumption|now eapply TypeListCong]
        |assumption
        |eapply wfTermConv; [eassumption|assumption]
        |eapply wfTermConv; [eassumption|now eapply TypeListCong]]
    | |- [× [?Γ |- (?P)[(tNil ?A')..]],
            [?Γ |- tListElim ?gp ?gq ?gr ?A ?P ?hn ?hc (tNil ?A') : _]
            & [?Γ |- ?hn : _]] =>
        assert [Γ |- tNil A' : tList A]
          by (eapply wfTermConv; [now eapply wfTermNil| eapply TypeListCong; now eapply TypeSym]);
        assert [Γ |- tNil A ≅ tNil A' : tList A]
          by (eapply TermNilCong; tea; now eapply TypeRefl);
        split; [now eapply typing_subst1| now eapply wfTermListElim|];
        eapply wfTermConv; [eassumption|];
        eapply typing_subst1; tea; now eapply TypeRefl
    end.

  (** Cases of [boundary] for impredicative propositions (stage J), dispatched before the
    positional bullets. *)
  Ltac prop_boundary :=
    intros; prod_hyp_splitter;
    lazymatch goal with
    | |- [?Γ |- U] => econstructor; boundary
    | |- [?Γ |- tProp] => econstructor; boundary
    | |- [?Γ |- tPrf (tPall ?A ?B)] => econstructor; now econstructor
    | |- [?Γ |- tPrf ?B[?a..]] =>
        econstructor;
        lazymatch goal with
        | Ha : [Γ |- a : ?A] , HB : [Γ,, ?A |- B : tProp] |- _ =>
            exact (fst (snd (typing_subst1 Γ A)) a Ha tProp B HB)
        end
    | |- [?Γ |- tPrf ?P] × [?Γ |- tPrf ?P'] => split; now econstructor
    | |- [× [?Γ |- U], [?Γ |- tPrf ?P : U] & [?Γ |- tPrf ?P' : U]] =>
        split; [econstructor; boundary| now econstructor..]
    | |- [× [?Γ |- tProp], [?Γ |- tPall ?A ?B : tProp] & [?Γ |- tPall ?A' ?B' : tProp]] =>
        split; [econstructor; boundary|now econstructor|];
        econstructor; [assumption|];
        eapply (_stability1 Γ A' A); tea; now eapply TypeSym
    | |- [× [?Γ |- tPrf ?P], [?Γ |- ?t : tPrf ?P] & [?Γ |- ?u : tPrf ?P]] =>
        split; [now econstructor|assumption|assumption]
    | |- [× [?Γ |- ?A], [?Γ |- tPAbsurd ?A ?e : ?A] & [?Γ |- tPAbsurd ?A' ?e' : ?A]] =>
        split; [assumption|now econstructor|];
        eapply wfTermConv; [now econstructor|now eapply TypeSym]
    | |- [?Γ |- ?A] => assumption
    end.

  (** Cases of [boundary] for the rules of stage OB, and for the rules on [tRefl] and [tIdElim]
    that Fording changed, dispatched before the positional bullets. *)
  Ltac obs_boundary :=
    first
    [ eapply obs_bd_EqRefl; eassumption
    | eapply obs_bd_EqTyRefl; eassumption
    | eapply obs_bd_EqTransp; eassumption
    | eapply obs_bd_EqCong; eassumption
    | eapply obs_bd_EqTyCong; eassumption
    | eapply obs_bd_CastCong; eassumption
    | eapply obs_bd_CastRefl; eassumption
    | eapply obs_bd_EqUnivRed; eassumption
    | eapply obs_bd_EqPropRed; eassumption
    | eapply obs_bd_EqPrfRed; eassumption
    | eapply obs_bd_EqEmptyRed; eassumption
    | eapply obs_bd_EqIdRed; eassumption
    | eapply obs_bd_EqPiRed; eassumption
    | eapply obs_bd_EqSigRed; eassumption
    | eapply obs_bd_EqNatZZ; eassumption
    | eapply obs_bd_EqNatZS; eassumption
    | eapply obs_bd_EqNatSZ; eassumption
    | eapply obs_bd_EqNatSS; eassumption
    | eapply obs_bd_EqListNN; eassumption
    | eapply obs_bd_EqListNC; eassumption
    | eapply obs_bd_EqListCN; eassumption
    | eapply obs_bd_EqListCC; eassumption
    | eapply obs_bd_EqSigWRed; eassumption
    | eapply obs_bd_EqTyRed; eassumption
    | eapply obs_bd_CastPiRed; eassumption
    | eapply obs_bd_CastSigRed; eassumption
    | eapply obs_bd_CastSigWRed; eassumption
    | eapply obs_bd_CastListNilRed; eassumption
    | eapply obs_bd_CastListConsRed; eassumption
    | eapply obs_bd_CastIdReflRed; eassumption
    | eapply obs_bd_ReflCong; eassumption
    | eapply obs_bd_IdElim; eassumption
    | eapply obs_bd_IdElimRefl; eassumption ].

  Lemma boundary : WfDeclInductionConcl
    (fun _ => True) (fun _ _ => True)
    (fun Γ A t => [Γ |- A])
    (fun Γ A B => [Γ |- A] × [Γ |- B])
    (fun Γ A t u => [× [Γ |- A], [Γ |- t : A] & [Γ |- u : A]]).
  Proof.
    apply WfDeclInduction.
    all: try easy.
    all: try solve [intros; prod_hyp_splitter; obs_boundary].
    all: try (lazymatch goal with
      | |- context [tList] => solve [list_boundary]
      end).
    all: try (lazymatch goal with
      | |- context [tProp] => solve [prop_boundary]
      | |- context [tPrf] => solve [prop_boundary]
      | |- context [tPAbsurd] => solve [prop_boundary]
      end).
    (* The two remaining list cases: the eliminator congruence and its cons computation rule. *)
    all: lazymatch goal with |- context [tList] => idtac | _ => shelve end.
    1:{ intros * HA _ eA [] eP [] ehn [] ehc [] el [].
        assert [|- Γ] by boundary.
        assert [Γ |- tList A ≅ tList A'] by now eapply TypeListCong.
        assert [Γ |- tList A'] by now econstructor.
        assert [Γ |- tList A] by now econstructor.
        assert [Γ |- tNil A ≅ tNil A' : tList A]
          by (eapply TermNilCong; tea; now eapply TypeRefl).
        assert [Γ,, tList A' |- P'] by (eapply (_stability1 Γ (tList A') (tList A)); tea; now eapply TypeSym).
        split. 1: now eapply typing_subst1. 1: now eapply wfTermListElim.
        eapply wfTermConv. 1: eapply wfTermListElim.
        1,2: assumption.
        1: eapply wfTermConv; [eassumption|]; now eapply typing_subst1.
        1: eapply wfTermConv; [eassumption|]. 1: now eapply elimConsHypTy_conv.
        1: eapply wfTermConv; [eassumption|assumption].
        eapply TypeSym; eapply typing_subst1; tea. }
    1:{ intros * HA _ HP _ Hhn _ Hhc _ HA' _ eA [] Hhd _ Htl _.
        assert [Γ |- tCons A' hd tl : tList A].
        { eapply wfTermConv. 1: eapply wfTermCons. 1: assumption.
          1: eapply wfTermConv; [eassumption|assumption].
          1: eapply wfTermConv; [eassumption|now eapply TypeListCong].
          eapply TypeListCong; now eapply TypeSym. }
        assert [Γ |- tCons A hd tl ≅ tCons A' hd tl : tList A].
        { eapply TermConsCong; tea. 1: now eapply TypeRefl. all: now eapply TermRefl. }
        split. 1: now eapply typing_subst1. 1: now eapply wfTermListElim.
        eapply wfTermConv.
        1: eapply (consApp_ty (A := A)); tea; now eapply wfTermListElim.
        eapply typing_subst1; tea. now eapply TypeRefl. }
    Unshelve.
    - intros.
      now eapply in_ctx_wf.
    - intros.
      now econstructor.
    - intros.
      now eapply typing_subst1, prod_ty_inv.
    - intros; gen_typing.
    - intros; gen_typing.
    - intros.
      now eapply typing_subst1.
    - intros; gen_typing.
    - intros.
      now eapply typing_subst1.
    - intros; gen_typing.
    - intros. now eapply sig_ty_inv.
    - intros.
      eapply typing_subst1.
      + now econstructor.
      + now eapply sig_ty_inv.
    - intros; now econstructor.
    - intros; eapply typing_subst2; tea.
      1: gen_typing.
      cbn; now rewrite 2!wk1_ren_on, 2!shift_one_eq.
    - intros; now constructor.
    - intros; now eapply typing_subst1.
    - intros * ? _ ? [] ? [].
      split.
      all: constructor ; tea.
      eapply _stability1.
      3: now symmetry.
      all: eassumption.
    - intros * ? _ ? [] ? []; split.
      1: gen_typing.
      constructor; tea.
      eapply _stability1. 
      3: now symmetry.
      all: tea.
    - intros; prod_hyp_splitter; split; econstructor; tea; now eapply wfTermConv.
    - intros * ? _ ? [] ? [].
      split.
      all: constructor ; tea.
      eapply _stability1.
      3: now symmetry.
      all: eassumption.
    - intros * ? [].
      split.
      all: now econstructor.
    - intros.
      split.
      + now eapply typing_subst1.
      + econstructor ; tea.
        now econstructor.
      + now eapply typing_subst1.
    - intros * ? _ ? [] ? [].
      split.
      + easy.
      + now econstructor.
      + econstructor ; tea.
        eapply _stability1.
        4: eassumption.
        all: econstructor ; tea.
        now symmetry.
    - intros * ? [] ? [].
      split.
      + eapply typing_subst1.
        1: eassumption.
        now eapply prod_ty_inv.
      + now econstructor.
      + econstructor.
        1: now econstructor.
        eapply typing_subst1.
        1: now symmetry.
        econstructor.
        now eapply prod_ty_inv.
    - intros * ? _ ? [] ? [] ? [].
      split.
      all: econstructor ; tea.
      + econstructor ; tea.
        eapply _stability1 ; [..|eassumption] ; eauto.
        now symmetry.
      + symmetry.
        econstructor ; eauto.
        now econstructor.
      + econstructor ; tea.
        eapply _stability1 ; [..|eassumption] ; eauto.
        now symmetry.
      + symmetry.
        econstructor ; eauto.
        now econstructor.
    - intros * ?? ; split ; eauto.
      econstructor.
      1: now eapply prod_ty_inv.
      eapply typing_eta ; tea.
      all: now eapply prod_ty_inv.
    - intros * ? [] ; split ; gen_typing.
    - intros * ? [] ? [] ? [] ? []; split.
      + now eapply typing_subst1.
      + gen_typing.
      + eapply ty_conv.
        assert [Γ |-[de] tNat ≅ tNat] by now constructor.
        1: eapply ty_natElim; tea; eapply ty_conv; tea. 
        * eapply typing_subst1; tea; do 2 constructor; boundary.
        * eapply elimSuccHypTy_conv ; tea.
          now boundary.
        * symmetry; now eapply typing_subst1.
    - intros **; split; tea.
      eapply ty_natElim; tea; constructor; boundary.   
    - intros **.
      assert [Γ |- tSucc n : tNat] by now constructor.
      assert [Γ |- P[(tSucc n)..]] by now eapply typing_subst1.
      split; tea.
      2: eapply ty_simple_app.
      1,5: now eapply ty_natElim.
      2: tea.
      1: now eapply typing_subst1.
      replace (arr _ _ _) with (arr gq P P[tSucc (tRel 0)]⇑)[n..] by now bsimpl.
      eapply ty_app; tea.
    - intros * ? [] ? []; split.
      + now eapply typing_subst1.
      + gen_typing.
      + eapply ty_conv.
        assert [Γ |-[de] tEmpty ≅ tEmpty] by now constructor.
        1: eapply ty_emptyElim; tea; eapply ty_conv; tea. 
        * symmetry; now eapply typing_subst1.
    - intros * ??? [] ? [] ; split; tea.
      1: gen_typing.
      constructor; tea.
      eapply _stability1.
      3: symmetry; gen_typing.
      all: gen_typing.
    - intros ** ; prod_hyp_splitter.
      split.
      all: econstructor ; eauto.
      + econstructor ; tea.
        * eapply _stability1 ; [..|eassumption] ; eauto.
          now symmetry.
        * now econstructor.
        * econstructor ; tea.
          eapply typing_subst1 ; tea.
          now econstructor.
      + symmetry.
        econstructor ; eauto.
      + econstructor ; tea.
        * eapply _stability1 ; [..|eassumption] ; eauto.
          now symmetry.
        * now econstructor.
        * econstructor ; tea.
          eapply typing_subst1 ; tea.
      + symmetry.
        econstructor ; eauto.
    - intros.
      split ; eauto.
      econstructor.
      1-2: now eapply sig_ty_inv.
      all: now econstructor.
    - intros * ? []; split; tea.
      1: now eapply sig_ty_inv.
      all: gen_typing.
    - intros * ? _ ? _ ????; split; tea.
      now do 2 econstructor.
    - intros * ? []; split; tea.
      1: eapply typing_subst1; [gen_typing| now eapply sig_ty_inv].
      1: gen_typing.
      econstructor. 1: now econstructor.
      symmetry; eapply typing_subst1.
      1: now eapply TermFstCong.
      econstructor; now eapply sig_ty_inv.
    - intros * ? _ ? _ ????.
      assert [Γ |- tFst gr (tPair gr A B a b) : A] by now do 2 econstructor.
      assert [Γ |- tFst gr (tPair gr A B a b) ≅ a : A] by now econstructor.
      split.
      + eapply typing_subst1; tea.
      + now do 2 econstructor.
      + econstructor; tea.
        symmetry; eapply typing_subst1; tea.
        now econstructor.
    - intros; prod_hyp_splitter; split; tea; econstructor; tea.
      all: eapply wfTermConv; tea; now econstructor.
    - intros * ??? [] ? [] ; split; tea.
      1: gen_typing.
      constructor; tea.
      eapply _stability1.
      3: symmetry; gen_typing.
      all: gen_typing.
    - intros * hA _ hB _ hA1 _ hB1 _ hA2 _ hB2 _ h1 _ h2 _ _ _ _ _ ha1 _ hb1 _ ha2 _ hb2 _.
      split.
      + now constructor.
      + eapply wfTermConv; [now econstructor| now eapply TypeSym].
      + eapply wfTermConv; [now econstructor| now eapply TypeSym].
    - intros * hA _ hB _ hCC' [hC hC'] htt' [? ht ht'] huu' [? hu hu'].
      split.
      + now eapply typing_subst1.
      + now eapply (wfTermProdRec (A := A) (B := B)).
      + eapply wfTermConv.
        * eapply (wfTermProdRec (A := A) (B := B)); tea.
          eapply wfTermConv; [exact hu'| now eapply prodRecMotive_conv].
        * eapply TypeSym; now eapply typing_subst1.
    - intros * hA _ hB _ hC _ hA' _ hB' _ hΣ _ ha _ hb _ ha' _ hb' _ hu _.
      assert [|- Γ] by boundary.
      assert (hp : [Γ |- tPairW gr A' B' a b : tSigW gr A B])
        by (eapply wfTermConv; [now econstructor| now eapply TypeSym]).
      split.
      + now eapply typing_subst1.
      + now eapply (wfTermProdRec (A := A) (B := B)).
      + eapply (wfTermConv (A := C[(tPairW gr A B a b)..])).
        * rewrite <- prodRecMotive_beta.
          eapply tm_subst; tea.
          now eapply (fst scons2_well_subst).
        * eapply typing_subst1; [|eapply TypeRefl; exact hC].
          eapply TermPairWCong; tea.
          1: eapply TypeRefl; now constructor.
          all: now eapply TermRefl.
    - intros * ? [] ? [].
      split ; gen_typing.
    - intros * ? [].
      eauto.
  Qed.

  Corollary boundary_tm Γ A t : [Γ |- t : A] -> [Γ |- A].
  Proof.
    now intros ?%boundary.
  Qed.

  Corollary boundary_ty_conv_l Γ A B : [Γ |- A ≅ B] -> [Γ |- A].
  Proof.
    now intros ?%boundary.
  Qed.

  Corollary boundary_ty_conv_r Γ A B : [Γ |- A ≅ B] -> [Γ |- B].
  Proof.
    now intros ?%boundary.
  Qed.

  Corollary boundary_red_ty_r Γ A B : [Γ |- A ⤳* B] -> [Γ |- B].
  Proof.
    now intros ?%RedConvTyC%boundary.
  Qed.

  Corollary boundary_tm_conv_l Γ A t u : [Γ |- t ≅ u : A] -> [Γ |- t : A].
  Proof.
    now intros []%boundary.
  Qed.

  Corollary boundary_tm_conv_r Γ A t u : [Γ |- t ≅ u : A] -> [Γ |- u : A].
  Proof.
    now intros []%boundary.
  Qed.

  Corollary boundary_tm_conv_ty Γ A t u : [Γ |- t ≅ u : A] -> [Γ |- A].
  Proof.
    now intros []%boundary.
  Qed.

  Corollary boundary_red_tm_r Γ A t u : [Γ |- t ⤳* u : A] -> [Γ |- u : A].
  Proof.
    now intros []%RedConvTeC%boundary.
  Qed.

  Corollary boundary_red_tm_ty Γ A t u : [Γ |- t ⤳* u : A] -> [Γ |- A].
  Proof.
    now intros []%RedConvTeC%boundary.
  Qed.

End Boundary.

#[export] Hint Resolve
boundary_tm boundary_ty_conv_l boundary_ty_conv_r
boundary_tm_conv_l boundary_tm_conv_r boundary_tm_conv_ty
boundary_red_tm_l boundary_red_tm_r boundary_red_tm_ty
boundary_red_ty_r : boundary.

Lemma boundary_ctx_conv_l `{!TypingSubst de} (Γ Δ : context) :
  [ |- Γ ≅ Δ] ->
  [|- Γ].
Proof.
  destruct 1.
  all: econstructor ; boundary.
Qed.

#[export] Hint Resolve boundary_ctx_conv_l : boundary.

Corollary conv_ctx_refl_l `{!TypingSubst de} (Γ Δ : context) :
[ |- Γ ≅ Δ] ->
[|- Γ ≅ Γ].
Proof.
  intros.
  eapply ctx_refl ; boundary.
Qed.

Section ConvCtx.

  Context `{!TypingSubst de}.

  Lemma conv_well_subst (Γ Δ : context) :
    [ |- Γ ≅ Δ] ->
    [Γ |-s tRel : Δ].
  Proof.
    intros; eapply _conv_well_subst; tea; boundary.
  Qed.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter; intros; red;intros; eapply _stability; tea; boundary.
  Qed.


  #[global] Instance ConvCtxSym : Symmetric ConvCtx.
  Proof.
    intros Γ Δ.
    induction 1.
    all: constructor ; tea.
    eapply stability ; tea.
    now symmetry.
  Qed.

  Corollary conv_ctx_refl_r (Γ Δ : context) :
    [ |- Γ ≅ Δ] ->
    [|- Δ ≅ Δ].
  Proof.
    intros H.
    symmetry in H.
    now eapply ctx_refl ; boundary.
  Qed.

  #[global] Instance ConvCtxTrans : Transitive ConvCtx.
  Proof.
    intros Γ1 Γ2 Γ3 H1 H2.
    induction H1 in Γ3, H2 |- *.
    all: inversion H2 ; subst ; clear H2.
    all: constructor.
    1: eauto.
    etransitivity ; tea.
    now eapply stability.
  Qed.


Lemma in_ctx_conv_r Γ' Γ n decl :
  [|-[de] Γ' ≅ Γ] ->
  in_ctx Γ n decl ->
  ∑ decl', (in_ctx Γ' n decl') × ([Γ' |-[de] decl' ≅ decl]).
Proof.
  intros Hconv Hin.
  induction Hin in Γ', Hconv |- *.
  all: inversion Hconv ; subst ; clear Hconv.
  1: eexists ; split.
  - now econstructor.
  - cbn.
    renToWk.
    eapply typing_wk ; tea.
    econstructor.
    all: now boundary.
  - edestruct IHHin as [d'' [??]].
    1: eassumption.
    cbn in *.
    econstructor ; split.
    1: now econstructor.
    cbn.
    renToWk.
    eapply typing_wk ; tea.
    econstructor.
    all: now boundary.
Qed.

Lemma in_ctx_conv_l Γ' Γ n decl' :
  [|-[de] Γ' ≅ Γ] ->
  in_ctx Γ' n decl' ->
  ∑ decl, (in_ctx Γ n decl) × ([Γ' |-[de] decl' ≅ decl]).
Proof.
  intros ? Hin.
  eapply in_ctx_conv_r in Hin as [? []].
  2: now symmetry.
  eexists ; split ; tea.
  symmetry.
  now eapply stability.
Qed.

End ConvCtx.

Section TypingStronger.
  Context `{!TypingSubst de}.

  Theorem stability1 (Γ : context) A A' :
    [Γ |- A ≅ A'] ->
    (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
    × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
    × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
    × (forall (T t u : term),
          [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
  Proof.
    intros.
    apply _stability1 ; tea.
    all: boundary.
  Qed.


  Lemma idElimMotiveCtxConv {Γ Γ' A A' x x'} :
    [|- Γ ≅ Γ'] ->
    [Γ |- A ≅ A'] ->
    [Γ |- x ≅ x' : A] ->
    [ |- (Γ',, A'),, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) ≅ (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
  Proof.
    intros.
    assert [|- Γ] by boundary.
    assert [Γ |- A] by boundary.
    assert [Γ' |- A'].
    {
    eapply stability.
    2: now symmetry.
    now boundary.
    }
    apply _idElimMotiveCtxConv ; eauto.
    - constructor.
      1: constructor ; boundary.
      constructor.
      + eapply typing_wk.
        2: constructor.
        all: boundary.
      + eapply typing_wk.
        2: constructor.
        all: boundary.
      + rewrite wk1_ren_on.
        do 2 constructor.
        all: boundary.
    - constructor.
      1: econstructor ; boundary.
      constructor.
      + eapply typing_wk.
        2: constructor.
        all: boundary.
      + eapply typing_wk.
        2: econstructor ; boundary.
        eapply stability.
        2: now symmetry.
        econstructor ; tea.
        boundary.
      + rewrite wk1_ren_on.
        do 2 constructor.
        all: boundary.
  Qed.

  Lemma termGen' Γ t A :
    [Γ |- t : A] ->
    ∑ A', (termGenData Γ t A') × [Γ |- A' ≅ A].
  Proof.
    intros * H.
    destruct (_termGen _ _ _ H) as [? [? [->|]]].
    2: now eexists.
    eexists ; split ; tea.
    econstructor.
    boundary.
  Qed.

  Lemma typing_eta' {gr} (Γ : context) A B f :
    [Γ |- f : tProd gr A B] ->
    [Γ,, A |- eta_expand gr f : B].
  Proof.
    intros Hf.
    eapply typing_eta ; tea.
    - eapply prod_ty_inv.
      boundary.
    - eapply prod_ty_inv.
      boundary.
  Qed.

End TypingStronger.