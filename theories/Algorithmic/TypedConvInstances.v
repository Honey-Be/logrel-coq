(** * LogRel.TypedConvInstances: typed algorithmic conversion is an instance of generic typing. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationDefinition.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties TypedConvPER.

Import DeclarativeTypingProperties AlgorithmicTypedConvData BundledTypingData.


(** ** Instances *)

Module AlgorithmicConvProperties.
  Export AlgorithmicTypingData.

  #[local] Ltac intros_bn :=
    intros ;
    repeat match goal with | H : context [bn] |- _ => destruct H end ;
    econstructor ; try assumption.

  #[export, refine] Instance ConvTypeAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    ConvTypeProperties (ta := bn) := {}.
  Proof.
    2: split.
    - intros_bn.
      1-2: now constructor.
      now eapply algo_conv_tm_ty.
    - red ; intros_bn.
      eapply algo_conv_sym.
      + now econstructor.
      + now eapply ctx_refl.
    - red ; intros * Hconv [? ? ? Hconv'].
      econstructor ; tea.
      1: now apply Hconv.
      eapply algo_conv_trans ; tea.
      1: now eapply ctx_refl.
      now split.
    - intros_bn.
      1-2: now apply typing_wk.
      now apply algo_conv_wk.
    - intros_bn.
      1-2: now eapply algo_typing_sound.
      now eapply algo_conv_ty_expand.
    - intros_bn.
      1-2: now econstructor.
      do 2 econstructor.
    - intros_bn.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        * now eapply ctx_refl.
        * symmetry.
          now eapply algo_conv_sound in bun_conv_ty0.
      + now do 2 econstructor.
    - intros_bn.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        * now eapply ctx_refl.
        * symmetry.
          now eapply algo_conv_sound in bun_conv_ty0.
      + now do 2 econstructor.
    - intros * convA.
      pose proof convA as ?%bn_conv_sound.
      revert convA; intros_bn.
      + now econstructor.
      + econstructor; tea; econstructor; tea.
      + econstructor.
        1,2: now reflexivity.
        now econstructor.
    - intros_bn.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        * now eapply ctx_refl.
        * symmetry.
          now eapply algo_conv_sound in bun_conv_ty0.
      + now do 2 econstructor.
    - intros_bn.
      + now econstructor.
      + now econstructor.
      + now do 2 econstructor.
    - intros_bn.
      1-2: now eapply wfTypeProp.
      econstructor; [now econstructor|now econstructor|].
      eapply typePropConvAlg.
Qed.

  #[export, refine] Instance ConvTermAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    ConvTermProperties (ta := bn) := {}.
  Proof.
    1: split.
    - red ; intros_bn.
      eapply algo_conv_sym.
      + now econstructor.
      + now eapply ctx_refl.
    - red. intros * Hconv [? ? ? Hconv'].
      split ; tea.
      1: apply Hconv.
      eapply algo_conv_trans ; tea.
      + now apply ctx_refl.
      + now constructor.
      + now split.
    - intros_bn.
      all: eapply algo_conv_sound in bun_conv_ty ; tea.
      1-2: now econstructor.
      eapply algo_conv_conv ; tea.
      now apply ctx_refl.
    - intros_bn.
      1-3: now apply typing_wk.
      now apply algo_conv_wk.
    - intros_bn.
      1-2: now eapply inf_conv_decl.
      eapply algo_conv_tm_expand ; tea.
      reflexivity.
    - intros_bn.
      + boundary.
      + eapply algo_conv_sound in bun_conv_ne_conv ; tea.
        econstructor ; tea.
        boundary.
      + eapply algo_conv_sound in bun_conv_ne_conv ; tea.
        econstructor ; tea.
        boundary.
      + econstructor.
        1-3: reflexivity.
        now econstructor.
    - intros_bn.
      + now constructor.
      + constructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now apply ctx_refl.
        eapply algo_conv_sound in bun_conv_tm0 ; tea.
        symmetry.
        now constructor.
      + now do 2 econstructor.
    - intros_bn.
      + now constructor.
      + constructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now apply ctx_refl.
        eapply algo_conv_sound in bun_conv_tm0 ; tea.
        symmetry.
        now constructor.
      + now do 2 econstructor.
    - intros * [] [] [] ? [] ? []; constructor; tea.
      + boundary.
      + eauto using inf_conv_decl.
      + eauto using inf_conv_decl.
      + econstructor.
        1-3: reflexivity.
        econstructor.
        1-2: eapply isFun_whnf ;
          match goal with H : isWfFun _ _ _ _ ?f |- isFun ?f => destruct H end; constructor;
          match goal with H : [_ |-[bn] ?f ~ ?f : _] |- whne ?f =>
            now destruct H as [?????%algo_conv_wh] end.
        eassumption.
    - intros_bn.
      1-3: gen_typing.
      now do 2 econstructor.
    - intros_bn.
      1-3: gen_typing.
      now do 2 econstructor.
    - intros_bn.
      1-2: gen_typing.
      now do 2 econstructor.
   - intros * [] [] [] ? [] ? [] []; constructor; tea.
      + boundary.
      + eauto using inf_conv_decl.
      + eauto using inf_conv_decl.
      + econstructor.
        1-3: reflexivity.
        econstructor; tea.
        1-2: eapply isPair_whnf;
          match goal with H : isWfPair _ _ _ _ ?f |- isPair ?f => destruct H end; constructor;
          match goal with H : [_ |-[bn] ?f ~ ?f : _] |- whne ?f =>
            now destruct H as [?????%algo_conv_wh] end.
    - intros_bn.
      1-3: gen_typing.
      now do 2 econstructor.
    - intros * convA.
      assert [Γ |-[de] A ≅ A'] by (econstructor; now pose proof convA as ?%bn_conv_sound).
      revert convA; intros_bn.
      + now econstructor.
      + econstructor; tea; now econstructor.
      + econstructor; try reflexivity.
        now econstructor.
    - intros * convA convx convy tp tp'.
      pose proof convA as ?%bn_conv_sound.
      pose proof convx as ?%bn_conv_sound.
      pose proof convy as ?%bn_conv_sound.
      pose proof tp as ?%bn_typing_sound.
      pose proof tp' as ?%bn_typing_sound.
      revert convA convx convy tp tp'; intros_bn.
      + now econstructor.
      + now econstructor.
      + econstructor.
        1: econstructor; tea; now econstructor.
        symmetry; econstructor; tea.
      + econstructor; try reflexivity.
        now econstructor.
    - intros_bn.
      + now constructor.
      + constructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now apply ctx_refl.
        eapply algo_conv_sound in bun_conv_tm0 ; tea.
        symmetry.
        now constructor.
      + now do 2 econstructor.
    - intros * ???? convΣ.
      pose proof convΣ as ?%bn_conv_sound.
      revert convΣ; intros_bn.
      + econstructor.
        all: first [now eapply algo_typing_sound | now eapply inf_conv_decl].
      + eapply wfTermConv.
        1: econstructor ; first [now eapply algo_typing_sound | now eapply inf_conv_decl].
        now eapply TypeSym.
      + econstructor.
        1-3: reflexivity.
        now econstructor.
    - intros_bn.
      1-2: now econstructor.
      now do 2 econstructor.
    - intros * tyA convA.
      pose proof convA as hA%bn_conv_sound.
      assert [Γ |-[de] A] by boundary.
      assert [Γ |-[de] A'] by boundary.
      revert tyA convA; intros_bn.
      + now econstructor.
      + now econstructor.
      + eapply wfTermConv; [now econstructor|].
        constructor. now eapply TypeSym.
      + econstructor; try reflexivity.
        now econstructor.
    - intros * tyA convA convhd convtl.
      pose proof convA as hA%bn_conv_sound.
      pose proof convhd as hhd%bn_conv_sound.
      pose proof convtl as htl%bn_conv_sound.
      assert [Γ |-[de] A] by boundary.
      assert [Γ |-[de] A'] by boundary.
      assert [Γ |-[de] tList A ≅ tList A'] by now constructor.
      revert tyA convA convhd convtl; intros_bn.
      + now econstructor.
      + eapply wfTermConv; [|now eapply TypeSym].
        econstructor; tea.
        * eapply wfTermConv; [|eassumption]; boundary.
        * eapply wfTermConv; [|eassumption]; boundary.
      + econstructor; try reflexivity.
        now econstructor.
    - intros * convP.
      pose proof convP as hP%bn_conv_sound.
      revert convP; intros_bn.
      + now econstructor.
      + now eapply wfTermPrf.
      + now eapply wfTermPrf.
      + econstructor; try reflexivity.
        now eapply termPrfCongAlg.
    - intros * tyA convA convB.
      pose proof convA as hA%bn_conv_sound.
      pose proof convB as hB%bn_conv_sound.
      assert [Γ |-[de] A] by boundary.
      assert [Γ |-[de] A'] by boundary.
      revert tyA convA convB; intros_bn.
      + now eapply wfTypeProp.
      + now eapply wfTermPall.
      + eapply wfTermPall; tea.
        eapply stability; tea.
        econstructor; [now eapply ctx_refl|now symmetry].
      + econstructor; try reflexivity.
        now eapply termPallCongAlg.
    - intros * tyP tyt tyu wt wu nt nu.
      assert (∑ T, whne t -> [Γ |-[al] t ~ t ▹ T]) as [T HT].
      { pose proof wt as wt'; eapply whnf_can_whne in wt' as [hc|hn].
        - exists t; intros hn; exfalso; now eapply can_whne_exclusive.
        - destruct (nt hn) as [_ _ _ T HT _]; now exists T. }
      assert (∑ U, whne u -> [Γ |-[al] u ~ u ▹ U]) as [U HU].
      { pose proof wu as wu'; eapply whnf_can_whne in wu' as [hc|hn].
        - exists u; intros hn; exfalso; now eapply can_whne_exclusive.
        - destruct (nu hn) as [_ _ _ U HU _]; now exists U. }
      pose proof (bn_typing_sound _ _ _ tyP) as hP.
      pose proof (bn_typing_sound _ _ _ tyt) as ht.
      pose proof (bn_typing_sound _ _ _ tyu) as hu.
      econstructor; tea.
      + boundary.
      + now econstructor.
      + econstructor; try reflexivity.
        now eapply termPrfIrrAlg.
  Qed.

  (** Stage OB: helpers for the stuck equalities and casts. *)
  Section NeuHelpers.
    Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
      `{!PropConstructorsInj de}.

    Lemma bn_wfty_sound Γ A : [Γ |-[bn] A] -> [Γ |-[de] A].
    Proof.
      intros []; now eapply algo_typing_sound.
    Qed.

    Lemma bn_neu_sound Γ A m n : [Γ |-[bn] m ~ n : A] -> [Γ |-[de] m ~ n : A].
    Proof.
      intros [? ? ? ? h hc].
      eapply algo_conv_sound in h; tea.
      now eapply neuConvConv.
    Qed.

    Lemma algo_ty_list_inv Γ A A' : [Γ |-[al] tList A ≅ tList A'] -> [Γ |-[al] A ≅ A'].
    Proof.
      intros h; inversion h; subst.
      repeat match goal with r : [tList _ ⤳* _] |- _ =>
        eapply red_whnf in r; [|now constructor]; subst end.
      match goal with hh : ConvTypeRedAlg _ (tList _) _ |- _ => inversion hh; subst end; tea.
      match goal with w : whne (tList _) |- _ => inversion w end.
    Qed.

    Lemma algo_ty_sigW_inv Γ gr A A' B B' :
      [Γ |-[al] tSigW gr A B ≅ tSigW gr A' B'] -> [Γ |-[al] A ≅ A'] × [Γ,, A |-[al] B ≅ B'].
    Proof.
      intros h; inversion h; subst.
      repeat match goal with r : [tSigW _ _ _ ⤳* _] |- _ =>
        eapply red_whnf in r; [|now constructor]; subst end.
      match goal with hh : ConvTypeRedAlg _ (tSigW _ _ _) _ |- _ => inversion hh; subst end.
      1: now split.
      match goal with w : whne (tSigW _ _ _) |- _ => inversion w end.
    Qed.

    Lemma algo_tm_cons_inv Γ A A0 A0' h h' t t' :
      [Γ |-[al] tCons A0 h t ≅ tCons A0' h' t' : tList A] ->
      [Γ |-[al] h ≅ h' : A] × [Γ |-[al] t ≅ t' : tList A].
    Proof.
      intros H; inversion H; subst.
      repeat match goal with
        | r : [tList _ ⤳* _] |- _ => eapply red_whnf in r; [|now constructor]; subst
        | r : [tCons _ _ _ ⤳* _] |- _ => eapply red_whnf in r; [|now constructor]; subst
        end.
      match goal with hh : ConvTermRedAlg _ _ (tCons _ _ _) _ |- _ => inversion hh; subst end.
      1: now split.
      match goal with n : ConvNeuAlg _ _ (tCons _ _ _) _ |- _ =>
        apply algo_conv_wh in n as [w _]; inversion w end.
    Qed.

    Lemma algo_tm_pairW_inv Γ gr A B g0 g0' A0 A0' B0 B0' a1 a1' a2 a2' :
      [Γ |-[al] tPairW g0 A0 B0 a1 a2 ≅ tPairW g0' A0' B0' a1' a2' : tSigW gr A B] ->
      [Γ |-[al] a1 ≅ a1' : A] × [Γ |-[al] a2 ≅ a2' : B[a1..]].
    Proof.
      intros H; inversion H; subst.
      repeat match goal with
        | r : [tSigW _ _ _ ⤳* _] |- _ => eapply red_whnf in r; [|now constructor]; subst
        | r : [tPairW _ _ _ _ _ ⤳* _] |- _ => eapply red_whnf in r; [|now constructor]; subst
        end.
      match goal with hh : ConvTermRedAlg _ _ (tPairW _ _ _ _ _) _ |- _ => inversion hh; subst end.
      1: now split.
      match goal with n : ConvNeuAlg _ _ (tPairW _ _ _ _ _) _ |- _ =>
        apply algo_conv_wh in n as [w _]; inversion w end.
    Qed.

    Lemma neu_red_of Γ m n T T' :
      [Γ |-[al] m ~ n ▹ T] -> [Γ |-[de] T ⤳* T'] -> isType T' -> [Γ |-[al] m ~h n ▹ T'].
    Proof.
      intros h r i.
      econstructor; [exact h|now eapply redty_red|now eapply isType_whnf].
    Qed.

  End NeuHelpers.

  Ltac bn_sound_all :=
    repeat match goal with
    | H : [_ |-[bn] _ ≅ _ : _] |- _ =>
        let h := fresh "hc" in pose proof H as h%bn_conv_sound; destruct H
    | H : [_ |-[bn] _ ≅ _] |- _ =>
        let h := fresh "hc" in pose proof H as h%bn_conv_sound; destruct H
    | H : [_ |-[bn] _ ~ _ : _] |- _ =>
        let h := fresh "hn" in pose proof H as h%bn_neu_sound; destruct H
    | H : [_ |-[bn] _ : _] |- _ =>
        let h := fresh "ht" in pose proof H as h%bn_typing_sound; destruct H
    | H : [_ |-[bn] _] |- _ =>
        let h := fresh "hw" in pose proof H as h%bn_wfty_sound; destruct H
    end.

  Ltac al_whne :=
    match goal with
    | h : [_ |-[al] ?m ~ _ ▹ _] |- whne ?m =>
        let w := fresh in pose proof h as w; eapply algo_conv_wh in w; exact (fst w)
    | h : [_ |-[al] _ ~ ?n ▹ _] |- whne ?n =>
        let w := fresh in pose proof h as w; eapply algo_conv_wh in w; exact (snd w)
    end.

  Ltac al_prep :=
    repeat match goal with
    | h : [?Γ |-[al] ?m ~ ?n ▹ ?T], hT : [_ |-[de] ?T ≅ ?X] |- _ =>
      tryif (match goal with _ : [_ |-[al] m ~h n ▹ _] |- _ => idtac end) then fail else idtac;
      lazymatch X with
      | U => pose proof (neu_red_of _ _ _ _ _ h (red_compl_univ_r _ _ hT) UnivType)
      | tNat => pose proof (neu_red_of _ _ _ _ _ h (red_compl_nat_r _ _ hT) NatType)
      | tList _ =>
          let r := fresh in destruct (red_compl_list_r _ _ _ hT) as [? [r _]];
          pose proof (neu_red_of _ _ _ _ _ h r ListType)
      | tSigW _ _ _ =>
          let r := fresh in destruct (red_compl_sigW_r _ _ _ _ hT) as [? [? [r _ _]]];
          pose proof (neu_red_of _ _ _ _ _ h r SigWType)
      | tId _ _ _ =>
          let r := fresh in destruct (red_compl_id_r _ _ _ _ _ hT) as [? [? [? [r _ _ _]]]];
          pose proof (neu_red_of _ _ _ _ _ h r IdType)
      | _ =>
          match goal with w : whne X |- _ =>
            let r := fresh in let i := fresh in
            destruct (red_ty_complete_r _ _ _ (NeType w) hT) as [? [r i]];
            pose proof (neu_red_of _ _ _ _ _ h r i)
          end
      end
    end.
  Ltac bd := refold; boundary.

  #[export, refine] Instance ConvNeuAlgProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    ConvNeuProperties (ta := bn) := {}.
  Proof.
    1: split.
    - intros ? ? [].
      assert ([Γ |-[bn] x ~ y ▹ bun_conv_ne_conv_ty]) as Hconv.
      {
        now econstructor.
      }
      eapply algo_conv_sym in Hconv as [? []].
      2: now eapply ctx_refl.
      econstructor ; tea.
      etransitivity ; tea.
      now symmetry.
    - red. intros_bn.
      + eapply algo_conv_trans ; tea.
        all: first [now constructor | now apply ctx_refl | (split; eassumption)].
      + eassumption.
    - intros_bn.
      1: eassumption.
      etransitivity ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
    - intros_bn.
      + destruct bun_conv_ne_conv_l.
        eexists.
        gen_typing.
      + destruct bun_conv_ne_conv_r.
        eexists.
        gen_typing.
      + now apply algo_conv_wk.
      + now apply typing_wk.
    - now intros * [?????%algo_conv_wh].
    - intros * [? ? Hty].
      inversion Hty ; subst ; clear Hty.
      econstructor.
      + assumption.
      + eexists. now econstructor.
      + eexists. now econstructor.
      + now econstructor.
      + eassumption.
  - intros *
    [? ? ? ? Hf (?&?&[])%red_compl_prod_r]
    [? ? ? ? Ht].
    econstructor ; tea.
    + eapply algo_conv_sound,conv_neu_sound in Hf ; tea.
      eapply boundary in Hf as [_ Hf _].
      eexists ; econstructor.
      * econstructor ; tea.
        now eapply RedConvTyC.
      * now econstructor.
    + eapply algo_conv_sound,conv_neu_sound in Hf as Hg ; tea.
      eapply boundary in Hg as [_ _ Hg].
      eexists ; econstructor.
      * econstructor ; tea.
        now eapply RedConvTyC.
      * now econstructor.
    + econstructor.
      * econstructor ; tea.
        2: econstructor.
        now eapply redty_red.
      * eapply algo_conv_conv ; tea.
        now eapply ctx_refl.
    + eapply typing_subst1 ; tea.
      econstructor.
      eassumption.
  - intros_bn.
    + eexists.
      econstructor ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + eexists.
      econstructor ; tea.
      * econstructor ; tea.
        eapply typing_subst1 ; tea.
        2: now eapply algo_conv_sound in bun_conv_ty.
        now do 2 econstructor.
      * econstructor ; tea.
        eapply elimSuccHypTy_conv ; tea.
        now eapply algo_conv_sound in bun_conv_ty.
      * eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
        eapply boundary in Hconv as [].
        now econstructor.
    + econstructor ; tea.
      econstructor ; tea.
      2: now econstructor.
      now eapply redty_red, red_compl_nat_r.
    + econstructor.
      eapply typing_subst1 ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
  - intros_bn.
    + eexists.
      econstructor ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + eexists.
      econstructor ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + econstructor ; tea.
      econstructor ; tea.
      2: now econstructor.
      now eapply redty_red, red_compl_empty_r.
    + econstructor.
      eapply typing_subst1 ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
  - intros * [].
    pose proof bun_conv_ne_conv_conv as [?[?[]]]%red_compl_sig_r.
    econstructor; tea.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + do 2 econstructor; tea.
      2: constructor.
      now eapply redty_red.
  - intros * [].
    pose proof bun_conv_ne_conv_conv as [?[?[]]]%red_compl_sig_r.
    econstructor; tea.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + eexists.
      econstructor; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      eapply boundary in Hconv as [].
      now econstructor.
    + do 2 econstructor; tea.
      2: constructor.
      now eapply redty_red.
    + eapply typing_subst1 ; tea.
      eapply algo_conv_sound, conv_neu_sound in bun_conv_ne_conv as Hconv ; tea.
      econstructor; eapply lrefl.
      eapply TermConv; tea; refold.
      etransitivity; tea.
      symmetry; econstructor; tea.
      boundary.
  - intros * tyA tyx convA convx convP convhr convy [???? conve conv].
    pose proof convA as ?%bn_conv_sound.
    pose proof convx as ?%bn_conv_sound.
    pose proof convP as ?%bn_conv_sound.
    pose proof convhr as ?%bn_conv_sound.
    pose proof convy as ?%bn_conv_sound.
    econstructor; tea.
    + eexists; econstructor; try boundary.
      apply algo_conv_sound, conv_neu_sound in conve; tea.
      econstructor; [boundary|]; tea.
    + eexists; econstructor; try boundary.
      * econstructor; tea; boundary.
      * eapply stability; [boundary|].
        eapply idElimMotiveCtxConv; tea.
        1: now eapply ctx_refl.
      * econstructor; [now boundary|].
        eapply typing_subst2; tea.
        cbn ; rewrite 2!wk1_ren_on, 2! shift_one_eq.
        unfold reflAt; econstructor; tea.
        1: econstructor; boundary.
        econstructor; [boundary|].
        econstructor; [boundary|tea].
      * econstructor; tea; boundary.
      * apply algo_conv_sound, conv_neu_sound in conve ; tea.
        econstructor; [boundary|]; tea.
        etransitivity; tea.
        econstructor; tea.
    + destruct convA, convx, convP, convhr, convy.
      pose proof conv as [?[?[?[[]]]]]%red_compl_id_r.
      econstructor; tea.
      econstructor; constructor + tea.
    + eapply TypeRefl; refold; eapply typing_subst2; tea.
      all: try boundary.
      cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
      apply algo_conv_sound, conv_neu_sound in conve ; tea.
      econstructor; [boundary|]; tea.
  - intros * tyA tyB convC [] convu.
    pose proof convC as hC%bn_conv_sound.
    pose proof convu as hu%bn_conv_sound.
    assert [Γ |-[de] A] by (destruct tyA; now eapply algo_typing_sound).
    assert [Γ,, A |-[de] B] by (destruct tyB; now eapply algo_typing_sound).
    assert [Γ |-[de] tSigW gr A B] by now constructor.
    eapply algo_conv_sound in bun_conv_ne_conv as hnn ; tea.
    assert [Γ |-[de] n ~ n' : tSigW gr A B] as hnnΣ by now econstructor.
    assert [Γ |-[de] n ≅ n' : tSigW gr A B] as hnnc by now eapply conv_neu_sound.
    assert [Γ,, tSigW gr A B |-[de] C] by boundary.
    assert [Γ,, tSigW gr A B |-[de] C'] by boundary.
    assert [Γ,, A,, B |-[de] u : prodRecMotive gr A B C] by boundary.
    assert [Γ,, A,, B |-[de] u' : prodRecMotive gr A B C] by boundary.
    assert [Γ |-[de] n : tSigW gr A B] by boundary.
    assert [Γ |-[de] n' : tSigW gr A B] by boundary.
    pose proof bun_conv_ne_conv_conv as [A1 [B1 [redT eA eB]]]%red_compl_sigW_r.
    assert [Γ |-[de] A1] by boundary.
    assert [Γ,, A1 |-[de] B1] by boundary.
    assert [|-[de] Γ,, A1 ≅ Γ,, A] by (eapply conv_ccons; [eapply ctx_refl; boundary|tea]).
    assert [|-[de] Γ,, A1,, B1 ≅ Γ,, A,, B] by (eapply conv_ccons; tea).
    assert [Γ |-[de] tSigW gr A1 B1 ≅ tSigW gr A B] by (constructor; tea).
    assert [|-[de] Γ,, tSigW gr A1 B1 ≅ Γ,, tSigW gr A B] by (eapply conv_ccons; [eapply ctx_refl; boundary|tea]).
    econstructor; tea.
    + eexists; eapply (wfTermProdRec (A := A) (B := B)); tea.
    + eexists; eapply (wfTermProdRec (A := A) (B := B)); tea.
      eapply wfTermConv; tea.
      now eapply prodRecMotive_conv.
    + eapply (neuProdRecCong (A := A1) (B := B1)).
      * econstructor; tea.
        2: constructor.
        now eapply redty_red.
      * eapply (fst bundled_conv_conv); tea.
      * eapply algo_conv_conv.
        -- destruct convu; eassumption.
        -- eassumption.
        -- eapply TypeSym, prodRecMotive_conv_annot; tea.
           eapply TypeRefl, stability; tea.
        -- eassumption.
        -- eassumption.
    + eapply TypeRefl.
      now eapply typing_subst1.
  - intros * tyA convA convP convhn convhc [].
    pose proof convA as hA%bn_conv_sound.
    pose proof convP as hP%bn_conv_sound.
    pose proof convhn as hhn%bn_conv_sound.
    pose proof convhc as hhc%bn_conv_sound.
    assert [Γ |-[de] A] by (destruct tyA; now eapply algo_typing_sound).
    assert [Γ |-[de] A'] by boundary.
    assert [Γ |-[de] tList A] by now constructor.
    assert [Γ |-[de] tList A ≅ tList A'] as hLA by now constructor.
    eapply algo_conv_sound in bun_conv_ne_conv as hnn ; tea.
    assert [Γ |-[de] n ~ n' : tList A] as hnnL by now econstructor.
    assert [Γ |-[de] n ≅ n' : tList A] as hnnc by now eapply conv_neu_sound.
    assert [Γ |-[de] n : tList A] by boundary.
    assert [Γ |-[de] n' : tList A] by boundary.
    assert [Γ,, tList A |-[de] P] by boundary.
    assert [Γ,, tList A |-[de] P'] by boundary.
    assert [|-[de] Γ,, tList A' ≅ Γ,, tList A]
      by (eapply conv_ccons; [eapply ctx_refl; boundary|now eapply TypeSym]).
    assert [Γ,, tList A' |-[de] P'] by (eapply stability; tea).
    assert [Γ |-[de] P[(tNil A)..] ≅ P'[(tNil A')..]].
    {
      eapply typing_subst1; [|exact hP].
      eapply TermNilCong; tea. now eapply TypeRefl.
    }
    assert [Γ |-[de] elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' P']
      by now eapply elimConsHypTy_conv.
    pose proof bun_conv_ne_conv_conv as [A1 [redT eA1]]%red_compl_list_r.
    econstructor; tea.
    + eexists; eapply wfTermListElim; tea; refold; boundary.
    + eexists; eapply wfTermListElim; tea.
      * eapply wfTermConv; [|eassumption]; refold; boundary.
      * eapply wfTermConv; [|eassumption]; refold; boundary.
      * eapply wfTermConv; tea.
    + eapply (neuListElimCong (A'' := A1)).
      * econstructor; tea.
        2: constructor.
        now eapply redty_red.
      * destruct convP; eassumption.
      * destruct convhn; eassumption.
      * destruct convhc; eassumption.
    + eapply TypeRefl.
      now eapply typing_subst1.
  - intros * tyA convA tye tye'.
    pose proof convA as hA%bn_conv_sound.
    assert [Γ |-[de] A] by (destruct tyA; now eapply algo_typing_sound).
    assert [Γ |-[de] A'] by boundary.
    pose proof (bn_typing_sound _ _ _ tye) as he.
    pose proof (bn_typing_sound _ _ _ tye') as he'.
    econstructor.
    + boundary.
    + eexists; now eapply wfTermPAbsurd.
    + eexists; now eapply wfTermPAbsurd.
    + eapply neuPAbsurdCongAlg.
      destruct convA; eassumption.
    + now eapply TypeRefl.
  (* Stage OB: stuck equalities. *)
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] A ≅ A'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; tea; bd.
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqCongAlg; tea; first [al_whne | eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eapply neuEqNatLAlg; [eassumption|tea].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|now econstructor|bd].
    + eexists; eapply wfTermEq; [now econstructor|now econstructor|bd].
    + eapply neuEqNatZeroRAlg; eassumption.
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|econstructor; bd|bd].
    + eexists; eapply wfTermEq; [now econstructor|econstructor; bd|bd].
    + eapply neuEqNatSuccRAlg; [tea|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqListLAlg; [now eapply algo_ty_list_inv|eassumption|tea].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqListNilRAlg; [now eapply algo_ty_list_inv|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    match goal with h : [_ |-[al] tCons _ _ _ ≅ tCons _ _ _ : _] |- _ =>
      pose proof (algo_tm_cons_inv _ _ _ _ _ _ _ _ h) as [] end.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqListConsRAlg; [now eapply algo_ty_list_inv|tea|tea|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    match goal with h : [_ |-[al] tSigW _ _ _ ≅ tSigW _ _ _] |- _ =>
      pose proof (algo_ty_sigW_inv _ _ _ _ _ _ h) as [] end.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqSigWLAlg; [tea|tea|eassumption|tea].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    match goal with h : [_ |-[al] tSigW _ _ _ ≅ tSigW _ _ _] |- _ =>
      pose proof (algo_ty_sigW_inv _ _ _ _ _ _ h) as [] end.
    match goal with h : [_ |-[al] tPairW _ _ _ _ _ ≅ tPairW _ _ _ _ _ : _] |- _ =>
      pose proof (algo_tm_pairW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h) as [] end.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqSigWRAlg; [tea|tea|tea|tea|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] A ≅ A'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermEqTy; tea.
    + eexists; eapply wfTermEqTy; bd.
    + eapply neuEqTyLAlg; tea; first [al_whne | eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] B ≅ B'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermEqTy; tea.
    + eexists; eapply wfTermEqTy; bd.
    + eapply neuEqTyRAlg; tea; first [al_whne | eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  (* Stage OB: stuck casts. *)
  - intros *; intros; bn_sound_all.
    assert [Γ |-[de] A ≅ A'] by (eapply convUniv, conv_neu_sound; tea).
    assert (whne A) by al_whne.
    al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastLAlg; tea; first [al_whne | eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] B ≅ B'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastRAlg; tea; first [al_whne | eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastHeadAlg; tea.
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastSigWAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastListAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastIdAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  (* Stage OB: Cast-Refl on neutrals. *)
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea.
    + tea.
    + eapply neuCastReflLAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + tea.
    + eexists; eapply wfTermCast; tea.
    + eapply neuCastReflRAlg; [tea|tea|eassumption].
    + eapply TypeTrans; eassumption.
  Qed.

End AlgorithmicConvProperties.

Module IntermediateTypingProperties.
  Export BundledIntermediateData.
  Import AlgorithmicConvProperties.

  #[export, refine] Instance WfCtxIntProperties : WfContextProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    1-2: now econstructor.
    1-2: gen_typing.
    1-4: intros * [] ; gen_typing.
  Qed.

  #[export, refine] Instance WfTypeIntProperties : WfTypeProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni ; gen_typing.
  Qed.

  #[export, refine] Instance TypingIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    TypingProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - intros * ? [].
      econstructor ; tea.
      symmetry.
      eapply RedConvTyC, subject_reduction_type ; tea.
    - intros * ? [].
      econstructor ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
    (* Stage OB: observational equality. *)
    - intros; now eapply wfTermEq.
    - intros; now eapply wfTermEqTy.
    - intros; now eapply wfTermEqRefl.
    - intros; now eapply wfTermEqTyRefl.
    - intros; now eapply wfTermEqTransp.
    - intros; now eapply wfTermCast.
    - intros * ? [].
      eapply wfTermConv; tea.
      eapply TypePrfCong, RedConvTeC, subject_reduction; tea.
  Qed.

  #[export, refine] Instance ConvTypeIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    ConvTypeProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - gen_typing.
    - intros * ? ?.
      apply convty_wk ; tea.
      now split.
    - intros * [] [] [] ; econstructor.
      1-3: eassumption.
      now eapply algo_conv_ty_expand.
    - intros ? ?.
      split.
      2-3: econstructor.
      1-3: assumption.
      do 2 econstructor.
    - intros * ?  [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        now eapply algo_conv_sound in bun_conv_ty.
      + now do 2 econstructor.
    - intros * ?  [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        now eapply algo_conv_sound in bun_conv_ty.
      + now do 2 econstructor.
    - intros. gen_typing.
    - intros * ?  [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        now eapply algo_conv_sound in bun_conv_ty.
      + now do 2 econstructor.
    - intros * [].
      split; tea.
      1-2: now econstructor.
      now do 2 econstructor.
    - intros ? ?.
      split; tea.
      1-2: now eapply wfTypeProp.
      econstructor; [now econstructor|now econstructor|eapply typePropConvAlg].
  Qed.

  #[export, refine] Instance ConvTermIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    ConvTermProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - gen_typing.
    - intros.
      apply (convtm_wk (ta := bn)) ; tea.
      now econstructor.
    - intros * [] [] _ _ _ _ [].
      econstructor ; tea.
      eapply algo_conv_tm_expand ; tea.
      reflexivity.
    - gen_typing.
    - intros * ? [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        econstructor.
        now eapply algo_conv_sound in bun_conv_tm.
      + now do 2 econstructor.
    - intros * ? [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        econstructor.
        now eapply algo_conv_sound in bun_conv_tm.
      + now do 2 econstructor.
    - intros * ? ? ? ? ? ? [].
      split ; tea.
      + gen_typing.
      + boundary.
      + do 2 econstructor ; [| |gen_typing].
        all: eapply isFun_whnf;
          match goal with H : isWfFun _ _ _ _ ?f |- isFun ?f => destruct H end; constructor;
          match goal with H : [_ |-[bni] ?f ~ ?f : _] |- whne ?f =>
            now destruct H as [?????%algo_conv_wh] end.
    - intros.
      eapply (convtm_nat (ta := bn)).
      now econstructor.
    - intros.
      eapply (convtm_zero (ta := bn)).
      now econstructor.
    - intros.
      now eapply (convtm_succ (ta := bn)).
    - intros * ? ? ? ? ? ? [] [].
      split ; tea.
      + gen_typing.
      + econstructor.
        1-3: reflexivity.
        econstructor; [| |gen_typing|gen_typing].
        all: eapply isPair_whnf;
          match goal with H : isWfPair _ _ _ _ ?f |- isPair ?f => destruct H end; constructor;
          match goal with H : [_ |-[bni] ?f ~ ?f : _] |- whne ?f =>
            now destruct H as [?????%algo_conv_wh] end.
    - intros ? HΓ.
      eapply (convtm_empty (ta := bn)).
      now econstructor.
    - intros; gen_typing.
    - intros * hA hx hy tp tp'.
      pose proof hA as ?%bn_conv_sound.
      pose proof hx as ?%bn_conv_sound.
      pose proof hy as ?%bn_conv_sound.
      destruct hA, hx, hy.
      econstructor; tea.
      + now econstructor.
      + now econstructor.
      + econstructor.
        1: econstructor; tea; now econstructor.
        symmetry; econstructor; tea.
      + econstructor; try reflexivity.
        now econstructor.
    - intros * ? [] [].
      split ; tea.
      + now econstructor.
      + econstructor ; tea.
        eapply stability ; tea.
        econstructor.
        1: now eapply ctx_refl.
        symmetry.
        econstructor.
        now eapply algo_conv_sound in bun_conv_tm.
      + now do 2 econstructor.
    - intros * ???? convΣ [] [] ????.
      pose proof convΣ as ?%bn_conv_sound.
      split ; tea.
      + now constructor.
      + now constructor.
      + eapply wfTermConv; [now constructor| now eapply TypeSym].
      + econstructor.
        1-3: reflexivity.
        now econstructor.
    - intros; now eapply (convtm_list (ta := bn)).
    - intros * tyA convA.
      pose proof convA as hA%bn_conv_sound.
      assert [Γ |-[de] A'] by boundary.
      destruct convA.
      split; tea.
      + now econstructor.
      + now econstructor.
      + eapply wfTermConv; [now econstructor|].
        constructor. now eapply TypeSym.
      + econstructor; try reflexivity.
        now econstructor.
    - intros * tyA convA convhd convtl.
      pose proof convA as hA%bn_conv_sound.
      pose proof convhd as hhd%bn_conv_sound.
      pose proof convtl as htl%bn_conv_sound.
      assert [Γ |-[de] A'] by boundary.
      assert [Γ |-[de] tList A ≅ tList A'] by now constructor.
      destruct convA, convhd, convtl.
      split; tea.
      + now econstructor.
      + eapply wfTermConv; [|now eapply TypeSym].
        econstructor; tea.
        * eapply wfTermConv; [|eassumption]; boundary.
        * eapply wfTermConv; [|eassumption]; boundary.
      + econstructor; try reflexivity.
        now econstructor.
    - intros; now eapply (convtm_prf (ta := bn)).
    - intros * tyA convA convB.
      pose proof convA as hA%bn_conv_sound.
      pose proof convB as hB%bn_conv_sound.
      assert [Γ |-[de] A'] by boundary.
      destruct convA, convB.
      split; tea.
      + now eapply wfTypeProp.
      + now eapply wfTermPall.
      + eapply wfTermPall; tea.
        eapply stability; tea.
        econstructor; [now eapply ctx_refl|now symmetry].
      + econstructor; try reflexivity.
        now eapply termPallCongAlg.
    - intros * hP ht hu wt wu nt nu.
      assert (∑ T, whne t -> [Γ |-[al] t ~ t ▹ T]) as [T HT].
      { pose proof wt as wt'; eapply whnf_can_whne in wt' as [hc|hn].
        - exists t; intros hn; exfalso; now eapply can_whne_exclusive.
        - destruct (nt hn) as [_ _ _ T HT _]; now exists T. }
      assert (∑ U, whne u -> [Γ |-[al] u ~ u ▹ U]) as [U HU].
      { pose proof wu as wu'; eapply whnf_can_whne in wu' as [hc|hn].
        - exists u; intros hn; exfalso; now eapply can_whne_exclusive.
        - destruct (nu hn) as [_ _ _ U HU _]; now exists U. }
      split; tea.
      + boundary.
      + now econstructor.
      + econstructor; try reflexivity.
        now eapply termPrfIrrAlg.
  Qed.

  #[export, refine] Instance ConvNeuIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    ConvNeuProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - gen_typing.
    - gen_typing.
    - intros.
      apply convneu_wk ; tea.
      now split.
    - now intros * [?????%algo_conv_wh].
    - intros * [? [[? [-> ]]]]%termGen'.
      econstructor.
      + gen_typing.
      + now eexists ; gen_typing.
      + now eexists ; gen_typing.
      + now econstructor.
      + eassumption.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - gen_typing.
    - (* Copy-paste of the proof above in ConvNeuAlgProperties but gen_typing fails (why ?) *)
      intros * tyA tyx convA convx convP convhr convy [???? conve conv].
      pose proof convA as ?%bn_conv_sound.
      pose proof convx as ?%bn_conv_sound.
      pose proof convP as ?%bn_conv_sound.
      pose proof convhr as ?%bn_conv_sound.
      pose proof convy as ?%bn_conv_sound.
      econstructor; tea.
      + eexists; econstructor; try boundary.
        apply algo_conv_sound,conv_neu_sound in conve ; tea.
        econstructor; [boundary|]; tea.
      + eexists; econstructor; try boundary.
        * econstructor; tea; boundary.
        * eapply stability; [boundary|].
          eapply idElimMotiveCtxConv; tea.
          1: now eapply ctx_refl.
        * econstructor; [now boundary|].
          eapply typing_subst2; tea.
          cbn ; rewrite 2!wk1_ren_on, 2! shift_one_eq.
          unfold reflAt; econstructor; tea.
          1: econstructor; boundary.
          econstructor; [boundary|].
          econstructor; [boundary|tea].
        * econstructor; tea; boundary.
        * apply algo_conv_sound,conv_neu_sound in conve ; tea.
          econstructor; [boundary|]; tea.
          etransitivity; tea.
          econstructor; tea.
      + destruct convA, convx, convP, convhr, convy.
        pose proof conv as [?[?[?[[]]]]]%red_compl_id_r.
        econstructor; tea.
        econstructor; constructor + tea.
      + eapply TypeRefl; refold; eapply typing_subst2; tea.
        all: try boundary.
        cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq.
        apply algo_conv_sound,conv_neu_sound in conve ; tea.
        econstructor; [boundary|]; tea.
    - intros * tyA tyB convC [] convu.
      pose proof convC as hC%bn_conv_sound.
      pose proof convu as hu%bn_conv_sound.
      assert [Γ |-[de] tSigW gr A B] by now constructor.
      eapply algo_conv_sound in bun_conv_ne_conv as hnn ; tea.
      assert [Γ |-[de] n ~ n' : tSigW gr A B] as hnnΣ by now econstructor.
      assert [Γ |-[de] n ≅ n' : tSigW gr A B] as hnnc by now eapply conv_neu_sound.
      assert [Γ,, tSigW gr A B |-[de] C] by boundary.
      assert [Γ,, tSigW gr A B |-[de] C'] by boundary.
      assert [Γ,, A,, B |-[de] u : prodRecMotive gr A B C] by boundary.
      assert [Γ,, A,, B |-[de] u' : prodRecMotive gr A B C] by boundary.
      assert [Γ |-[de] n : tSigW gr A B] by boundary.
      assert [Γ |-[de] n' : tSigW gr A B] by boundary.
      pose proof bun_conv_ne_conv_conv as [A1 [B1 [redT eA eB]]]%red_compl_sigW_r.
      assert [Γ |-[de] A1] by boundary.
      assert [Γ,, A1 |-[de] B1] by boundary.
      assert [|-[de] Γ,, A1 ≅ Γ,, A] by (eapply conv_ccons; [eapply ctx_refl; boundary|tea]).
      assert [|-[de] Γ,, A1,, B1 ≅ Γ,, A,, B] by (eapply conv_ccons; tea).
      assert [Γ |-[de] tSigW gr A1 B1 ≅ tSigW gr A B] by (constructor; tea).
      assert [|-[de] Γ,, tSigW gr A1 B1 ≅ Γ,, tSigW gr A B] by (eapply conv_ccons; [eapply ctx_refl; boundary|tea]).
      econstructor; tea.
      + eexists; eapply (wfTermProdRec (A := A) (B := B)); tea.
      + eexists; eapply (wfTermProdRec (A := A) (B := B)); tea.
        eapply wfTermConv; tea.
        now eapply prodRecMotive_conv.
      + eapply (neuProdRecCong (A := A1) (B := B1)).
        * econstructor; tea.
          2: constructor.
          now eapply redty_red.
        * eapply (fst bundled_conv_conv); tea.
        * eapply algo_conv_conv.
          -- destruct convu; eassumption.
          -- eassumption.
          -- eapply TypeSym, prodRecMotive_conv_annot; tea.
             eapply TypeRefl, stability; tea.
          -- eassumption.
          -- eassumption.
      + eapply TypeRefl.
        now eapply typing_subst1.
    - intros * tyA convA convP convhn convhc [].
      pose proof convA as hA%bn_conv_sound.
      pose proof convP as hP%bn_conv_sound.
      pose proof convhn as hhn%bn_conv_sound.
      pose proof convhc as hhc%bn_conv_sound.
      assert [Γ |-[de] A] by assumption.
      assert [Γ |-[de] A'] by boundary.
      assert [Γ |-[de] tList A] by now constructor.
      assert [Γ |-[de] tList A ≅ tList A'] as hLA by now constructor.
      eapply algo_conv_sound in bun_conv_ne_conv as hnn ; tea.
      assert [Γ |-[de] n ~ n' : tList A] as hnnL by now econstructor.
      assert [Γ |-[de] n ≅ n' : tList A] as hnnc by now eapply conv_neu_sound.
      assert [Γ |-[de] n : tList A] by boundary.
      assert [Γ |-[de] n' : tList A] by boundary.
      assert [Γ,, tList A |-[de] P] by boundary.
      assert [Γ,, tList A |-[de] P'] by boundary.
      assert [|-[de] Γ,, tList A' ≅ Γ,, tList A]
        by (eapply conv_ccons; [eapply ctx_refl; boundary|now eapply TypeSym]).
      assert [Γ,, tList A' |-[de] P'] by (eapply stability; tea).
      assert [Γ |-[de] P[(tNil A)..] ≅ P'[(tNil A')..]].
      {
        eapply typing_subst1; [|exact hP].
        eapply TermNilCong; tea. now eapply TypeRefl.
      }
      assert [Γ |-[de] elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' P']
        by now eapply elimConsHypTy_conv.
      pose proof bun_conv_ne_conv_conv as [A1 [redT eA1]]%red_compl_list_r.
      econstructor; tea.
      + eexists; eapply wfTermListElim; tea; refold; boundary.
      + eexists; eapply wfTermListElim; tea.
        * eapply wfTermConv; [|eassumption]; refold; boundary.
        * eapply wfTermConv; [|eassumption]; refold; boundary.
        * eapply wfTermConv; tea.
      + eapply (neuListElimCong (A'' := A1)).
        * econstructor; tea.
          2: constructor.
          now eapply redty_red.
        * destruct convP; eassumption.
        * destruct convhn; eassumption.
        * destruct convhc; eassumption.
      + eapply TypeRefl.
        now eapply typing_subst1.
    - intros * tyA convA he he'.
      pose proof convA as hA%bn_conv_sound.
      assert [Γ |-[de] A'] by boundary.
      econstructor.
      + boundary.
      + eexists; now eapply wfTermPAbsurd.
      + eexists; now eapply wfTermPAbsurd.
      + eapply neuPAbsurdCongAlg.
        destruct convA; eassumption.
      + now eapply TypeRefl.
  (* Stage OB: stuck equalities. *)
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] A ≅ A'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; tea; bd.
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqCongAlg; tea; first [al_whne | eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eapply neuEqNatLAlg; [eassumption|tea].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|now econstructor|bd].
    + eexists; eapply wfTermEq; [now econstructor|now econstructor|bd].
    + eapply neuEqNatZeroRAlg; eassumption.
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|econstructor; bd|bd].
    + eexists; eapply wfTermEq; [now econstructor|econstructor; bd|bd].
    + eapply neuEqNatSuccRAlg; [tea|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqListLAlg; [now eapply algo_ty_list_inv|eassumption|tea].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqListNilRAlg; [now eapply algo_ty_list_inv|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    match goal with h : [_ |-[al] tCons _ _ _ ≅ tCons _ _ _ : _] |- _ =>
      pose proof (algo_tm_cons_inv _ _ _ _ _ _ _ _ h) as [] end.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqListConsRAlg; [now eapply algo_ty_list_inv|tea|tea|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    match goal with h : [_ |-[al] tSigW _ _ _ ≅ tSigW _ _ _] |- _ =>
      pose proof (algo_ty_sigW_inv _ _ _ _ _ _ h) as [] end.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqSigWLAlg; [tea|tea|eassumption|tea].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    match goal with h : [_ |-[al] tSigW _ _ _ ≅ tSigW _ _ _] |- _ =>
      pose proof (algo_ty_sigW_inv _ _ _ _ _ _ h) as [] end.
    match goal with h : [_ |-[al] tPairW _ _ _ _ _ ≅ tPairW _ _ _ _ _ : _] |- _ =>
      pose proof (algo_tm_pairW_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h) as [] end.
    econstructor.
    + tea.
    + eexists; eapply wfTermEq; [now econstructor|bd|bd].
    + eexists; eapply wfTermEq; [bd| |]; (eapply wfTermConv; [bd|tea]).
    + eapply neuEqSigWRAlg; [tea|tea|tea|tea|eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] A ≅ A'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermEqTy; tea.
    + eexists; eapply wfTermEqTy; bd.
    + eapply neuEqTyLAlg; tea; first [al_whne | eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] B ≅ B'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermEqTy; tea.
    + eexists; eapply wfTermEqTy; bd.
    + eapply neuEqTyRAlg; tea; first [al_whne | eassumption].
    + eapply TypeRefl, wfTypeProp; tea.
  (* Stage OB: stuck casts. *)
  - intros *; intros; bn_sound_all.
    assert [Γ |-[de] A ≅ A'] by (eapply convUniv, conv_neu_sound; tea).
    assert (whne A) by al_whne.
    al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastLAlg; tea; first [al_whne | eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    assert [Γ |-[de] B ≅ B'] by (eapply convUniv, conv_neu_sound; tea).
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastRAlg; tea; first [al_whne | eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastHeadAlg; tea.
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastSigWAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastListAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea; bd.
    + eexists; eapply wfTermCast; [bd|bd|tea|].
      eapply wfTermConv; [bd|tea].
    + eapply neuCastIdAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  (* Stage OB: Cast-Refl on neutrals. *)
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + eexists; eapply wfTermCast; tea.
    + tea.
    + eapply neuCastReflLAlg; [tea|tea|eassumption].
    + now eapply TypeRefl.
  - intros *; intros; bn_sound_all; al_prep.
    econstructor.
    + tea.
    + tea.
    + eexists; eapply wfTermCast; tea.
    + eapply neuCastReflRAlg; [tea|tea|eassumption].
    + eapply TypeTrans; eassumption.
  Qed.

  (** Stage OB: the new reduction properties follow from the declarative ones. *)
  Section RedIntHelpers.
    Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
      `{!PropConstructorsInj de}.

    Lemma bni_red_sound Γ A t u : [Γ |-[bni] t ⤳* u : A] -> [Γ |-[de] t ⤳* u : A].
    Proof.
      intros []; now eapply subject_reduction.
    Qed.

    Lemma bni_redty_sound Γ A B : [Γ |-[bni] A ⤳* B] -> [Γ |-[de] A ⤳* B].
    Proof.
      intros []; now eapply subject_reduction_type.
    Qed.

    Lemma bni_red_of_de Γ A t u : [Γ |-[de] t ⤳* u : A] -> [Γ |-[bni] t ⤳* u : A].
    Proof.
      intros h; econstructor.
      - gen_typing.
      - now eapply boundary_red_tm_l.
      - now eapply redtm_red.
    Qed.
  End RedIntHelpers.

  Ltac bni_prep :=
    repeat match goal with
    | H : [_ |-[bni] _ ⤳* _ : _] |- _ =>
        let h := fresh "hr" in pose proof H as h%bni_red_sound; clear H
    | H : [_ |-[bni] _ ⤳* _] |- _ =>
        let h := fresh "hr" in pose proof H as h%bni_redty_sound; clear H
    end; bn_sound_all.

  #[export, refine] Instance RedTermIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    RedTermProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - intros * ? [].
      econstructor ; tea.
      + now eapply typing_wk.
      + now eapply credalg_wk.
    - intros * []; assumption.
    - now intros * [].
    - intros; constructor.
      + boundary.
      + econstructor ; tea.
        now econstructor.
      + do 2 econstructor.
    - constructor; unfold_bni.
      + boundary.
      + econstructor ; tea.
        econstructor.
        now boundary.
      + econstructor ; [| reflexivity]; econstructor.
    - constructor; unfold_bni.
      + boundary.
      + econstructor ; tea.
        econstructor.
        now boundary.
      + econstructor ; [| reflexivity]; econstructor.
    - intros * [] ?.
      split.
      + boundary.
      + now econstructor.
      + clear -buni_red_tm.
        induction buni_red_tm.
        1: econstructor.
        econstructor.
        1: now econstructor.
        eassumption.
    - intros ? ? ? ? ? ? ? ? ? ? ? [? ? Hr]; econstructor.
      + now eapply boundary_tm_ctx.
      + now constructor.
      + clear - Hr; induction Hr; try constructor.
        econstructor; [|eassumption].
        now constructor.
    - intros ? ? ? ? ? [? ? Hr]; econstructor.
      + now eapply boundary_tm_ctx.
      + now constructor.
      + clear - Hr; induction Hr; try constructor.
        econstructor; [|eassumption].
        now constructor.
    - intros; econstructor; tea.
      1: boundary.
      1: gen_typing.
      econstructor.
      2: reflexivity.
      constructor.
    - intros * [].
      econstructor; tea.
      1: gen_typing.
      clear -buni_red_tm; induction buni_red_tm.
      1: reflexivity.
      econstructor; eauto.
      now constructor.
    - intros; econstructor; tea.
      1: boundary.
      1: gen_typing.
      econstructor.
      2: reflexivity.
      constructor.
    - intros * [].
      econstructor; tea.
      1: gen_typing.
      clear -buni_red_tm; induction buni_red_tm.
      1: reflexivity.
      econstructor; eauto.
      now constructor.
    - intros * ???????? convA convxx convyy ?.
      pose proof convA as ?%bn_conv_sound.
      pose proof convxx as ?%bn_conv_sound.
      pose proof convyy as ?%bn_conv_sound.
      destruct convA, convxx, convyy.
      econstructor; tea.
      2: eapply redalg_one_step; constructor.
      edestruct obs_bd_IdElimRefl as [_ h _]; [..|exact h]; tea.
    - intros * ????? [].
      econstructor; tea.
      2: now eapply redalg_idElim.
      now econstructor.
    - intros * ????? convΣ ?????.
      pose proof convΣ as ?%bn_conv_sound.
      destruct convΣ.
      econstructor; tea.
      2: eapply redalg_one_step; constructor.
      eapply (wfTermProdRec (A := A) (B := B)); tea.
      eapply wfTermConv; [now econstructor| now eapply TypeSym].
    - intros * ??? [] ?.
      econstructor; tea.
      2: now eapply redalg_prodRec.
      now eapply (wfTermProdRec (A := A) (B := B)).
    - intros * ????? convA%bn_conv_sound.
      econstructor.
      + boundary.
      + eapply wfTermListElim; tea.
        eapply wfTermConv; [now econstructor|].
        eapply TypeListCong; now eapply TypeSym.
      + eapply redalg_one_step; constructor.
    - intros * ????? convA%bn_conv_sound ??.
      assert [Γ |-[de] tList A ≅ tList A'] by now eapply TypeListCong.
      econstructor.
      + boundary.
      + eapply wfTermListElim; tea.
        eapply wfTermConv; [|now eapply TypeSym].
        econstructor; tea.
        all: eapply wfTermConv; [eassumption|eassumption].
      + eapply redalg_one_step; constructor.
    - intros * ???? [].
      econstructor; tea.
      1: now eapply wfTermListElim.
      now eapply redalg_listElim.
    - intros * [] [].
      econstructor ; tea.
      econstructor ; tea.
      now eapply algo_conv_sound in bun_conv_ty.
    - intros.
      split.
      + boundary.
      + assumption.
      + reflexivity.
    - red ; intros * [] [].
      econstructor ; tea.
      now etransitivity.
      (* Stage OB: observational equality. *)
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eq (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqUniv (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqProp (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqPrf (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqEmpty (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqId (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqPi (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqSig (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatL (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatZeroR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatSuccR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatZZ (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatZS (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatSZ (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqNatSS (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListL (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListNilR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListConsR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListNN (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListNC (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListCN (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqListCC (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqSigWL (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqSigWR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqSigWPair (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqTyL (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqTyR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_eqTyHead (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castL (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castR (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castNe (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castUniv (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castNat (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castEmpty (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castProp (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castPrf (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castPi (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castSig (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castSigWSubst (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castSigWPair (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castListSubst (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castListNil (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castListCons (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castIdSubst (ta := de)); tea.
    - intros; bni_prep; apply bni_red_of_de; eapply (redtm_castIdRefl (ta := de)); tea.
  Qed.

  #[export, refine] Instance RedTypeIntProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    RedTypeProperties (ta := bni) := {}.
  Proof.
    all: unfold_bni.
    - intros * ? [].
      econstructor ; tea.
      + now eapply typing_wk.
      + now eapply credalg_wk.
    - intros * []; assumption.
    - now intros * [].
    - intros * [].
      split.
      + boundary.
      + now econstructor.
      + eassumption.
    - intros.
      split.
      + boundary.
      + eassumption.
      + reflexivity.
    - red. intros * [] [].
      econstructor ; tea.
      now etransitivity.
  Qed.

  #[export] Instance IntermediateTypingProperties
    `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de} :
    GenericTypingProperties bni _ _ _ _ _ _ _ _ := {}.

End IntermediateTypingProperties.