(** * LogRel.TypingProperties.NormalisationConsequences: direct consequences of normalisation. *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping PropertiesDefinition SubstConsequences NeutralConvProperties TypeInjectivityConsequences DeclarativeProperties NormalisationDefinition.

Import DeclarativeTypingProperties.


Section ConvPosNormalising.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}
    `{!Strengthening de} `{!ConvNeutralConvPos de} `{!DeepNormalisation de}.

  (** Stage OB: tactics for strengthening the observational neutral rules. *)
  Lemma obs_whne_ren_bwd (ρ : nat -> nat) t : whne t⟨ρ⟩ -> whne t.
  Proof. apply whne_ren. Qed.

  Ltac obs_str_push :=
    repeat match goal with
    | eq : ?c = ?t⟨_⟩ |- _ => is_var t; assert_fails (is_var c);
        destruct t ; cbn in eq ; try solve [congruence] ;
        inversion eq ; subst ; clear eq
    end.

  Ltac obs_str_ih HΔ :=
    repeat match goal with
    | ih : forall Δ : context, _ |- _ =>
        let T := fresh "T" in let hne := fresh "hne" in let hT := fresh "hT" in
        edestruct ih as (T & hne & hT); [exact HΔ | reflexivity | reflexivity |]; clear ih
    end.

  Ltac obs_str_close ρ HΔ :=
    cbv delta [conv_neu_ty conv_type conv_term typing wf_type wf_context ConvNeuConv_Decl
      ConvType_Decl ConvTerm_Decl Typing_Decl WfType_Decl WfContext_Decl] beta;
    lazymatch goal with
    | |- whne _ => eapply obs_whne_ren_bwd; eassumption
    | |- isHeadType _ => eapply isHeadType_ren_bwd; eassumption
    | |- head_eqb _ _ = _ =>
        match goal with h : head_eqb _ _ = _ |- _ => rewrite head_eqb_ren in h; exact h end
    | |- ConvTypeDecl _ _ _ => eapply (ty_conv_str (ta := de) ρ HΔ); eassumption
    | |- ConvTermDecl _ _ _ _ => eapply (tm_conv_str (ta := de) ρ HΔ); eassumption
    | |- TypingDecl _ _ _ => eapply (tm_str (ta := de) ρ HΔ); eassumption
    | |- WfTypeDecl _ _ => eapply (ty_str (ta := de) ρ HΔ); eassumption
    | |- DeclNeutralConversion _ _ _ _ =>
        eapply neuConvConv; [eassumption | eapply (ty_conv_str (ta := de) ρ HΔ); eassumption]
    end.

  Ltac obs_str_rule ρ HΔ :=
    first
    [ (eapply neuConvEq; obs_str_close ρ HΔ)
    | (eapply neuConvEqNatL; obs_str_close ρ HΔ)
    | (eapply neuConvEqNatZeroR; obs_str_close ρ HΔ)
    | (eapply neuConvEqNatSuccR; obs_str_close ρ HΔ)
    | (eapply neuConvEqListL; obs_str_close ρ HΔ)
    | (eapply neuConvEqListNilR; obs_str_close ρ HΔ)
    | (eapply neuConvEqListConsR; obs_str_close ρ HΔ)
    | (eapply neuConvEqSigWL; obs_str_close ρ HΔ)
    | (eapply neuConvEqSigWR; obs_str_close ρ HΔ)
    | (eapply neuConvEqTyL; obs_str_close ρ HΔ)
    | (eapply neuConvEqTyR; obs_str_close ρ HΔ)
    | (eapply neuConvCastL; obs_str_close ρ HΔ)
    | (eapply neuConvCastR; obs_str_close ρ HΔ)
    | (eapply neuConvCastHead; obs_str_close ρ HΔ)
    | (eapply neuConvCastSigW; obs_str_close ρ HΔ)
    | (eapply neuConvCastList; obs_str_close ρ HΔ)
    | (eapply neuConvCastId; obs_str_close ρ HΔ)
    | (eapply neuConvCastReflL; obs_str_close ρ HΔ)
    | (eapply neuConvCastReflR; obs_str_close ρ HΔ) ].

  Ltac obs_str_case ρ HΔ :=
    obs_str_push; subst; obs_str_ih HΔ;
    eexists; split;
    [ obs_str_rule ρ HΔ
    | eapply TypeRefl;
      first
      [ (eapply boundary_ty_conv_l; eassumption)
      | (eapply boundary_ty_conv_r; eassumption)
      | (eapply wfTypeProp; eapply boundary_ty_conv_ctx; eassumption)
      | (eapply wfTypeProp; eapply boundary_tm_ctx; eassumption)
      | (eapply wfTypeUniv; eapply boundary_neu_conv_l; eassumption)
      | (eapply wfTypeUniv; eapply boundary_neu_conv_r; eassumption)
      | boundary ] ].

  Lemma ne_conv_str_ex (Γ Δ : context) (A t u : term) (ρ : Γ ≤ Δ) :
    [ |-[ de ] Δ] ->
    [Γ |-[ de ] t⟨ρ⟩ ~ u⟨ρ⟩ : A] ->
    ∑ A', [Δ |-[ de ] t ~ u : A'] × [Γ |- A'⟨ρ⟩ ≅ A].
  Proof.
    intros HΔ Hconv.
    remember t⟨_⟩ as t' in Hconv.
    remember u⟨_⟩ as u' in Hconv.
    induction Hconv in Δ, HΔ, ρ, t, Heqt', u, Hequ' |- * ; refold.
    11-29: obs_str_case ρ HΔ.

    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      eapply section_inj in H0.
      2: now apply section_wk.
      subst.
      eapply in_ctx_str in i as (?&->&?).
      eexists ; split.
      1: constructor ; tea.
      constructor.
      eapply typing_wk ; tea.
      eapply boundary_tm.
      now econstructor.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&(?&?&[red])%red_compl_prod_r) ; tea.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      inversion e ; subst ; clear e.
      eexists ; split.
      + econstructor.
        2: eapply tm_conv_str ; tea ; now econstructor.
        econstructor ; tea.
        eapply subject_reduction_type ; tea.
        boundary.
      + unshelve erewrite subst_ren_wk_up ; [easy|..].
        eapply typing_subst1 ; tea.
        constructor.
        boundary.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&red%red_compl_nat_r) ; tea ; refold.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      clear e.
      eexists ; split.
      1: econstructor.
      + econstructor ; tea.
        eapply subject_reduction_type ; tea.
        boundary.
      + unshelve eapply ty_conv_str.
        2: eapply wk_up.
        2: now rewrite !wk_up_ren_on.
        now repeat constructor.
      + eapply tm_conv_str ; tea.
        now unshelve erewrite subst_ren_wk_up, wk_up_ren_on.
      + eapply tm_conv_str ; tea.
        now unshelve erewrite <- wk_elimSuccHypTy, wk_up_ren_on.
      + unshelve erewrite subst_ren_wk_up, wk_up_ren_on ; [easy|..].
        constructor.
        eapply typing_subst1.
        2: boundary.
        change tNat with (tNat⟨ρ⟩).
        eapply typing_wk.
        1: econstructor ; [|eapply subject_reduction_type ; tea].
        all: boundary.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&red%red_compl_empty_r) ; tea ; refold.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      clear e.
      eexists ; split.
      1: econstructor.
      + unshelve eapply ty_conv_str.
        2: eapply wk_up.
        2: now rewrite !wk_up_ren_on.
        now repeat constructor.
      + econstructor ; tea.
        now eapply subject_reduction_type ; boundary.
      + unshelve erewrite subst_ren_wk_up, wk_up_ren_on ; [easy|..].
        constructor.
        eapply typing_subst1.
        2: boundary.
        change tEmpty with (tEmpty⟨ρ⟩).
        eapply typing_wk.
        1: econstructor ; [|eapply subject_reduction_type ; tea].
        all: boundary.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&(?&?&[red])%red_compl_sig_r) ; tea.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      inversion e ; subst ; clear e.
      eexists ; split ; tea.
      econstructor.
      econstructor ; tea.
      eapply subject_reduction_type ; tea.
      boundary.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&(?&?&[red])%red_compl_sig_r) ; tea.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      inversion e ; subst ; clear e.
      eexists ; split ; tea.
      + econstructor.
        econstructor ; tea.
        eapply subject_reduction_type ; tea.
        boundary.
      + unshelve erewrite subst_ren_wk_up, wk_up_ren_on ; [easy|..].
        eapply typing_subst1 ; tea.
        constructor.
        change (tFst ?g ?t⟨ρ⟩) with ((tFst g t)⟨ρ⟩).
        eapply typing_wk.
        2: boundary.
        econstructor.
        econstructor.
        2: eapply subject_reduction_type ; tea.
        all: boundary.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&(?&?&?&[red])%red_compl_id_r) ; tea ; refold.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      inversion e ; subst ; clear e.
      eexists ; split.
      1: econstructor.
      + now eapply ty_conv_str.
      + now eapply tm_conv_str.
      + unshelve eapply ty_conv_str.
        2: unshelve eapply wk_up.
        2: unshelve eapply wk_up.
        2: eassumption.
        * apply idElimMotiveCtx.
          1: eapply ty_str ; tea ; boundary.
          eapply tm_str ; tea ; boundary.
        * rewrite !wk1_ren_on in c1.
          replace (t3⟨_⟩) with t3⟨upRen_term_term (upRen_term_term ρ)⟩ by now bsimpl.
          replace (u3⟨_⟩) with u3⟨upRen_term_term (upRen_term_term ρ)⟩ by now bsimpl.
          replace ((tId _ _ _)⟨_⟩) with (tId t1⟨ρ⟩⟨↑⟩ t2⟨ρ⟩⟨↑⟩ (tRel 0)) by now bsimpl.
          assumption.
      + eapply tm_conv_str ; tea.
        eapply convtm_meta_conv ; tea ; try reflexivity.
        now bsimpl.
      + now eapply tm_conv_str.
      + econstructor ; tea.
        etransitivity.
        1: now eapply subject_reduction_type ; boundary.
        constructor.
        2-3: eapply tm_conv_str ; tea ; now econstructor.
        now eapply ty_conv_str.
      + evar (t : term).
        replace (t3[_]⟨ρ⟩) with t.
        1: unfold t ; constructor.
        2: subst t ; now bsimpl.
        eapply typing_subst2 ; tea ; try solve [boundary].
        eapply typing_meta_conv.
        2: shelve.
        econstructor.
        eapply typing_wk ; boundary.
        Unshelve.
        1: etransitivity.
        1: now eapply typing_wk ; [..|boundary] ; eapply subject_reduction_type ; tea ; boundary.
        1: econstructor ; tea.
        1-2: now econstructor.
        substify.
        now bsimpl.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&(A1&B1&[red hA1 hB1])%red_compl_sigW_r) ; tea.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      inversion e ; subst ; clear e.
      assert [|- Γ] by boundary.
      assert [|- Γ,, A,, B] by boundary.
      assert [|- Γ,, A] by boundary.
      assert [Γ |- A] by boundary.
      assert [Γ,, A |- B] by boundary.
      assert (hT1 : [Γ |- T'1⟨ρ⟩]) by boundary.
      assert [|- Γ,, T'1⟨ρ⟩] by now constructor.
      assert (hT2 : [Γ,, T'1⟨ρ⟩ |- T'2⟨upRen_term_term ρ⟩]) by boundary.
      assert [|- Γ,, T'1⟨ρ⟩,, T'2⟨upRen_term_term ρ⟩] by now constructor.
      assert (hΣ : [Γ |- tSigW g T'1⟨ρ⟩ T'2⟨upRen_term_term ρ⟩ ≅ tSigW g A B]) by now constructor.
      assert (hTΔ : [Δ |- T ≅ tSigW g T'1 T'2])
        by (eapply subject_reduction_type; tea; boundary).
      assert (hΣΔ : [Δ |- tSigW g T'1 T'2]) by boundary.
      assert (hT1Δ : [Δ |- T'1]) by now eapply ty_str.
      assert [|- Δ,, T'1] by now constructor.
      assert (hT2Δ : [Δ,, T'1 |- T'2]).
      1:{ eapply (ty_str (wk_up T'1 ρ)); tea.
          }
      assert [|- Δ,, T'1,, T'2] by now constructor.
      assert [|- Δ,, tSigW g T'1 T'2] by now constructor.
      assert (hCΣ : [Γ,, tSigW g A B |- t1⟨upRen_term_term ρ⟩]) by boundary.
      eexists (t1[t2..]) ; split.
      + eapply neuConvProdRec.
        * eapply (ty_conv_str (wk_up (tSigW g T'1 T'2) ρ)); tea.
          rewrite !wk_up_ren_on.
          eapply stability1; [..|exact c]; tea.
        * eapply neuConvConv; tea.
        * eapply (tm_conv_str (wk_up T'2 (wk_up T'1 ρ))); tea.
          replace (t3⟨wk_up T'2 (wk_up T'1 ρ)⟩) with (t3⟨upRen_term_term (upRen_term_term ρ)⟩) by now bsimpl.
          replace (u3⟨wk_up T'2 (wk_up T'1 ρ)⟩) with (u3⟨upRen_term_term (upRen_term_term ρ)⟩) by now bsimpl.
          replace ((prodRecMotive g T'1 T'2 t1)⟨wk_up T'2 (wk_up T'1 ρ)⟩)
            with (prodRecMotive g T'1⟨ρ⟩ T'2⟨upRen_term_term ρ⟩ t1⟨upRen_term_term ρ⟩)
            by (unfold prodRecMotive, pairWVars; now bsimpl).
          replace (T'2⟨wk_up T'1 ρ⟩) with (T'2⟨upRen_term_term ρ⟩) by now bsimpl.
          eapply TermConv; refold.
          1: eapply stability; [exact c0|].
          1: econstructor; [econstructor; [now eapply ctx_refl| exact hA1]| exact hB1].
          eapply TypeSym, prodRecMotive_conv_annot; tea.
          eapply TypeRefl; eapply stability1; [..|exact hCΣ]; tea.
          all: now constructor.
      + replace (t1[t2..]⟨ρ⟩) with (t1⟨upRen_term_term ρ⟩[(t2⟨ρ⟩)..]) by now bsimpl.
        eapply TypeRefl; eapply typing_subst1; [now eapply boundary_neu_conv_l| exact hCΣ].
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      edestruct IHHconv as (T&Hne&(A1&[red hA1])%red_compl_list_r) ; tea.
      1-2: reflexivity.
      eapply redty_sound, credalg_str in red as (T'&e&?).
      destruct T' ; cbn in * ; try solve [congruence].
      inversion e ; subst ; clear e.
      assert [Γ |- t1⟨ρ⟩] by boundary.
      assert (hT1Δ : [Δ |- t1]) by now eapply ty_str.
      assert [|- Δ,, tList t1] by (constructor; tea; now constructor).
      eexists ; split.
      1: eapply neuConvListElim.
      + now eapply ty_conv_str.
      + unshelve eapply ty_conv_str.
        2: eapply wk_up.
        2: now rewrite !wk_up_ren_on.
        assumption.
      + eapply tm_conv_str ; tea.
        now unshelve erewrite subst_ren_wk_up, wk_up_ren_on.
      + eapply tm_conv_str ; tea.
        now unshelve erewrite wk_elimConsHypTy, wk_up_ren_on.
      + eapply neuConvConv; [exact Hne|].
        eapply TypeTrans.
        1: eapply subject_reduction_type; tea; boundary.
        eapply TypeListCong.
        now eapply ty_conv_str.
      + unshelve erewrite subst_ren_wk_up, wk_up_ren_on ; [easy|..].
        constructor.
        eapply typing_subst1.
        1: now eapply boundary_neu_conv_l.
        boundary.
    - destruct t ; cbn in * ; try solve [congruence].
      destruct u ; cbn in * ; try solve [congruence].
      inversion Heqt' ; subst ; clear Heqt'.
      inversion Hequ' ; subst ; clear Hequ'.
      eexists ; split.
      1: eapply neuConvPAbsurd.
      + now eapply ty_str.
      + now eapply ty_conv_str.
      + now eapply tm_str.
      + now eapply tm_str.
      + now constructor.
    - edestruct IHHconv as (?&[]); tea.
      eexists ; split ; tea.
      now etransitivity.
  Qed.

  Corollary ne_conv_str (Γ Δ : context) (A t u : term) (ρ : Γ ≤ Δ) :
    [ |-[ de ] Δ] ->
    [Γ |-[ de ] t⟨ρ⟩ ~ u⟨ρ⟩ : A⟨ρ⟩] ->
    [Δ |-[ de ] t ~ u : A].
  Proof.
    intros ? (?&[])%ne_conv_str_ex ; tea.
    econstructor ; tea.
    now eapply ty_conv_str.
  Qed.

End ConvPosNormalising.

#[refine]Instance NormDeepNorm `{ta : tag} `{DeepNormalisation ta} : Normalisation ta := {}.
Proof.
  - intros * [* ?? ?%dnf_whnf]%tm_dnorm.
    now econstructor.
  - intros * [* ? ?%dnf_whnf]%ty_dnorm.
    econstructor ; gen_typing.
Qed.

(** ** Well-foundedness of reduction *)

Theorem typing_acc_cored Γ t `{!Normalisation de} :
  well_formed Γ t ->
  Acc cored t.
Proof.
  intros [[] Hty] ; cbn in Hty.
  all: first [
    apply ty_norm in Hty as [wh red] |
    apply tm_norm in Hty as [wh red]].
  all: induction red.
  - econstructor.
    intros t' [red].
    exfalso.
    eapply whnf_nored ; tea.
  - econstructor.
    intros t'' [red'].
    eapply ored_det in red' as <-; [|exact o].
    apply IHred; tea.
  - econstructor.
    intros t' [red].
    exfalso.
    now eapply whnf_nored.
  - econstructor.
    intros t'' [red'].
    eapply ored_det in red' as <-; [|exact o].
    apply IHred; tea.
Qed.

(** ** Consistency *)
(** There are no closed proofs of false, i.e. no closed inhabitants of the empty type.*)

Section Consistency.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!Normalisation de}
    `{!PropConsistency de}.


  (** Stage OB: [tEqTy] between type formers with different heads computes to [pFalse], so a
      closed proof of it would be a closed proof of [pFalse]. *)
  Lemma obs_eqTyRed_false A B : isHeadType A -> isHeadType B -> head_eqb A B = false ->
    eqTyRed A B = pFalse.
  Proof.
    intros hA hB hn; destruct hA, hB; cbn in *; try discriminate; try reflexivity.
    all: now rewrite hn.
  Qed.

  Lemma obs_no_closed_eqTy_head {A B e} : isHeadType A -> isHeadType B -> head_eqb A B = false ->
    [ε |-[de] A] -> [ε |-[de] B] -> [ε |-[de] e : tPrf (tEqTy A B)] -> False.
  Proof.
    intros hA hB hn wA wB he.
    eapply (prop_consistency (e := e)).
    eapply wfTermConv; [exact he|].
    eapply TypePrfCong.
    rewrite <- (obs_eqTyRed_false A B hA hB hn).
    now eapply TermEqTyRed.
  Qed.

  Ltac obs_nn_case :=
    let h := fresh "h" in
    intros h; eapply termGen' in h as [? [h ?]]; cbn in h; prod_hyp_splitter; subst;
    first
    [ match goal with ih : forall _ : term, [ε |-[de] ?t : _] -> False, ht : [ε |-[de] ?t : _] |- _ =>
        exact (ih _ ht) end
    | match goal with ih : forall _ : term, [ε |-[de] ?t : _] -> False, ht : [ε |-[de] ?t],
        w : whne ?t |- _ => exact (ih _ (neutral_ty_inv _ _ ht w)) end
    | match goal with hA : isHeadType ?A, hB : isHeadType ?B, hn : head_eqb ?A ?B = false |- _ =>
        eapply (obs_no_closed_eqTy_head hA hB hn); eassumption end ].

  Lemma no_neutral_empty_ctx {A t} : whne t -> [ε |-[de] t : A] -> False.
  Proof.
    intros wh; induction wh in A |- *.
    11-28: obs_nn_case.
    - intros [? [[? [?? h]]]]%termGen'; inversion h.
    - intros [? [[? [? []]]]]%termGen'; eauto.
    - intros [? [[? []]]]%termGen'; eauto.
    - intros [? [[? []]]]%termGen'; eauto.
    - intros [? [[? [? []]]]]%termGen'; eauto.
    - intros [? [[? [? []]]]]%termGen'; eauto.
    - intros [? [[?]]]%termGen'; eauto.
    - intros [? [[? [? [? ? ? ? ht ?]]] ?]]%termGen'; eauto.
    - intros [? [[? ? ? ? ? hl] ?]]%termGen'; eauto.
    - intros [? [[? ? he] ?]]%termGen'; now eapply prop_consistency.
  Qed.

  Lemma wty_norm {Γ t A} : [Γ |- t : A] ->
    ∑ wh, [× whnf wh, [Γ |- t ⤳* wh : A]& [Γ |- wh : A]].
  Proof.
    intros wtyt.
    pose proof (tm_norm wtyt) as [wh red].
    pose proof (h := subject_reduction _ _ _ _ wtyt red).
    assert [Γ |- wh : A] by (destruct h; boundary).
    now eexists.
  Qed.

  Lemma consistency {t} : [ε |- t : tEmpty] -> False.
  Proof.
    intros [wh []]%wty_norm; refold.
    eapply no_neutral_empty_ctx; tea.
    eapply empty_isEmpty; tea.
  Qed.

End Consistency.


(** ** Canonicity *)
(** Every closed natural number is convertible to a numeral. Note that we really need
  deep normalisation here, with only wh normalisation we would only get that a closed natural
  number is convertible to 0 or a successor, but would have no control over the argument of the latter. *)
Section Canonicity.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}
    `{!DeepNormalisation de} `{!PropConsistency de}.

  Let Pnorm Γ A t := (Γ = ε) -> A = tNat -> [ε |- t : tNat] ->
    ∑ n : nat, [ε |- t ≅ Nat.iter n tSucc tZero : tNat].
  Let Pnf Γ A t := (Γ = ε) -> A = tNat -> [ε |- t : tNat] ->
    ∑ n : nat, [ε |- t ≅ Nat.iter n tSucc tZero : tNat].
  Let Pneu (Γ : context) (A t : term) := True.
  Let Pty (Γ : context) (A : term) := True.

  Lemma nat_canonicity {t} : [ε |- t : tNat] ->
    ∑ n : nat, [ε |- t ≅ Nat.iter n tSucc tZero : tNat].
  Proof.
    intros [Hty Hnorm%tm_dnorm]%dup.
      epose proof (DeepNormInduction Pnorm Pnf Pneu Pneu Pty Pty) as
      [Hconcl _] ; cycle -1.
    1:{
      unfold Pnorm in Hconcl.
      eapply Hconcl.
      all: eauto.
    }
    all: clear Hty Hnorm ; unfold Pnorm, Pnf, Pneu, Pty ; cbn ; try solve [constructor].
    all: try solve [congruence].
    - intros * Hred Hred' _ IH -> -> Hty.
      eapply red_whnf in Hred ; subst ; [..|gen_typing].
      eapply subject_reduction in Hred' ; tea.
      edestruct IH ; eauto.
      1: boundary.
      eexists ; etransitivity ; tea.
      now eapply RedConvTeC.
    - intros.
      exists 0 ; cbn.
      now constructor.
    - intros * _ IH -> _ (?&[->]&?)%termGen'.
      destruct IH ; eauto.
      eexists (S _) ; cbn.
      now constructor.
    - intros * ? Hne ** ; subst.
      exfalso.
      eapply no_neutral_empty_ctx ; tea.
      now eapply dnf_whnf in Hne.
  Qed.

End Canonicity.