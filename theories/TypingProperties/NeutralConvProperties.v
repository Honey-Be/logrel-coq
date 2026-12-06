(** * LogRel.NeutralConvProperties: properties of declarative neutral conversion, using type constructor injectivity. *)
From Stdlib Require Import CRelationClasses.
From Equations Require Import Equations.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences TypeInjectivityConsequences.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

(** ** Properties of neutral conversion *)

(** Note that some of these properties require injectivity of type constructors, which
explain *)

Section NeuConvProperties.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  (** Weakening of single judgments, to close the premises of the stage OB rules after [cbn]. *)
  Lemma obs_wk_ty {Γ Δ} (ρ : Δ ≤ Γ) {A} : [|- Δ] -> [Γ |- A] -> [Δ |- A⟨ρ⟩].
  Proof. intros; now eapply typing_wk. Qed.
  Lemma obs_wk_tm {Γ Δ} (ρ : Δ ≤ Γ) {A t} : [|- Δ] -> [Γ |- t : A] -> [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
  Proof. intros; now eapply typing_wk. Qed.
  Lemma obs_wk_convty {Γ Δ} (ρ : Δ ≤ Γ) {A B} : [|- Δ] -> [Γ |- A ≅ B] -> [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
  Proof. intros; now eapply typing_wk. Qed.
  Lemma obs_wk_convtm {Γ Δ} (ρ : Δ ≤ Γ) {A t u} : [|- Δ] -> [Γ |- t ≅ u : A] ->
    [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].
  Proof. intros; now eapply typing_wk. Qed.

  Ltac obs_wk_whne ρ :=
    repeat match goal with
    | w : whne ?t |- _ =>
      let w' := fresh "w" in
      pose proof (whne_ren_wl ρ t w) as w'; cbn in w'; revert w'; clear w
    end; intros.

  Ltac obs_wk_close ρ HΔ :=
    first
    [ assumption
    | (apply isHeadType_ren_fwd; assumption)
    | (rewrite head_eqb_ren; assumption)
    | match goal with h : _ |- _ => exact (obs_wk_convtm ρ HΔ h) end
    | match goal with h : _ |- _ => exact (obs_wk_convty ρ HΔ h) end
    | match goal with h : _ |- _ => exact (obs_wk_tm ρ HΔ h) end
    | match goal with h : _ |- _ => exact (obs_wk_ty ρ HΔ h) end ].

  Ltac obs_wk_case ρ HΔ :=
    cbn; obs_wk_whne ρ;
    first
    [ (eapply neuConvEq; obs_wk_close ρ HΔ)
    | (eapply neuConvEqNatL; obs_wk_close ρ HΔ)
    | (eapply neuConvEqNatZeroR; obs_wk_close ρ HΔ)
    | (eapply neuConvEqNatSuccR; obs_wk_close ρ HΔ)
    | (eapply neuConvEqListL; obs_wk_close ρ HΔ)
    | (eapply neuConvEqListNilR; obs_wk_close ρ HΔ)
    | (eapply neuConvEqListConsR; obs_wk_close ρ HΔ)
    | (eapply neuConvEqSigWL; obs_wk_close ρ HΔ)
    | (eapply neuConvEqSigWR; obs_wk_close ρ HΔ)
    | (eapply neuConvEqTyL; obs_wk_close ρ HΔ)
    | (eapply neuConvEqTyR; obs_wk_close ρ HΔ)
    | (eapply neuConvCastL; obs_wk_close ρ HΔ)
    | (eapply neuConvCastR; obs_wk_close ρ HΔ)
    | (eapply neuConvCastHead; obs_wk_close ρ HΔ)
    | (eapply neuConvCastSigW; obs_wk_close ρ HΔ)
    | (eapply neuConvCastList; obs_wk_close ρ HΔ)
    | (eapply neuConvCastId; obs_wk_close ρ HΔ)
    | (eapply neuConvCastReflL; obs_wk_close ρ HΔ)
    | (eapply neuConvCastReflR; obs_wk_close ρ HΔ) ].

  Lemma conv_neu_wk Γ Δ (ρ : Δ ≤ Γ) A m n :
    [|- Δ] ->
    [Γ |- m ~ n : A] ->
    [Δ |- m⟨ρ⟩ ~ n⟨ρ⟩ : A⟨ρ⟩].
  Proof.
    intros HΔ.
    induction 1 ; eauto.
    all: try solve [obs_wk_case ρ HΔ].
    - econstructor ; eauto.
      now eapply in_ctx_wk.
    - cbn in * ; eapply convne_meta_conv.
      3: reflexivity.
      1: econstructor ; eauto.
      2: now bsimpl.
      now eapply typing_wk.

    - erewrite (subst_ren_wk_up (A := tNat)).
      econstructor ; eauto.
      + erewrite <- !(wk_up_ren_on _ _ _ tNat).
        eapply typing_wk ; eauto.
        econstructor ; cbn ; eauto.
        now econstructor.
      + eapply convtm_meta_conv.
        1: eapply typing_wk ; eauto.
        all: now bsimpl.
      + eapply convtm_meta_conv.
        1: eapply typing_wk ; eauto.
        all: unfold elimSuccHypTy ; now bsimpl.

    - erewrite subst_ren_wk_up.
      econstructor ; eauto.
      erewrite <- !(wk_up_ren_on _ _ _ tEmpty).
      eapply typing_wk ; eauto.
      econstructor ; cbn ; eauto.
      now econstructor.

    - now econstructor.

    - cbn in * ; eapply convne_meta_conv.
      1: now econstructor.
      all: now bsimpl.

    - rewrite <- ! wk_idElim.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eapply typing_wk ; boundary).
      cbn in * ; eapply convne_meta_conv.
      1: econstructor ; eauto.
      all: try solve [now eapply typing_wk].
      + rewrite 2!(wk_up_wk1 ρ).
        eapply typing_wk ; eauto.
        change (up_ren ρ) with (wk_up A ρ :> nat -> nat).
        econstructor ; tea ; econstructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eapply typing_wk ; boundary.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; now eapply typing_wk ; boundary.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + eapply convtm_meta_conv.
        1: now eapply typing_wk.
        2: reflexivity.
        now bsimpl.
      + now bsimpl.
      + now bsimpl.

    - assert [|- Γ,, A,, B] by boundary.
      assert [Γ,, A |- B] by boundary.
      assert [|- Γ,, A] by boundary.
      assert [Γ |- A] by boundary.
      assert [Γ |- tSigW gr A B] by now constructor.
      assert [|- Δ,, A⟨ρ⟩] by (constructor; tea; now eapply typing_wk).
      assert [|- Δ,, A⟨ρ⟩,, B⟨wk_up A ρ⟩] by (constructor; tea; now eapply typing_wk).
      assert [|- Δ,, (tSigW gr A B)⟨ρ⟩] by (constructor; tea; now eapply typing_wk).
      cbn in *; eapply convne_meta_conv.
      1: eapply neuConvProdRec; [| exact IHDeclNeutralConversion |].
      + rewrite <- (wk_up_ren_on _ _ ρ (tSigW gr A B) C).
        change (tSigW gr A⟨ρ⟩ B⟨upRen_term_term ρ⟩) with (tSigW gr A B)⟨ρ⟩.
        eapply typing_wk; tea.
      + rewrite <- prodRecMotive_ren.
        change (upRen_term_term (upRen_term_term ρ)) with (wk_up B (wk_up A ρ) :> nat -> nat).
        change (upRen_term_term ρ) with (wk_up A ρ :> nat -> nat).
        eapply typing_wk; tea.
      + now bsimpl.
      + cbn; f_equal; now bsimpl.

    - assert [Γ |- A] by boundary.
      assert [|- Δ,, (tList A)⟨ρ⟩] by (constructor; tea; constructor; now eapply typing_wk).
      cbn in *; eapply convne_meta_conv.
      1: eapply neuConvListElim; [| | | | exact IHDeclNeutralConversion].
      + now eapply typing_wk.
      + rewrite <- (wk_up_ren_on _ _ ρ (tList A) P).
        eapply typing_wk; tea.
      + eapply convtm_meta_conv.
        1: now eapply typing_wk.
        2: reflexivity.
        now bsimpl.
      + eapply convtm_meta_conv.
        1: now eapply typing_wk.
        2: reflexivity.
        now rewrite wk_elimConsHypTy.
      + now bsimpl.
      + cbn; f_equal; now bsimpl.

    - cbn in *; econstructor.
      + now eapply typing_wk.
      + now eapply typing_wk.
      + eapply typing_meta_conv; [now eapply typing_wk|exact (f_equal tPrf (wk_pFalse ρ))].
      + eapply typing_meta_conv; [now eapply typing_wk|exact (f_equal tPrf (wk_pFalse ρ))].

    - econstructor ; eauto.
      now eapply typing_wk.

  Qed.

  (** Boundaries of hypotheses, whether they are stated with the generic notations or with the
      declarative inductive types. *)
  Ltac obs_bd :=
    first
    [ assumption
    | (eapply boundary_ty_conv_l; eassumption)
    | (eapply boundary_ty_conv_r; eassumption)
    | (eapply boundary_tm_conv_ty; eassumption)
    | (eapply boundary_tm; eassumption)
    | (eapply boundary_tm_conv_l; eassumption)
    | (eapply boundary_tm_conv_r; eassumption)
    | (eapply wfTypeUniv; eapply boundary_tm_conv_l; eassumption)
    | (eapply wfTypeUniv; eapply boundary_tm_conv_r; eassumption)
    | (eapply boundary_tm_conv_ctx; eassumption)
    | (eapply boundary_ty_conv_ctx; eassumption)
    | (eapply boundary_tm_ctx; eassumption)
    | (eapply boundary_ty_ctx; eassumption)
    | boundary
    | (econstructor; boundary) ].

  Ltac obs_sound_close :=
    first
    [ assumption
    | (eapply convUniv; assumption)
    | (eapply TypeRefl; obs_bd)
    | (eapply TermRefl; obs_bd)
    | (eapply TermSuccCong; assumption)
    | (eapply TermSym; eassumption)
    | obs_bd ].

  Ltac obs_sound_case :=
    first
    [ (eapply TermEqCong; obs_sound_close)
    | (eapply TermEqTyCong; obs_sound_close)
    | (eapply TermCastCong; obs_sound_close)
    | (eapply TermTrans; [eapply TermCastRefl; obs_sound_close | eapply TermConv; obs_sound_close])
    | (eapply TermSym, TermTrans; [eapply TermCastRefl; obs_sound_close | eapply TermConv; obs_sound_close]) ].

  Lemma conv_neu_sound Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- m ≅ n : A].
  Proof.
    induction 1.
    all: try solve [obs_sound_case].
    all: econstructor ; eauto.
    - now econstructor.
    - boundary.
    - boundary.
    - assert [|- Γ,, A,, B] by boundary.
      assert [|- Γ,, A] by boundary.
      boundary.
    - assert [|- Γ,, A,, B] by boundary.
      boundary.
    - boundary.
  Qed.

  Lemma boundary_neu_conv_l Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- m : A].
  Proof.
    intros ?%conv_neu_sound.
    boundary.
  Qed.

  Lemma boundary_neu_conv_r Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- n : A].
  Proof.
    intros ?%conv_neu_sound.
    boundary.
  Qed.

  Lemma boundary_neu_conv_ty Γ A m n :
  [Γ |- m ~ n : A] ->
  [Γ |- A].
  Proof.
    intros ?%conv_neu_sound.
    boundary.
  Qed.

  Ltac obs_bdn :=
    first
    [ obs_bd
    | (eapply wfTypeUniv; eapply boundary_neu_conv_l; eassumption)
    | (eapply wfTypeUniv; eapply boundary_neu_conv_r; eassumption)
    | (eapply boundary_neu_conv_ty; eassumption)
    | (eapply boundary_tm_ctx, boundary_neu_conv_l; eassumption)
    | (eapply wfTypeProp; obs_bd) ].

  Ltac obs_whne_close := first [assumption | apply PeanoNat.Nat.eqb_refl].
  Ltac obs_whne :=
    first
    [ assumption
    | (apply whne_tEq; obs_whne_close)
    | (apply whne_tEqNatL; obs_whne_close)
    | (apply whne_tEqNatZeroR; obs_whne_close)
    | (apply whne_tEqNatSuccR; obs_whne_close)
    | (apply whne_tEqListL; obs_whne_close)
    | (apply whne_tEqListNilR; obs_whne_close)
    | (apply whne_tEqListConsR; obs_whne_close)
    | (apply whne_tEqSigWL; obs_whne_close)
    | (apply whne_tEqSigWR; obs_whne_close)
    | (apply whne_tEqTyL; obs_whne_close)
    | (apply whne_tEqTyR; obs_whne_close)
    | (apply whne_tCastLH; obs_whne_close)
    | (apply whne_tCastLN; obs_whne_close)
    | (apply whne_tCastR; obs_whne_close)
    | (apply whne_tCastHead; obs_whne_close)
    | (apply whne_tCastSigW; obs_whne_close)
    | (apply whne_tCastList; obs_whne_close)
    | (apply whne_tCastId; obs_whne_close)
    | (econstructor; obs_whne_close) ].

  Lemma conv_neu_ne Γ A m n :
    [Γ |- m ~ n : A] ->
    whne m × whne n.
  Proof.
    induction 1.
    all: repeat match goal with H : _ × _ |- _ => destruct H end.
    all: split; obs_whne.
  Qed.

  (** Stage OB: the premises of the rules for stuck equalities and casts, one constructor per
      rule, so that generation can name them without the conversion rule. *)
  Inductive EqNeuData (Γ : context) : term -> term -> term -> term -> term -> term -> Type :=
  | eqnd_ty {A A' a a' b b'} :
      [Γ |- A ~ A' : U] -> [Γ |- a ≅ a' : A] -> [Γ |- b ≅ b' : A] -> EqNeuData Γ A a b A' a' b'
  | eqnd_natL {a a' b b'} :
      [Γ |- a ~ a' : tNat] -> [Γ |- b ≅ b' : tNat] -> EqNeuData Γ tNat a b tNat a' b'
  | eqnd_natZeroR {b b'} :
      [Γ |- b ~ b' : tNat] -> EqNeuData Γ tNat tZero b tNat tZero b'
  | eqnd_natSuccR {m m' b b'} :
      [Γ |- m ≅ m' : tNat] -> [Γ |- b ~ b' : tNat] ->
      EqNeuData Γ tNat (tSucc m) b tNat (tSucc m') b'
  | eqnd_listL {A A' a a' b b'} :
      [Γ |- tList A ≅ tList A'] -> [Γ |- a ~ a' : tList A] -> [Γ |- b ≅ b' : tList A] ->
      EqNeuData Γ (tList A) a b (tList A') a' b'
  | eqnd_listNilR {A A' A0 A0' b b'} :
      [Γ |- tList A ≅ tList A'] -> [Γ |- tNil A0 ≅ tNil A0' : tList A] -> [Γ |- b ~ b' : tList A] ->
      EqNeuData Γ (tList A) (tNil A0) b (tList A') (tNil A0') b'
  | eqnd_listConsR {A A' A0 A0' h h' t t' b b'} :
      [Γ |- tList A ≅ tList A'] -> [Γ |- tCons A0 h t ≅ tCons A0' h' t' : tList A] ->
      [Γ |- b ~ b' : tList A] ->
      EqNeuData Γ (tList A) (tCons A0 h t) b (tList A') (tCons A0' h' t') b'
  | eqnd_sigWL {gr A A' B B' a a' b b'} :
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] -> [Γ |- a ~ a' : tSigW gr A B] ->
      [Γ |- b ≅ b' : tSigW gr A B] ->
      EqNeuData Γ (tSigW gr A B) a b (tSigW gr A' B') a' b'
  | eqnd_sigWR {gr A A' B B' g0 g0' A0 A0' B0 B0' a1 a1' a2 a2' b b'} :
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- tPairW g0 A0 B0 a1 a2 ≅ tPairW g0' A0' B0' a1' a2' : tSigW gr A B] ->
      [Γ |- b ~ b' : tSigW gr A B] ->
      EqNeuData Γ (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b
        (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b'.

  Inductive EqTyNeuData (Γ : context) : term -> term -> term -> term -> Type :=
  | eqtynd_L {A A' B B'} :
      [Γ |- A ~ A' : U] -> [Γ |- B ≅ B'] -> EqTyNeuData Γ A B A' B'
  | eqtynd_R {A A' B B'} :
      isHeadType A -> isHeadType A' -> [Γ |- A ≅ A'] -> [Γ |- B ~ B' : U] ->
      EqTyNeuData Γ A B A' B'.

  Inductive CastNeuData (Γ : context) :
    term -> term -> term -> term -> term -> term -> term -> term -> Type :=
  | castnd_L {A A' B B' e e' t t'} :
      whne (tCast A B e t) -> whne (tCast A' B' e' t') ->
      [Γ |- A ~ A' : U] -> [Γ |- B ≅ B'] ->
      [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ~ t' : A] -> CastNeuData Γ A B e t A' B' e' t'
  | castnd_R {A A' B B' e e' t t'} :
      isHeadType A -> isHeadType A' -> [Γ |- A ≅ A'] -> [Γ |- B ~ B' : U] ->
      [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ≅ t' : A] -> CastNeuData Γ A B e t A' B' e' t'
  | castnd_head {A A' B B' e e' t t'} :
      isHeadType A -> isHeadType B -> head_eqb A B = false ->
      isHeadType A' -> isHeadType B' -> head_eqb A' B' = false ->
      [Γ |- A ≅ A'] -> [Γ |- B ≅ B'] ->
      [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ≅ t' : A] -> CastNeuData Γ A B e t A' B' e' t'
  | castnd_sigW {gr A A' B B' C C' D D' e e' t t'} :
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] -> [Γ |- tSigW gr C D ≅ tSigW gr C' D'] ->
      [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr C D))] ->
      [Γ |- e' : tPrf (tEqTy (tSigW gr A' B') (tSigW gr C' D'))] ->
      [Γ |- t ~ t' : tSigW gr A B] ->
      CastNeuData Γ (tSigW gr A B) (tSigW gr C D) e t (tSigW gr A' B') (tSigW gr C' D') e' t'
  | castnd_list {A A' C C' e e' t t'} :
      [Γ |- tList A ≅ tList A'] -> [Γ |- tList C ≅ tList C'] ->
      [Γ |- e : tPrf (tEqTy (tList A) (tList C))] ->
      [Γ |- e' : tPrf (tEqTy (tList A') (tList C'))] ->
      [Γ |- t ~ t' : tList A] ->
      CastNeuData Γ (tList A) (tList C) e t (tList A') (tList C') e' t'
  | castnd_id {A A' x x' y y' C C' u u' v v' e e' t t'} :
      [Γ |- tId A x y ≅ tId A' x' y'] -> [Γ |- tId C u v ≅ tId C' u' v'] ->
      [Γ |- e : tPrf (tEqTy (tId A x y) (tId C u v))] ->
      [Γ |- e' : tPrf (tEqTy (tId A' x' y') (tId C' u' v'))] ->
      [Γ |- t ~ t' : tId A x y] ->
      CastNeuData Γ (tId A x y) (tId C u v) e t (tId A' x' y') (tId C' u' v') e' t'.

  Definition neuGenStruct (Γ : context) (T t t' : term) : Type :=
    match t with
      | tRel n => ∑ decl, [× t' = tRel n, [|- Γ], in_ctx Γ n decl & [Γ |- decl ≅ T]]
      | tApp gr f a => ∑ A B f' a',
          [× t' = tApp gr f' a', [Γ |- f ~ f' : tProd gr A B], [Γ |- a ≅ a' : A] & [Γ |- B[a..] ≅ T]]
      | tNatElim gp gq P hz hs n => ∑ P' hz' hs' n',
        [× t' = tNatElim gp gq P' hz' hs' n',
          [Γ,, tNat |- P ≅ P'], [Γ |- hz ≅ hz' : P[tZero..]], [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P],
          [Γ |- n ~ n' : tNat] & [Γ |- P[n..] ≅ T]]
      | tEmptyElim P e => ∑ P' e',
        [× t' = tEmptyElim P' e', [Γ,, tEmpty |- P ≅ P'], [Γ |- e ~ e' : tEmpty] & [Γ |- P[e..] ≅ T]]
      | tFst gr p => ∑ A B p', [× t' = tFst gr p', [Γ |- p ~ p' : tSig gr A B] & [Γ |- A ≅ T]]
      | tSnd gr p => ∑ A B p', [× t' = tSnd gr p', [Γ |- p ~ p' : tSig gr A B] & [Γ |- B[(tFst gr p)..] ≅ T ]]
      | tIdElim A x P hr y e => ∑ A' x' P' hr' y' e',
        [× t' = tIdElim A' x' P' hr' y' e',
          [Γ |- A ≅ A'], [Γ |- x ≅ x' : A], [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'],
          [Γ |- hr ≅ hr' : P[(reflAt A x) .: x..]], [Γ |- y ≅ y' : A], [Γ |- e ~ e' : tId A x y]
          & [Γ |- P[e .: y..] ≅ T]]
      | tProdRec r gr C n u => ∑ A B C' n' u',
        [× t' = tProdRec r gr C' n' u',
          [Γ,, tSigW gr A B |- C ≅ C'], [Γ |- n ~ n' : tSigW gr A B],
          [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] & [Γ |- C[n..] ≅ T]]
      | tListElim gp gq gr A P hn hc n => ∑ A' P' hn' hc' n',
        [× t' = tListElim gp gq gr A' P' hn' hc' n',
          [Γ |- A ≅ A'], [Γ,, tList A |- P ≅ P'], [Γ |- hn ≅ hn' : P[(tNil A)..]],
          [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P],
          [Γ |- n ~ n' : tList A] & [Γ |- P[n..] ≅ T]]
      | tPAbsurd A e => ∑ A' e',
        [× t' = tPAbsurd A' e', [Γ |- A ≅ A'], [Γ |- e : tPrf pFalse], [Γ |- e' : tPrf pFalse]
          & [Γ |- A ≅ T]]
      | tEq A a b => ∑ A' a' b', [× t' = tEq A' a' b', EqNeuData Γ A a b A' a' b' & [Γ |- tProp ≅ T]]
      | tEqTy A B => ∑ A' B', [× t' = tEqTy A' B', EqTyNeuData Γ A B A' B' & [Γ |- tProp ≅ T]]
      | tCast A B e u =>
        (∑ A' B' e' u', [× t' = tCast A' B' e' u', CastNeuData Γ A B e u A' B' e' u' & [Γ |- B ≅ T]]) +
        [× whne (tCast A B e u), [Γ |- A ≅ B], [Γ |- e : tPrf (tEqTy A B)], [Γ |- u ~ t' : A]
          & [Γ |- B ≅ T]]
      | _ => False
    end.

  (** Either the last rule (up to conversion) is the one of the head of [t], or it is Cast-Refl on
      the right. *)
  Definition neuGenData (Γ : context) (T t t' : term) : Type :=
    neuGenStruct Γ T t t' +
    ∑ A B e u, [× t' = tCast A B e u, whne t', [Γ |- A ≅ B], [Γ |- e : tPrf (tEqTy A B)],
      [Γ |- t ~ u : A] & [Γ |- B ≅ T]].



  Ltac obs_gen_case :=
    first
    [ (left; cbn; do 3 eexists; split;
        [ reflexivity
        | first [ (eapply eqnd_ty; eassumption) | (eapply eqnd_natL; eassumption)
                | (eapply eqnd_natZeroR; eassumption) | (eapply eqnd_natSuccR; eassumption)
                | (eapply eqnd_listL; eassumption) | (eapply eqnd_listNilR; eassumption)
                | (eapply eqnd_listConsR; eassumption) | (eapply eqnd_sigWL; eassumption)
                | (eapply eqnd_sigWR; eassumption) ]
        | eapply TypeRefl, wfTypeProp; obs_bdn ])
    | (left; cbn; do 2 eexists; split;
        [ reflexivity
        | first [ (eapply eqtynd_L; eassumption) | (eapply eqtynd_R; eassumption) ]
        | eapply TypeRefl, wfTypeProp; obs_bdn ])
    | (left; cbn; left; do 4 eexists; split;
        [ reflexivity
        | first [ (eapply castnd_L; eassumption) | (eapply castnd_R; eassumption)
                | (eapply castnd_head; eassumption) | (eapply castnd_sigW; eassumption)
                | (eapply castnd_list; eassumption) | (eapply castnd_id; eassumption) ]
        | eapply TypeRefl; obs_bdn ])
    | (left; cbn; right; split; first [assumption | (eapply TypeRefl; obs_bdn)])
    | (right; do 4 eexists; split; first [reflexivity | assumption | (eapply TypeRefl; obs_bdn)]) ].

  Lemma neuConvGen Γ T t t' :
    [Γ |- t ~ t' : T] ->
    neuGenData Γ T t t'.
  Proof.
    induction 1.
    11-29: obs_gen_case.
    1-10: left; cbn ; repeat esplit ; eauto.
    - econstructor.
      now eapply in_ctx_wf.
    - econstructor.
      eapply typing_subst1.
      1: boundary.
      eapply prod_ty_inv.
      eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      all: eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      all: eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply sig_ty_inv.
      eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      1: econstructor.
      2: eapply sig_ty_inv.
      all: eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst2 ; last first.
      + boundary.
      + cbn.
        eapply typing_meta_conv.
        1: eauto using conv_neu_sound with boundary.
        now bsimpl.
      + boundary.
      + boundary.
    - econstructor.
      eapply typing_subst1.
      all: eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      all: eauto using conv_neu_sound with boundary.
    - now econstructor.
    - destruct IHDeclNeutralConversion as [s|(A0&B0&e0&u0&[-> ? ? ? ? ?])].
      2: right; exists A0, B0, e0, u0; split; first [reflexivity | assumption | now eapply TypeTrans].
      left.
      destruct n ; cbn in * ; eauto.
      all: try (destruct s as [s|s]; [left|right]).
      all: prod_hyp_splitter ; subst.
      all: repeat esplit ; eauto.
      all: now eapply TypeTrans.
  Qed.

  (** Stage OB: upstream proves here that [NeutralInj] and [ConvNeutralConv] are equivalent
      ([neu_inj_conv_neu], [conv_neu_neu_inj]).  Both properties are false in this system, as they
      already were in the graded fork: two distinct proof variables of the same proposition are
      convertible by proof irrelevance but not structurally ([conv_neutral_conv_false] in
      Algorithmic/UntypedTypedConv.v).  Nothing uses the equivalence, and with Cast-Refl its proof
      would need an induction on both neutrals, so it is not restated. *)

  Lemma obs_succ_inv Γ m T : [Γ |- tSucc m : T] -> [Γ |- m : tNat].
  Proof. intros h; apply termGen' in h as [? [[-> hm] _]]; exact hm. Qed.

  Ltac obs_refl_close :=
    first
    [ assumption
    | obs_whne
    | (eapply TypeRefl; assumption)
    | (eapply TermRefl; assumption)
    | (eapply TermRefl, obs_succ_inv; eassumption)
    | match goal with ih : forall _ : term, _ -> [_ |- _ ~ _ : _] |- _ =>
        eapply ih; first [assumption | (eapply neutral_ty_inv; assumption)] end ].

  Ltac obs_refl_case :=
    repeat match goal with h : Nat.eqb _ _ = true |- _ => apply PeanoNat.Nat.eqb_eq in h; subst end;
    first
    [ (eapply neuConvEq; obs_refl_close)
    | (eapply neuConvEqNatL; obs_refl_close)
    | (eapply neuConvEqNatZeroR; obs_refl_close)
    | (eapply neuConvEqNatSuccR; obs_refl_close)
    | (eapply neuConvEqListL; obs_refl_close)
    | (eapply neuConvEqListNilR; obs_refl_close)
    | (eapply neuConvEqListConsR; obs_refl_close)
    | (eapply neuConvEqSigWL; obs_refl_close)
    | (eapply neuConvEqSigWR; obs_refl_close)
    | (eapply neuConvEqTyL; obs_refl_close)
    | (eapply neuConvEqTyR; obs_refl_close)
    | (eapply neuConvCastL; obs_refl_close)
    | (eapply neuConvCastR; obs_refl_close)
    | (eapply neuConvCastHead; obs_refl_close)
    | (eapply neuConvCastSigW; obs_refl_close)
    | (eapply neuConvCastList; obs_refl_close)
    | (eapply neuConvCastId; obs_refl_close) ].

  Lemma conv_neu_refl Γ A n :
    whne n ->
    [Γ |- n : A] ->
    [Γ |- n ~ n : A].
  Proof.
    intros wn Hty.
    induction wn in A, Hty |- *.
    all: eapply termGen' in Hty ; cbn in * ; prod_hyp_splitter ; subst.
    all: eapply neuConvConv ; tea.
    11-28: obs_refl_case.
    all: econstructor ; eauto.
    all: now econstructor.
  Qed.

  Ltac obs_conv_of_neu := eapply convUniv, conv_neu_sound; eassumption.

  Ltac obs_sym_close :=
    first
    [ assumption
    | (eapply TypeSym; assumption)
    | (eapply TermSym; assumption)
    | (eapply TypeSym; obs_conv_of_neu)
    | (eapply TermConv; [eapply TermSym; eassumption | first [assumption | obs_conv_of_neu]])
    | (eapply neuConvConv; [eassumption | first [assumption | obs_conv_of_neu]]) ].

  Ltac obs_sym_cast_conv :=
    first [ (eapply TypeSym; assumption) | (eapply TypeSym; obs_conv_of_neu) ].

  Ltac obs_sym_case :=
    first
    [ (eapply neuConvEq; obs_sym_close)
    | (eapply neuConvEqNatL; obs_sym_close)
    | (eapply neuConvEqNatZeroR; obs_sym_close)
    | (eapply neuConvEqNatSuccR; obs_sym_close)
    | (eapply neuConvEqListL; obs_sym_close)
    | (eapply neuConvEqListNilR; obs_sym_close)
    | (eapply neuConvEqListConsR; obs_sym_close)
    | (eapply neuConvEqSigWL; obs_sym_close)
    | (eapply neuConvEqSigWR; obs_sym_close)
    | (eapply neuConvEqTyL; obs_sym_close)
    | (eapply neuConvEqTyR; obs_sym_close)
    | (eapply neuConvCastReflR; obs_sym_close)
    | (eapply neuConvCastReflL; obs_sym_close)
    | (eapply neuConvConv; [eapply neuConvCastL; obs_sym_close | obs_sym_cast_conv])
    | (eapply neuConvConv; [eapply neuConvCastR; obs_sym_close | obs_sym_cast_conv])
    | (eapply neuConvConv; [eapply neuConvCastHead; obs_sym_close | obs_sym_cast_conv])
    | (eapply neuConvConv; [eapply neuConvCastSigW; obs_sym_close | obs_sym_cast_conv])
    | (eapply neuConvConv; [eapply neuConvCastList; obs_sym_close | obs_sym_cast_conv])
    | (eapply neuConvConv; [eapply neuConvCastId; obs_sym_close | obs_sym_cast_conv]) ].

  Lemma conv_neu_sym Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- n ~ m : A].
  Proof.
    induction 1 ; cbn in * ; refold.
    11-29: obs_sym_case.

    - now econstructor.

    - assert [Γ |- a' ≅ a : A] by now eapply TermSym.
      econstructor.
      1: econstructor ; eauto.
      eapply typing_subst1 ; eauto.
      constructor.
      eapply prod_ty_inv.
      eauto using conv_neu_sound with boundary.

    - econstructor.
      1: econstructor ; eauto.
      + now eapply TypeSym.
      + econstructor.
        1: now eapply TermSym.
        eapply typing_subst1 ; tea.
        do 2 constructor.
        boundary.
      + eapply TermConv ; refold.
        1: now eapply TermSym.
        eapply elimSuccHypTy_conv ; boundary.
      + eapply TypeSym, typing_subst1 ; eauto using conv_neu_sound.

    - econstructor.
      1: econstructor ; eauto.
      + now eapply TypeSym.
      + eapply TypeSym, typing_subst1 ; eauto using conv_neu_sound.

    - now econstructor.

    - econstructor.
      1: econstructor ; eauto.
      eapply typing_subst1.
      + econstructor.
        eapply TermSym.
        now eapply conv_neu_sound.
      + econstructor.
        eapply sig_ty_inv.
        eauto using conv_neu_sound with boundary.

    - assert [Γ |- A' ≅ A] by now eapply TypeSym.
      assert [Γ |- x' ≅ x : A'] by
        (econstructor ; tea ; now eapply TermSym).
      assert [|- Γ,, A'] by (econstructor ; now boundary).
      econstructor.
      1: econstructor ; eauto with boundary.
      + eapply TypeSym.
        eapply stability ; eauto.
        econstructor.
        1: econstructor ; eauto using ctx_refl with boundary.
        econstructor.
        * erewrite (wk1_irr (A := A)).
          now eapply typing_wk.
        * erewrite (wk1_irr (A := A)).
          now eapply typing_wk.
        * do 2 econstructor ; eauto.
          rewrite wk1_ren_on.
          now econstructor.
      + econstructor.
        1: now eapply TermSym.
        eapply typing_subst2 ; eauto with boundary.
        econstructor ; cbn in *.
        1: eapply obs_reflAt_conv; first [assumption | boundary].
        replace (tId _[_] _[_] _) with (tId A x x) by now bsimpl.
        do 2 econstructor ; boundary.
      + econstructor ; tea.
        now econstructor.
      + econstructor ; tea.
        now econstructor.
      + eapply TypeSym ; refold.
        eapply typing_subst2 ; eauto with boundary.
        cbn.
        eapply convtm_meta_conv ; eauto using conv_neu_sound.
        now bsimpl.

    - assert [|- Γ,, A,, B] by boundary.
      assert [Γ,, A |- B] by boundary.
      assert [|- Γ,, A] by boundary.
      assert [Γ |- A] by boundary.
      eapply neuConvConv.
      1: eapply neuConvProdRec; [now eapply TypeSym| eassumption |].
      + eapply TermConv; refold; [now eapply TermSym|].
        now eapply prodRecMotive_conv.
      + eapply TypeSym, typing_subst1; eauto using conv_neu_sound.

    - assert [Γ |- A] by boundary.
      assert [Γ |- tList A ≅ tList A'] by now eapply TypeListCong.
      assert [Γ |- tNil A ≅ tNil A' : tList A]
        by (eapply TermNilCong; tea; now eapply TypeRefl).
      assert [Γ,, tList A |- P] by boundary.
      eapply neuConvConv.
      1: eapply neuConvListElim.
      + now eapply TypeSym.
      + eapply stability1; now eapply TypeSym.
      + eapply TermConv; refold; [now eapply TermSym|].
        now eapply typing_subst1.
      + eapply TermConv; refold; [now eapply TermSym|].
        now eapply elimConsHypTy_conv.
      + eapply neuConvConv; [exact IHDeclNeutralConversion|tea].
      + eapply TypeSym, typing_subst1; eauto using conv_neu_sound.

    - assert [Γ |- A'] by boundary.
      eapply neuConvConv.
      1: eapply neuConvPAbsurd; [eassumption|now eapply TypeSym|eassumption|eassumption].
      now eapply TypeSym.

    - econstructor ; eauto.

  Qed.

  Ltac obs_typing_case Hty :=
    first
    [ (eapply TypeTrans; [eapply TypeSym; eassumption |];
       match goal with ih : forall _ : term, _ -> [_ |- _ ≅ _] |- _ => now eapply ih end)
    | (let HG := fresh "HG" in let HT := fresh "HT" in
       eapply termGen' in Hty as [? [HG HT]]; cbn in HG; prod_hyp_splitter; subst;
       first [ assumption
             | (eapply TypeTrans; [|exact HT];
                first [assumption | (eapply convUniv, conv_neu_sound; eassumption)]) ]) ].

  Lemma conv_neu_typing Γ T T' n n' :
    [Γ |- n ~ n' : T] ->
    [Γ |- n' : T'] ->
    [Γ |- T ≅ T'].
  Proof.
    intros Hconv Hty.
    induction Hconv in T', Hty |- *.
    11-29: obs_typing_case Hty.

    - eapply termGen' in Hty as [? [[]]].
      prod_hyp_splitter ; subst.
      eapply in_ctx_inj in i ; [..|eassumption] ; subst.
      assumption.

    - eapply termGen' in Hty as [? [(?&?&[-> []%IHHconv%prod_ty_inj])]].
      eapply TypeTrans ; tea.
      eapply typing_subst1.
      2: eassumption.
      econstructor ; eauto.
      now eapply TypeSym.

    - eapply termGen' in Hty as [? [[->]]].
      eapply TypeTrans ; tea.
      eapply typing_subst1 ; tea.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [[->]]].
      eapply TypeTrans ; tea.
      eapply typing_subst1 ; tea.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [(?&?&[-> []%IHHconv%sig_ty_inj])]].
      now eapply TypeTrans.

    - eapply termGen' in Hty as [? [(?&?&[-> []%IHHconv%sig_ty_inj])]].
      eapply TypeTrans ; tea.
      eapply typing_subst1.
      2: eassumption.
      econstructor ; eauto.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [[->]]] ; refold.
      eapply TypeTrans ; tea.
      eapply typing_subst2 ; tea.
      1: boundary.
      cbn.
      eapply convtm_meta_conv.
      1: now eapply conv_neu_sound.
      all: now bsimpl.

    - eapply termGen' in Hty as [? [(?&?&[->])]] ; refold.
      eapply TypeTrans ; tea.
      eapply typing_subst1 ; tea.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [[->]]].
      eapply TypeTrans ; tea.
      eapply typing_subst1 ; tea.
      now eapply conv_neu_sound.

    - eapply termGen' in Hty as [? [[->]]].
      now eapply TypeTrans.

    - eapply TypeTrans ; refold ; eauto.
      now eapply TypeSym.

  Qed.

  Corollary conv_neu_typing_unique Γ T n n' :
    [Γ |- n ~ n' : T] ->
    [× [Γ |-[ de ] n ≅ n' : T],
      forall T' : term, [Γ |-[ de ] n : T'] -> [Γ |-[ de ] T ≅ T']
      & forall T' : term, [Γ |-[ de ] n' : T'] -> [Γ |-[ de ] T ≅ T']].
  Proof.
    intros Hconv ; split.
    + now apply conv_neu_sound.
    + intros.
      eapply conv_neu_typing.
      1: now eapply conv_neu_sym.
      eassumption.
    + intros.
      now eapply conv_neu_typing.
  Qed.

  (** Stage OB: tactics for the transitivity of the strong neutral comparison. *)
  Definition obs_isType_of_head {A} (h : isHeadType A) : isType A :=
    match h with
    | HeadSort => UnivType | HeadProd => ProdType | HeadNat => NatType | HeadEmpty => EmptyType
    | HeadSig => SigType | HeadId => IdType | HeadSigW => SigWType | HeadList => ListType
    | HeadProp => PropSortType | HeadPrf => PrfType
    end.

  Lemma obs_head_ne_conv Γ A B : isHeadType A -> whne B -> [Γ |- A ≅ B] -> False.
  Proof.
    intros hA hB e.
    pose proof (ty_conv_inj _ _ _ (obs_isType_of_head hA) (NeType hB) e) as h.
    destruct hA; exact h.
  Qed.

  Lemma obs_ne_head_conv Γ A B : whne A -> isHeadType B -> [Γ |- A ≅ B] -> False.
  Proof.
    intros hA hB e.
    pose proof (ty_conv_inj _ _ _ (NeType hA) (obs_isType_of_head hB) e) as h.
    destruct hB; exact h.
  Qed.

  Lemma obs_head_neq_conv Γ A B : isHeadType A -> isHeadType B -> head_eqb A B = false ->
    [Γ |- A ≅ B] -> False.
  Proof.
    intros hA hB hn e.
    pose proof (ty_conv_inj _ _ _ (obs_isType_of_head hA) (obs_isType_of_head hB) e) as h.
    destruct hA, hB; cbn in h, hn; try discriminate; try exact h.
    all: prod_hyp_splitter; subst; rewrite PeanoNat.Nat.eqb_refl in hn; discriminate.
  Qed.

  Ltac obs_raw :=
    cbv delta [conv_neu_ty conv_type conv_term typing wf_type wf_context ConvNeuConv_Decl
      ConvType_Decl ConvTerm_Decl Typing_Decl WfType_Decl WfContext_Decl] beta in *.

  Ltac obs_sat_whne :=
    repeat match goal with
    | h : DeclNeutralConversion _ _ ?a ?b |- _ =>
      lazymatch goal with
      | _ : whne a, _ : whne b |- _ => fail
      | _ => let w1 := fresh "wa" in let w2 := fresh "wb" in
             destruct (conv_neu_ne _ _ _ _ h) as [w1 w2]
      end
    end.

  Ltac obs_absurd :=
    obs_sat_whne;
    solve
    [ match goal with h : whne _ |- _ => solve [inversion h] end
    | match goal with h : whne ?t, hh : isHeadType ?t |- _ => exact (False_rect _ (isHeadType_whne hh h)) end
    | match goal with h : ConvTypeDecl _ ?A ?B, hA : isHeadType ?A, hB : whne ?B |- _ =>
        exact (False_rect _ (obs_head_ne_conv _ _ _ hA hB h)) end
    | match goal with h : ConvTypeDecl _ ?A ?B, hA : whne ?A, hB : isHeadType ?B |- _ =>
        exact (False_rect _ (obs_ne_head_conv _ _ _ hA hB h)) end
    | match goal with h : ConvTypeDecl _ ?A ?B, hA : isHeadType ?A, hB : isHeadType ?B,
        hn : head_eqb ?A ?B = false |- _ => exact (False_rect _ (obs_head_neq_conv _ _ _ hA hB hn h)) end
    | match goal with hn : head_eqb _ _ = false |- _ =>
        solve [cbn in hn; rewrite ?PeanoNat.Nat.eqb_refl in hn; discriminate] end ].

  (** Conversion of types from hypotheses: a chain of at most three of them, each possibly
      symmetric, and each a conversion or a neutral comparison at [U]. *)
  Ltac obs_cv1 :=
    multimatch goal with
    | h : ConvTypeDecl _ _ _ |- _ => exact h
    | h : ConvTypeDecl _ _ _ |- _ => exact (TypeSym h)
    | h : DeclNeutralConversion _ U _ _ |- _ => exact (convUniv (conv_neu_sound _ _ _ _ h))
    | h : DeclNeutralConversion _ U _ _ |- _ => exact (TypeSym (convUniv (conv_neu_sound _ _ _ _ h)))
    end.

  Ltac obs_cv :=
    first
    [ obs_cv1
    | (eapply TypeRefl; obs_bdn)
    | (eapply TypeTrans; [obs_cv1 | obs_cv1])
    | (eapply TypeTrans; [obs_cv1 | eapply TypeTrans; [obs_cv1 | obs_cv1]]) ].

  Ltac obs_eass := multimatch goal with h : DeclNeutralConversion _ _ _ _ |- _ => exact h end.

  Ltac obs_ne_piece :=
    first [ assumption | (eapply neuConvConv; [obs_eass | obs_cv]) ].

  Ltac obs_tm_piece :=
    first [ assumption | (eapply TermConv; [eassumption | obs_cv]) ].

  Ltac obs_tc IHout :=
    first
    [ assumption
    | obs_whne
    | obs_cv
    | (eapply IHout; [solve [eauto with subterm_relation] | obs_eass | obs_ne_piece])
    | (eapply neuConvConv;
        [eapply IHout; [solve [eauto with subterm_relation] | obs_eass | obs_ne_piece] | obs_cv])
    | match goal with ih : DeclNeutralConversion _ _ _ _ -> DeclNeutralConversion _ _ _ _ ->
          DeclNeutralConversion _ _ _ _ |- _ =>
        eapply ih; [eassumption | obs_ne_piece] end
    | (eapply TermTrans; [eassumption | obs_tm_piece]) ].

  Ltac obs_trans_build IHout :=
    first
    [ (eapply neuConvEq; obs_tc IHout)
    | (eapply neuConvEqNatL; obs_tc IHout)
    | (eapply neuConvEqNatZeroR; obs_tc IHout)
    | (eapply neuConvEqNatSuccR; obs_tc IHout)
    | (eapply neuConvEqListL; obs_tc IHout)
    | (eapply neuConvEqListNilR; obs_tc IHout)
    | (eapply neuConvEqListConsR; obs_tc IHout)
    | (eapply neuConvEqSigWL; obs_tc IHout)
    | (eapply neuConvEqSigWR; obs_tc IHout)
    | (eapply neuConvEqTyL; obs_tc IHout)
    | (eapply neuConvEqTyR; obs_tc IHout)
    | (eapply neuConvCastL; obs_tc IHout)
    | (eapply neuConvCastR; obs_tc IHout)
    | (eapply neuConvCastHead; obs_tc IHout)
    | (eapply neuConvCastSigW; obs_tc IHout)
    | (eapply neuConvCastList; obs_tc IHout)
    | (eapply neuConvCastId; obs_tc IHout)
    | (eapply neuConvCastReflL; obs_tc IHout)
    | (eapply neuConvConv; [eapply neuConvCastReflR; obs_tc IHout | obs_cv])
    | (eapply neuConvConv; [obs_tc IHout | obs_cv]) ].

  Ltac obs_trans_case IHout :=
    cbn in *; try (match goal with H' : _ + _ |- _ => destruct H' as [H'|H'] end);
    prod_hyp_splitter; subst; obs_raw;
    repeat match goal with
      | h : EqNeuData _ _ _ _ _ _ _ |- _ => inversion h; subst; clear h
      | h : EqTyNeuData _ _ _ _ _ |- _ => inversion h; subst; clear h
      | h : CastNeuData _ _ _ _ _ _ _ _ _ |- _ => inversion h; subst; clear h
    end; obs_raw;
    first [ obs_absurd | (obs_sat_whne; obs_trans_build IHout) ].

  (** Transitivity, by induction on the derivation of [n1 ~ n2], inside a well-founded induction on
      [n3]: Cast-Refl on the right of the second derivation ([neuGenData], second component) recurses
      on the argument of the cast, a subterm of [n3], with the same first derivation.  The first
      derivation is also given whole ([Hc]) for that case. *)
  Lemma conv_neu_trans_aux Γ n3 :
    (forall n3', term_subterm n3' n3 -> forall n1 n2 A,
      [Γ |- n1 ~ n2 : A] -> [Γ |- n2 ~ n3' : A] -> [Γ |- n1 ~ n3' : A]) ->
    forall n1 n2 A, [Γ |- n1 ~ n2 : A] -> [Γ |- n1 ~ n2 : A] -> [Γ |- n2 ~ n3 : A] ->
      [Γ |- n1 ~ n3 : A].
  Proof.
    intros IHout n1 n2 A H Hc H'.
    induction H in Hc, H' |- *.
    (* Conversion *)
    30: { eapply neuConvConv; [|eassumption].
          eapply IHDeclNeutralConversion; [exact H|].
          eapply neuConvConv; [exact H'|now eapply TypeSym]. }
    (* Cast-Refl on the left *)
    28: { eapply neuConvCastReflL; [assumption|assumption|assumption|].
          eapply IHDeclNeutralConversion; [exact H|].
          eapply neuConvConv; [exact H'|now eapply TypeSym]. }
    (* Cast-Refl on the right of the second derivation *)
    all: apply neuConvGen in H' as [H'|(Ar&Br&er&ur&[-> wr hABr her Hr hBAr])];
      [ | eapply neuConvConv; [eapply neuConvCastReflR; [exact wr|exact hABr|exact her|] | exact hBAr];
          eapply neuConvConv;
          [ eapply IHout; [eauto with subterm_relation | exact Hc
                          | eapply neuConvConv; [exact Hr | exact (TypeTrans hABr hBAr)]]
          | exact (TypeSym (TypeTrans hABr hBAr)) ] ].
    11-28: obs_trans_case IHout.
    1-10: cbn in H' ; refold ; prod_hyp_splitter ; subst.
    - now econstructor.
    - pose proof H as Hd.
      eapply conv_neu_typing in H.
      2: clear H Hd ; eauto using conv_neu_sound with boundary.
      econstructor ; eauto.
      + eapply IHout; [eauto with subterm_relation | exact Hd |].
        econstructor ; eauto.
        now apply TypeSym.
      + eapply TermTrans ; eauto.
        econstructor ; tea.
        now eapply prod_ty_inj in H.
    - match goal with h : [Γ |- n' ~ ?m : tNat] |- _ =>
        assert [Γ |- n ~ m : tNat] by (eapply IHout; [eauto with subterm_relation | exact H | exact h])
      end.
      econstructor ; eauto.
      + now eapply TypeTrans.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        eapply TypeSym, typing_subst1 ; tea.
        do 2 econstructor ; boundary.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        eapply TypeSym, elimSuccHypTy_conv ; tea.
        all: boundary.
    - match goal with h : [Γ |- e' ~ ?m : tEmpty] |- _ =>
        assert [Γ |- e ~ m : tEmpty] by (eapply IHout; [eauto with subterm_relation | exact H | exact h])
      end.
      econstructor ; eauto.
      now eapply TypeTrans.
    - econstructor ; eauto.
      eapply IHout; [eauto with subterm_relation | exact H |].
      econstructor ; tea.
      eapply TypeSym, conv_neu_typing ; tea.
      eauto using conv_neu_sound with boundary.
    - econstructor ; eauto.
      eapply IHout; [eauto with subterm_relation | exact H |].
      econstructor ; tea.
      eapply TypeSym, conv_neu_typing ; tea.
      eauto using conv_neu_sound with boundary.
    - assert [|- Γ,, A ≅ Γ ,, A'] by
        (constructor ; eauto using ctx_refl with boundary).
      econstructor ; eauto.
      + now eapply TypeTrans.
      + eapply TermTrans ; tea.
        econstructor ; tea.
        now eapply TypeSym.
      + eapply TypeTrans ; tea.
        eapply stability ; tea.
        econstructor ; tea.
        econstructor ; tea.
        * erewrite (wk1_irr (A := A')).
          eapply typing_wk ; boundary.
        * erewrite (wk1_irr (A := A')).
          eapply typing_wk ; boundary.
        * do 2 econstructor ; eauto.
          1: boundary.
          rewrite wk1_ren_on.
          now econstructor.
      + eapply TermTrans ; tea ; refold.
        econstructor ; tea.
        eapply typing_subst2 ; eauto ; cycle -1.
        * now apply TypeSym.
        * boundary.
        * now apply TermSym.
        * cbn.
          eapply TermSym ; refold.
          replace (tId _ _ _) with (tId A x x') by now bsimpl.
          eapply TermConv; [eapply obs_reflAt_conv; first [assumption | boundary] |].
          constructor ; tea.
          all: now constructor ; boundary.
      + eapply TermTrans ; eauto ; refold.
        econstructor ; tea.
        now apply TypeSym.
      + eapply IHout; [eauto with subterm_relation | exact H |].
        econstructor ; tea.
        eapply TypeSym.
        now econstructor.
    - match goal with
      | hC : [Γ,, tSigW gr ?A' ?B' |- C' ≅ _], hn : [Γ |- n' ~ _ : tSigW gr ?A' ?B'],
        hu : [Γ,, ?A',, ?B' |- u' ≅ _ : _] |- _ =>
        rename hC into hC2; rename hn into hn2; rename hu into hu2;
        assert (hΣ : [Γ |- tSigW gr A B ≅ tSigW gr A' B'])
          by (eapply conv_neu_typing; [exact H| now eapply boundary_neu_conv_l]);
        assert [|- Γ,, A',, B'] by boundary;
        assert [|- Γ,, A'] by boundary;
        assert [Γ |- A'] by boundary;
        assert [Γ,, A' |- B'] by boundary
      end.
      assert [|- Γ,, A,, B] by boundary.
      assert [|- Γ,, A] by boundary.
      assert [Γ |- A] by boundary.
      assert [Γ,, A |- B] by boundary.
      assert [|- Γ] by boundary.
      destruct (sigW_ty_inj _ _ _ _ _ hΣ) as [eA eB].
      eapply neuConvProdRec.
      + eapply TypeTrans; [exact c|].
        eapply stability1; tea.
      + eapply IHout; [eauto with subterm_relation | exact H |].
        eapply neuConvConv; [exact hn2| now eapply TypeSym].
      + eapply TermTrans; [exact c0|].
        eapply TermConv; refold.
        1: eapply stability; [exact hu2|].
        1: econstructor; [econstructor; [now eapply ctx_refl| exact eA]| exact eB].
        eapply TypeSym, prodRecMotive_conv_annot; tea.
    - assert [Γ |- A] by boundary.
      assert (eL : [Γ |- tList A ≅ tList A']) by now eapply TypeListCong.
      assert [Γ |- tNil A ≅ tNil A' : tList A]
        by (eapply TermNilCong; tea; now eapply TypeRefl).
      assert [Γ,, tList A |- P] by boundary.
      eapply neuConvListElim.
      + now eapply TypeTrans.
      + eapply TypeTrans; [eassumption|].
        eapply stability1; tea.
      + eapply TermTrans; [eassumption|].
        eapply TermConv; refold; [eassumption|].
        eapply TypeSym, typing_subst1; tea.
      + eapply TermTrans; [eassumption|].
        eapply TermConv; refold; [eassumption|].
        eapply TypeSym, elimConsHypTy_conv; tea.
      + eapply IHout; [eauto with subterm_relation | exact H |].
        eapply neuConvConv; [eassumption| now eapply TypeSym].
    - eapply neuConvPAbsurd; tea; now eapply TypeTrans.
  Qed.

  Lemma conv_neu_trans Γ A n1 n2 n3 :
    [Γ |- n1 ~ n2 : A] ->
    [Γ |- n2 ~ n3 : A] ->
    [Γ |- n1 ~ n3 : A].
  Proof.
    revert n1 n2 A.
    pattern n3; apply (well_founded_induction_type well_founded_term_subterm); clear n3.
    intros n3 IH n1 n2 A H H'.
    exact (conv_neu_trans_aux Γ n3 IH n1 n2 A H H H').
  Qed.


End NeuConvProperties.

#[export] Hint Resolve boundary_neu_conv_l boundary_neu_conv_r boundary_neu_conv_ty : boundary.

Module DeclarativeTypingProperties.
  Export DeclarativeTypingData.

  Import WeakDeclarativeTypingProperties.

  #[export] Existing Instance WfCtxDeclProperties.
  #[export] Existing Instance WfTypeDeclProperties.
  #[export] Existing Instance TypingDeclProperties.
  #[export] Existing Instance ConvTypeDeclProperties.
  #[export] Existing Instance RedTermDeclProperties.
  #[export] Existing Instance RedTypeDeclProperties.

  #[export, refine] Instance ConvTermDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de}
    : ConvTermProperties (ta := de) := {}.
  Proof.
    4,7,11: shelve.
    all: try solve [intros; first [eapply TermPrfCong | eapply TermPallCong | eapply TermProofIrr]; eassumption].
    all: gen_typing.
    Unshelve.
    - intros.
      apply conv_neu_sound.
      assumption.
    - intros * ??? Hf ? Hg **.
      unshelve eapply convtm_eta.
      7: typeclasses eauto.
      all: eauto.
      + inversion Hf ; subst.
        all: constructor ; eauto.
        split.
        1-2: now eapply conv_neu_ne.
        now eapply conv_neu_sound.
      + inversion Hg ; subst.
        all: constructor ; eauto.
        split.
        1-2: now eapply conv_neu_ne.
        now eapply conv_neu_sound.
    - intros * ??? Hp ? Hp' **.
      unshelve eapply convtm_eta_sig.
      7: typeclasses eauto.
      all: eauto.
      + inversion Hp ; subst.
        all: constructor ; eauto.
        split.
        1-2: now eapply conv_neu_ne.
        now eapply conv_neu_sound.
      + inversion Hp' ; subst.
        all: constructor ; eauto.
        split.
        1-2: now eapply conv_neu_ne.
        now eapply conv_neu_sound.
  Qed.

  #[export, refine] Instance ConvNeuDeclProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    ConvNeuProperties (ta := de) := {}.
  Proof.
    all: try solve [now econstructor].
    - split; red.
      + eauto using conv_neu_sym.
      + eauto using conv_neu_trans.
    - intros.
      eauto using conv_neu_wk.
    - now intros * ?%conv_neu_ne.
    - intros * H.
      eapply termGen' in H as [? [[? [->]]]].
      eapply neuConvConv ; tea.
      now econstructor.
  Qed.

  #[export] Instance DeclarativeTypingProperties
    `{!TypingSubst de} `{!TypeConstructorsInj de} :
    GenericTypingProperties de _ _ _ _ _ _ _ _ := {}.

End DeclarativeTypingProperties.