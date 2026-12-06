(** * LogRel.LogicalRelation.Introductions.EqRed : reducibility of observational equalities
  (stage OB).

  [eqRedStmt RA]: at a reducible type [A ≅ A'], the equality [tEq A a b] of two reducible terms
  is a reducible proposition, related to [tEq A' a' b'].  It is proved by induction on the
  reducibility of the type, following the reductions of [tEq]: at the universe it becomes the
  equality of types [tEqTy], whose reducibility at the lower level is a hypothesis
  ([eqTyRedStmt]); at Π it becomes a quantification over the domain (its body is reducible by the
  induction hypothesis at the codomain, at the variable); at Σ and weak Σ it becomes a
  conjunction whose second component casts along the first (reducibility of casts, [castRed]);
  at ℕ and lists it follows the terms, by induction on their reducibility; at a neutral type it is
  neutral. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe PropSort Cast CastPi CastSig
  CastRed PropConn.
From Stdlib Require Import PeanoNat.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section EqRed.
Context `{GenericTypingProperties}.

Definition eqRedStmt {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) : Type :=
  forall a a' b b', [RA | Γ ||- a ≅ a' : A] -> [RA | Γ ||- b ≅ b' : A] ->
    [Γ ||-Prop tEq A a b ≅ tEq A' a' b' :Prop].

Definition eqTyRedStmt (l : TypeLevel) : Type :=
  forall Γ B B' C C', [Γ ||-<l> B ≅ B'] -> [Γ ||-<l> C ≅ C'] ->
    [Γ ||-Prop tEqTy B C ≅ tEqTy B' C' :Prop].

Lemma eqRedStmt_irr {Γ l l' A A' B B'} (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l'> B ≅ B']) :
  A = B -> A' = B' -> eqRedStmt RA -> eqRedStmt RB.
Proof.
  intros eA eA' h; subst; intros a a' b b' Ra Rb.
  apply h; [exact (fst (irrLR RB RA _ _) Ra)|exact (fst (irrLR RB RA _ _) Rb)].
Qed.

(** The equality reduces on the head of its type. *)
Lemma propRed_eqWh {Γ A A' wA wA' a a' b b'} :
  [Γ |- A ⤳* wA] -> [Γ |- A' ⤳* wA'] ->
  [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- a' : A'] -> [Γ |- b' : A'] ->
  [Γ ||-Prop tEq wA a b ≅ tEq wA' a' b' :Prop] -> [Γ ||-Prop tEq A a b ≅ tEq A' a' b' :Prop].
Proof. intros rA rA' ha hb ha' hb'; apply propRed_red; now apply redtm_eq. Qed.

(** The typing of the terms at the weak-head normal forms of the two sides. *)
Lemma eqRed_typing {Γ l A A' a a' b b'} (RA : [Γ ||-<l> A ≅ A']) :
  [RA | Γ ||- a ≅ a' : A] -> [RA | Γ ||- b ≅ b' : A] ->
  [× [Γ |- a : A], [Γ |- b : A], [Γ |- a' : A'], [Γ |- b' : A'],
     [Γ |- a ≅ a' : A] & [Γ |- b ≅ b' : A]].
Proof.
  intros Ra Rb.
  destruct (escapeTm _ Ra) as (ha & ha0 & ca); destruct (escapeTm _ Rb) as (hb & hb0 & cb).
  pose proof (escapeEq RA) as cA.
  split; tea; eapply ty_conv; tea.
Qed.

Lemma eqRed_wh {Γ l A A' a a' b b'} (RA : [Γ ||-<l> A ≅ A']) :
  [RA | Γ ||- a ≅ a' : A] -> [RA | Γ ||- b ≅ b' : A] ->
  ([Γ |- A :⤳*: (whredtyL RA).(tyred_whnf)] -> [Γ |- A' :⤳*: (whredtyR RA).(tyred_whnf)] ->
    [Γ |- A ≅ (whredtyL RA).(tyred_whnf)] -> [Γ |- A' ≅ (whredtyR RA).(tyred_whnf)] ->
    [Γ |- (whredtyL RA).(tyred_whnf) ≅ (whredtyR RA).(tyred_whnf)] ->
    [Γ |- a : (whredtyL RA).(tyred_whnf)] -> [Γ |- b : (whredtyL RA).(tyred_whnf)] ->
    [Γ |- a' : (whredtyR RA).(tyred_whnf)] -> [Γ |- b' : (whredtyR RA).(tyred_whnf)] ->
    [Γ |- a ≅ a' : (whredtyL RA).(tyred_whnf)] -> [Γ |- b ≅ b' : (whredtyL RA).(tyred_whnf)] ->
    [Γ ||-Prop tEq (whredtyL RA).(tyred_whnf) a b ≅ tEq (whredtyR RA).(tyred_whnf) a' b' :Prop]) ->
  [Γ ||-Prop tEq A a b ≅ tEq A' a' b' :Prop].
Proof.
  intros Ra Rb k.
  destruct (eqRed_typing RA Ra Rb) as [ha hb ha' hb' ca cb].
  destruct (LR_whnf_facts' RA) as [rL rR cL cR cLR].
  eapply propRed_eqWh; [exact rL|exact rR|tea..|].
  apply k; tea.
  1-4: eapply ty_conv; tea.
  1,2: eapply convtm_conv; tea.
Qed.

(** ** The universe *)
Lemma eqRedU {Γ l A A'} (h : [Γ ||-U<l> A ≅ A']) (hT : forall l', l' << l -> eqTyRedStmt l') :
  eqRedStmt (LRU_ h).
Proof.
  intros a a' b b' Ra Rb.
  pose proof (redTyRecFwd h (URedTm.relEq Ra)) as RAa.
  pose proof (redTyRecFwd h (URedTm.relEq Rb)) as RAb.
  pose proof (hT _ (URedTy.lt h) Γ a a' b b' RAa RAb) as hE.
  apply (eqRed_wh (LRU_ h) Ra Rb); cbn.
  intros rA rA' cA cA' _ ha hb ha' hb' _ _.
  exact (propRed_red (redtm_eqUniv ha hb) (redtm_eqUniv ha' hb') hE).
Qed.

(** ** Neutral types *)
Lemma eqRedNe {Γ l A A'} (neA : [Γ ||-ne A ≅ A']) : eqRedStmt (LRne_ l neA).
Proof.
  intros a a' b b' Ra Rb.
  apply (eqRed_wh (LRne_ l neA) Ra Rb); cbn.
  intros rA rA' cA cA' cAA ha hb ha' hb' ca cb.
  apply propRed_ne.
  - apply ty_eq; [exact (tyr_wf_r rA)|exact ha|exact hb].
  - apply ty_eq; [exact (tyr_wf_r rA')|exact ha'|exact hb'].
  - apply convneu_eq; [exact (tyr_wf_r rA)|exact (neRedTy.eq neA)|exact ca|exact cb].
Qed.

(** ** Types whose equality is trivially true *)
Lemma eqRedEmpty {Γ l A A'} (NA : [Γ ||-Empty A ≅ A']) : eqRedStmt (LREmpty_ l NA).
Proof.
  intros a a' b b' Ra Rb.
  apply (eqRed_wh _ Ra Rb); cbn.
  intros rA rA' cA cA' cAA ha hb ha' hb' ca cb.
  pose proof (wfc_ty ha) as hΓ.
  exact (propRed_red (redtm_eqEmpty ha hb) (redtm_eqEmpty ha' hb') (propRed_pTrue hΓ)).
Qed.

Lemma eqRedPrf {Γ l A A'} (PA : [Γ ||-Prf A ≅ A']) : eqRedStmt (LRPrf_ l PA).
Proof.
  intros a a' b b' Ra Rb.
  apply (eqRed_wh _ Ra Rb); cbn.
  intros rA rA' cA cA' cAA ha hb ha' hb' ca cb.
  pose proof (wfc_ty ha) as hΓ.
  exact (propRed_red (redtm_eqPrf (PrfRedTy.wfL PA) ha hb) (redtm_eqPrf (PrfRedTy.wfR PA) ha' hb')
    (propRed_pTrue hΓ)).
Qed.

Lemma eqRedId {Γ l A A'} (IA : [Γ ||-Id<l> A ≅ A']) : eqRedStmt (LRId' IA).
Proof.
  intros a a' b b' Ra Rb.
  apply (eqRed_wh _ Ra Rb); cbn.
  intros rA rA' cA cA' cAA ha hb ha' hb' ca cb.
  pose proof (wfc_ty ha) as hΓ.
  destruct (escapeTm _ (IdRedTy.lhsRed IA)) as (hx & hx0 & _).
  destruct (escapeTm _ (IdRedTy.rhsRed IA)) as (hy & hy0 & _).
  pose proof (escapeEq (IdRedTy.tyRed IA)) as cT.
  pose proof (escape (IdRedTy.tyRed IA)) as hT.
  pose proof (escape (urefl (IdRedTy.tyRed IA))) as hT'.
  eapply propRed_red; [eapply redtm_eqId|eapply redtm_eqId|exact (propRed_pTrue hΓ)]; tea.
  all: eapply ty_conv; tea.
Qed.

(** ** The sort of propositions: the equality is a bi-implication *)
Lemma eqRedPropSort {Γ l A A'} (PA : [Γ ||-Prop A ≅ A']) : eqRedStmt (LRPropSort_ l PA).
Proof.
  intros a a' b b' Ra Rb.
  destruct (escapeProp Ra) as (_ & _ & ca); destruct (escapeProp Rb) as (_ & _ & cb).
  apply (eqRed_wh _ Ra Rb); cbn.
  intros rA rA' cA cA' cAA ha hb ha' hb' _ _.
  eapply propRed_red; [eapply redtm_eqProp|eapply redtm_eqProp|]; tea.
  now apply propRed_pIff.
Qed.

(** ** Π types: the equality is a quantification over the domain *)
Lemma eqPiBody_eq {Γ Δ} (ρ : Δ ≤ Γ) X gr B t u :
  (tEq B (tApp gr t⟨↑⟩ (tRel 0)) (tApp gr u⟨↑⟩ (tRel 0)))⟨upRen_term_term ρ⟩ =
  tEq B[tRel 0 .: wk_step X ρ >> tRel] (tApp gr t⟨wk_step X ρ⟩ (tRel 0)) (tApp gr u⟨wk_step X ρ⟩ (tRel 0)).
Proof. cbn; f_equal; [rsimpl|f_equal; rewrite wk_step_ren_on; symmetry; apply shift_upRen|f_equal; rewrite wk_step_ren_on; symmetry; apply shift_upRen]. Qed.

Section EqPi.
Context {Γ l A A'} (ΠA : [Γ ||-Π<l> A ≅ A'])
  (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
    (ha : [PolyRed.shpRed ΠA ρ h | Δ ||- a ≅ b : _]), eqRedStmt (PolyRed.posRed ΠA ρ h ha)).

Notation F := (ParamRedTy.domL ΠA).
Notation G := (ParamRedTy.codL ΠA).
Notation F' := (ParamRedTy.domR ΠA).
Notation G' := (ParamRedTy.codR ΠA).
Notation g := (ParamRedTy.grd ΠA).

Section Terms.
Context {f f' k k' : term} (Rf : [LRPi' ΠA | Γ ||- f ≅ f' : A])
  (Rk : [LRPi' ΠA | Γ ||- k ≅ k' : A]).

Lemma eqPi_app {Δ X} (ρ : Δ ≤ Γ) (hΔX : [|- Δ,, X])
  (hv : [PolyRed.shpRed ΠA (wk_step X ρ) hΔX | Δ,, X ||- tRel 0 ≅ tRel 0 : _])
  {t t'} (Rt : [LRPi' ΠA | Γ ||- t ≅ t' : A]) :
  [PolyRed.posRed ΠA (wk_step X ρ) hΔX hv | Δ,, X ||-
    tApp g t⟨wk_step X ρ⟩ (tRel 0) ≅ tApp g t'⟨wk_step X ρ⟩ (tRel 0) : _].
Proof.
  pose proof (PiRedTmEq.eqApp Rt (wk_step X ρ) hΔX hv) as happ0.
  pose proof (escapeTm _ hv) as (h0 & _ & _).
  eapply redSubstTmEq; [exact happ0| |].
  - eapply redtm_meta_conv; [eapply redtm_app; [|exact h0]| |reflexivity].
    + exact (redtm_wk (wk_step X ρ) hΔX (tmr_wf_red (PiRedTmEq.red (PiRedTmEq.redL Rt)))).
    + symmetry; apply upRen_subst1.
  - eapply redtm_conv; [eapply redtm_meta_conv; [eapply redtm_app; [|exact h0]| |reflexivity]|].
    + exact (redtm_wk (wk_step X ρ) hΔX (tmr_wf_red (PiRedTmEq.red (PiRedTmEq.redR Rt)))).
    + symmetry; apply upRen_subst1.
    + exact (escapeEq (PolyRed.posRed ΠA (wk_step X ρ) hΔX hv)).
Qed.

Lemma eqPi_bodyRed {Δ} (ρ : Δ ≤ Γ) X : [|- Δ] -> [Δ |- X] -> [Δ |- X ≅ F⟨ρ⟩] ->
  [Δ,, X ||-Prop (tEq G (tApp g f⟨↑⟩ (tRel 0)) (tApp g k⟨↑⟩ (tRel 0)))⟨upRen_term_term ρ⟩
    ≅ (tEq G' (tApp g f'⟨↑⟩ (tRel 0)) (tApp g k'⟨↑⟩ (tRel 0)))⟨upRen_term_term ρ⟩ :Prop].
Proof.
  intros hΔ hX cX.
  assert (hΔX : [|- Δ,, X]) by (apply wfc_cons; tea).
  assert (hv : [PolyRed.shpRed ΠA (wk_step X ρ) hΔX | Δ,, X ||- tRel 0 ≅ tRel 0 : _]).
  { apply var0conv; [|exact hX].
    rewrite wk_step_ren_on; exact (convty_wk1 hX cX). }
  pose proof (ihcod _ _ _ (wk_step X ρ) hΔX hv _ _ _ _ (eqPi_app ρ hΔX hv Rf) (eqPi_app ρ hΔX hv Rk))
    as hE.
  rewrite !(eqPiBody_eq ρ X); exact hE.
Qed.

Lemma eqPiRedTm : [Γ ||-Prop tEq A f k ≅ tEq A' f' k' :Prop].
Proof.
  apply (eqRed_wh (LRPi' ΠA) Rf Rk); cbn.
  intros rA rA' cA cA' cAA hf hk hf' hk' _ _.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠA)) as hF.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redL ΠA)) as hG.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠA)) as hF'.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redR ΠA)) as hG'.
  pose proof (ParamRedTy.eqdom ΠA) as cF.
  pose proof (wfc_wft hF) as hΓ.
  eapply propRed_red; [eapply redtm_eqPi; tea|eapply redtm_eqPi; tea|].
  unfold eqPi.
  assert (cFF : [Γ |- F ≅ F⟨@wk_id Γ⟩]) by (rewrite wk_id_ren_on; etransitivity; [exact cF|now symmetry]).
  assert (cF'F : [Γ |- F' ≅ F⟨@wk_id Γ⟩]) by (rewrite wk_id_ren_on; now symmetry).
  pose proof (eqPi_bodyRed wk_id F hΓ hF cFF) as bL.
  pose proof (eqPi_bodyRed wk_id F' hΓ hF' cF'F) as bR.
  rewrite !wk_id_up_ren_on in bL, bR.
  destruct (escapeProp bL) as (hbL & _ & _); destruct (escapeProp bR) as (_ & hbR & _).
  apply propRed_pall; tea.
  intros Δ ρ X hΔ hX cX.
  exact (snd (snd (escapeProp (eqPi_bodyRed ρ X hΔ hX cX)))).
Qed.

End Terms.

Lemma eqRedPi : eqRedStmt (LRPi' ΠA).
Proof. intros f f' k k' Rf Rk; exact (eqPiRedTm Rf Rk). Qed.

End EqPi.

End EqRed.
