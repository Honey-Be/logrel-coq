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

(** ** Σ-like equalities: a conjunction whose second component casts along the first *)
Lemma subst_up_shift (G x : term) : G⟨upRen_term_term ↑⟩[x⟨↑⟩..] = G[x..]⟨↑⟩.
Proof. rsimpl. Qed.

Lemma subst_wk1 {Γ X} (G x : term) : G[x⟨@wk1 Γ X⟩ .: @wk1 Γ X >> tRel] = G[x..]⟨↑⟩.
Proof. bsimpl; reflexivity. Qed.

Section EqSigLike.
Context {Γ l F F' G G'} (PA : PolyRed Γ l F F' G G')
  (hF : [Γ |- F]) (hG : [Γ,, F |- G]) (hF' : [Γ |- F']) (hG' : [Γ,, F' |- G'])
  (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), eqRedStmt (PolyRed.shpRed PA ρ h))
  (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
    (ha : [PolyRed.shpRed PA ρ h | Δ ||- a ≅ b : _]), eqRedStmt (PolyRed.posRed PA ρ h ha))
  {a1 a1' a2 a2' b1 b1' b2 b2' : term}
  (Ra1 : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), [PolyRed.shpRed PA ρ h | Δ ||- a1⟨ρ⟩ ≅ a1'⟨ρ⟩ : _])
  (Ra2 : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]),
    [PolyRed.posRed PA ρ h (Ra1 Δ ρ h) | Δ ||- a2⟨ρ⟩ ≅ a2'⟨ρ⟩ : _])
  (Rb1 : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), [PolyRed.shpRed PA ρ h | Δ ||- b1⟨ρ⟩ ≅ b1'⟨ρ⟩ : _])
  (Rb2 : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]),
    [PolyRed.posRed PA ρ h (Rb1 Δ ρ h) | Δ ||- b2⟨ρ⟩ ≅ b2'⟨ρ⟩ : _]).

Let hΓ : [|- Γ] := wfc_wft hF.

Lemma sigLike_fst : [Γ ||-Prop tEq F a1 b1 ≅ tEq F' a1' b1' :Prop].
Proof.
  pose proof (ihdom Γ wk_id hΓ _ _ _ _ (Ra1 Γ wk_id hΓ) (Rb1 Γ wk_id hΓ)) as h.
  now rewrite !wk_id_ren_on in h.
Qed.

Definition sigLikeBody (F G a1 a2 b1 b2 : term) : term :=
  tEq G[b1..]⟨↑⟩
    (tCast G[a1..]⟨↑⟩ G[b1..]⟨↑⟩ (eqTyAp F⟨↑⟩ a1⟨↑⟩ b1⟨↑⟩ G⟨upRen_term_term ↑⟩ (tRel 0)) a2⟨↑⟩)
    b2⟨↑⟩.

Lemma sigLike_body X : [Γ |- X] -> [Γ |- X ≅ tPrf (tEq F a1 b1)] ->
  [Γ,, X ||-Prop sigLikeBody F G a1 a2 b1 b2 ≅ sigLikeBody F' G' a1' a2' b1' b2' :Prop].
Proof.
  intros hX cX.
  assert (hΓX : [|- Γ,, X]) by (apply wfc_cons; tea).
  destruct (escapeProp sigLike_fst) as (hP & hP' & cP).
  pose (RA1 := PolyRed.posRed PA (wk1 X) hΓX (Ra1 _ (wk1 X) hΓX)).
  pose (RB1 := PolyRed.posRed PA (wk1 X) hΓX (Rb1 _ (wk1 X) hΓX)).
  pose proof (escapeTm _ (Ra1 _ (wk1 X) hΓX)) as (ha1 & ha1' & _).
  pose proof (escapeTm _ (Rb1 _ (wk1 X) hΓX)) as (hb1 & hb1' & _).
  pose proof (escapeEq (PolyRed.shpRed PA (wk1 X) hΓX)) as cF1.
  pose proof (escape RA1) as hGa; pose proof (escape (urefl RA1)) as hGa'.
  pose proof (escape RB1) as hGb; pose proof (escape (urefl RB1)) as hGb'.
  rewrite !wk1_ren_on in ha1, ha1', hb1, hb1', cF1.
  rewrite !subst_wk1 in hGa, hGa', hGb, hGb'.
  assert (ha1'' : [Γ,, X |- a1'⟨↑⟩ : F'⟨↑⟩]) by (eapply ty_conv; tea).
  assert (hb1'' : [Γ,, X |- b1'⟨↑⟩ : F'⟨↑⟩]) by (eapply ty_conv; tea).
  assert (hv : [Γ,, X |- tRel 0 : tPrf (tEq F⟨↑⟩ a1⟨↑⟩ b1⟨↑⟩)]).
  { eapply ty_conv; [exact (ty_var0 hX)|exact (convty_wk1 hX cX)]. }
  assert (hv' : [Γ,, X |- tRel 0 : tPrf (tEq F'⟨↑⟩ a1'⟨↑⟩ b1'⟨↑⟩)]).
  { eapply ty_conv; [exact hv|].
    exact (convty_wk1 (A := tPrf (tEq F a1 b1)) (B := tPrf (tEq F' a1' b1')) hX
      (convty_term (convtm_prf cP))). }
  pose proof (gobs_eqTyAp (wft_wk1 hX hF) (gobs_wft_up1 hX hF hG)
    (B := G⟨upRen_term_term ↑⟩) (a := a1⟨↑⟩) ltac:(now rewrite subst_up_shift) ha1 hb1 hv) as he.
  pose proof (gobs_eqTyAp (wft_wk1 hX hF') (gobs_wft_up1 hX hF' hG')
    (B := G'⟨upRen_term_term ↑⟩) (a := a1'⟨↑⟩) ltac:(now rewrite subst_up_shift) ha1'' hb1'' hv') as he'.
  rewrite !subst_up_shift in he, he'.
  rewrite <- !(subst_wk1 (Γ := Γ) (X := X)) in he, he'.
  pose proof (castRed RA1 RB1 _ _ _ _ he he' (Ra2 _ (wk1 X) hΓX)) as Rc.
  pose proof (ihcod _ _ _ (wk1 X) hΓX (Rb1 _ (wk1 X) hΓX) _ _ _ _ Rc (Rb2 _ (wk1 X) hΓX)) as hE.
  unfold sigLikeBody.
  rewrite !subst_wk1, !wk1_ren_on in hE.
  exact hE.
Qed.

Lemma sigLikeRed :
  [Γ ||-Prop eqSigLike F G a1 a2 b1 b2 ≅ eqSigLike F' G' a1' a2' b1' b2' :Prop].
Proof.
  destruct (escapeProp sigLike_fst) as (hP & hP' & cP).
  pose proof (convty_term (convtm_prf cP)) as cPP.
  pose proof (gobs_wft_prf hP) as hPP; pose proof (gobs_wft_prf hP') as hPP'.
  pose proof (sigLike_body (tPrf (tEq F a1 b1)) hPP ltac:(now eapply lrefl)) as bL.
  pose proof (sigLike_body (tPrf (tEq F' a1' b1')) hPP' ltac:(now symmetry)) as bR.
  destruct (escapeProp bL) as (hbL & _ & cb); destruct (escapeProp bR) as (_ & hbR & _).
  unfold eqSigLike.
  apply propRed_pAnd; tea.
  - exact (ty_pall hPP hbL).
  - exact (ty_pall hPP' hbR).
  - exact (convtm_pall hPP cPP cb).
Qed.

End EqSigLike.

(** ** Σ types *)
Section EqSig.
Context {Γ l A A'} (ΣA : [Γ ||-Σ<l> A ≅ A'])
  (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), eqRedStmt (PolyRed.shpRed ΣA ρ h))
  (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
    (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]), eqRedStmt (PolyRed.posRed ΣA ρ h ha)).

Notation F := (ParamRedTy.domL ΣA).
Notation G := (ParamRedTy.codL ΣA).
Notation F' := (ParamRedTy.domR ΣA).
Notation G' := (ParamRedTy.codR ΣA).
Notation g := (ParamRedTy.grd ΣA).

Lemma sigFstK {u u'} (Ru : [LRSig' ΣA | Γ ||- u ≅ u' : A]) Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) :
  [PolyRed.shpRed ΣA ρ h | Δ ||- (tFst g u)⟨ρ⟩ ≅ (tFst g u')⟨ρ⟩ : _].
Proof.
  eapply redSubstTmEq; [exact (SigRedTmEq.eqFst Ru ρ h)| |].
  - eapply redtm_fst; exact (redtm_wk ρ h (tmr_wf_red (SigRedTmEq.red (SigRedTmEq.redL Ru)))).
  - eapply redtm_conv;
      [eapply redtm_fst; exact (redtm_wk ρ h (tmr_wf_red (SigRedTmEq.red (SigRedTmEq.redR Ru))))|].
    exact (escapeEq (PolyRed.shpRed ΣA ρ h)).
Qed.

Lemma sigSndK {u u'} (Ru : [LRSig' ΣA | Γ ||- u ≅ u' : A]) Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) :
  [PolyRed.posRed ΣA ρ h (sigFstK Ru Δ ρ h) | Δ ||- (tSnd g u)⟨ρ⟩ ≅ (tSnd g u')⟨ρ⟩ : _].
Proof.
  pose proof (SigRedTmEq.eqSnd Ru ρ h) as hs.
  pose proof (redtm_wk ρ h (tmr_wf_red (SigRedTmEq.red (SigRedTmEq.redL Ru)))) as rL.
  pose proof (redtm_wk ρ h (tmr_wf_red (SigRedTmEq.red (SigRedTmEq.redR Ru)))) as rR.
  assert (Rfn : [PolyRed.shpRed ΣA ρ h | Δ ||- (tFst g u)⟨ρ⟩ ≅ tFst g (SigRedTmEq.nf (SigRedTmEq.redL Ru))⟨ρ⟩ : _]).
  { eapply redSubstLeftTmEq; [exact (lrefl (SigRedTmEq.eqFst Ru ρ h))|].
    eapply redtm_fst; exact rL. }
  pose proof (kripkeLRlrefl (hA := fun Δ ρ h => PolyRed.shpRed ΣA ρ h)
    (fun Δ a b ρ h hab => PolyRed.posRed ΣA ρ h hab) ρ h (symmetry Rfn)) as RAB.
  pose proof (irrLRConv RAB _ (PolyRed.posRed ΣA ρ h (sigFstK Ru Δ ρ h)) hs) as hs'.
  eapply redSubstTmEq; [exact hs'| |].
  - eapply redtm_meta_conv; [eapply redtm_snd; exact rL| |reflexivity].
    cbn; symmetry; apply upRen_subst1.
  - eapply redtm_meta_conv; [eapply redtm_snd, redtm_conv; [exact rR|]| |reflexivity].
    + exact (convty_wk ρ h (ParamRedTy.eq ΣA)).
    + cbn; symmetry; apply upRen_subst1.
Qed.

Lemma eqRedSig : eqRedStmt (LRSig' ΣA).
Proof.
  intros u u' v v' Ru Rv.
  apply (eqRed_wh (LRSig' ΣA) Ru Rv); cbn.
  intros rA rA' cA cA' cAA hu hv hu' hv' _ _.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΣA)) as hF.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redL ΣA)) as hG.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΣA)) as hF'.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redR ΣA)) as hG'.
  eapply propRed_red; [eapply redtm_eqSig; tea|eapply redtm_eqSig; tea|].
  exact (sigLikeRed ΣA hF hG hF' hG' ihdom ihcod (sigFstK Ru) (sigSndK Ru) (sigFstK Rv) (sigSndK Rv)).
Qed.

End EqSig.

Ltac wkid h := repeat (first [rewrite <- eq_subst_scons in h | rewrite wk_id_ren_on in h]).

(** ** Weak Σ types: the equality follows the two terms to pairs *)
Section EqSigW.
Context {Γ l A A'} (ΣA : [Γ ||-Σw<l> A ≅ A'])
  (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), eqRedStmt (PolyRed.shpRed ΣA ρ h))
  (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
    (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]), eqRedStmt (PolyRed.posRed ΣA ρ h ha)).

Notation F := (ParamRedTy.domL ΣA).
Notation G := (ParamRedTy.codL ΣA).
Notation F' := (ParamRedTy.domR ΣA).
Notation G' := (ParamRedTy.codR ΣA).
Notation g := (ParamRedTy.grd ΣA).

Lemma eqRedSigW : eqRedStmt (LRSigW' ΣA).
Proof.
  intros u u' v v' Ru Rv.
  apply (eqRed_wh (LRSigW' ΣA) Ru Rv); cbn.
  intros rA rA' cA cA' cAA hu hv hu' hv' cu cv.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΣA)) as hF.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redL ΣA)) as hG.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΣA)) as hF'.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redR ΣA)) as hG'.
  pose proof (ParamRedTy.eq ΣA) as cS; cbn in cS.
  pose proof (wfc_wft hF) as hΓ.
  destruct Ru as [nu nu' ru ru' eu pu]; destruct Rv as [nv nv' rv rv' ev pv]; cbn in *.
  assert (ru'' : [Γ |- u' ⤳* nu' : tSigW g F' G']) by (eapply redtm_conv; [exact (tmr_wf_red ru')|exact cS]).
  assert (rv'' : [Γ |- v' ⤳* nv' : tSigW g F' G']) by (eapply redtm_conv; [exact (tmr_wf_red rv')|exact cS]).
  pose proof (tmr_wf_r ru) as hnu; pose proof (tmr_wf_r rv) as hnv.
  assert (hnu' : [Γ |- nu' : tSigW g F' G']) by (eapply ty_conv; [exact (tmr_wf_r ru')|exact cS]).
  assert (hnv' : [Γ |- nv' : tSigW g F' G']) by (eapply ty_conv; [exact (tmr_wf_r rv')|exact cS]).
  eapply propRed_red; [eapply redtm_eqSigWL; [exact hF|exact hG|exact (tmr_wf_red ru)|exact hv]
    |eapply redtm_eqSigWL; [exact hF'|exact hG'|exact ru''|exact hv']|].
  destruct pu as [A1 A1' B1 B1' a1 a1' a2 a2' hA1 hB1 ha1 ha2 hA1' hB1' ha1' ha2' cT1 cT1' rfst rsnd
    |n n' [hn hn' cn]]; cbn in *.
  - eapply propRed_red; [eapply redtm_eqSigWR; [exact hF|exact hG|exact hnu|exact (tmr_wf_red rv)]
      |eapply redtm_eqSigWR; [exact hF'|exact hG'|exact hnu'|exact rv'']|].
    destruct pv as [A2 A2' B2 B2' b1 b1' b2 b2' hA2 hB2 hb1 hb2 hA2' hB2' hb1' hb2' cT2 cT2' rfst2 rsnd2
      |n n' [hn hn' cn]]; cbn in *.
    + (* two pairs: the equality of the components *)
      pose proof (escapeTm _ (rfst Γ wk_id hΓ)) as (ha1F & ha1F' & _).
      pose proof (escapeTm _ (rfst2 Γ wk_id hΓ)) as (hb1F & hb1F' & _).
      pose proof (escapeTm _ (rsnd Γ wk_id hΓ)) as (ha2G & ha2G' & _).
      pose proof (escapeTm _ (rsnd2 Γ wk_id hΓ)) as (hb2G & hb2G' & _).
      pose proof (escapeEq (PolyRed.shpRed ΣA wk_id hΓ)) as cF0.
      pose proof (escapeEq (PolyRed.posRed ΣA wk_id hΓ (rfst Γ wk_id hΓ))) as cGa.
      pose proof (escapeEq (PolyRed.posRed ΣA wk_id hΓ (rfst2 Γ wk_id hΓ))) as cGb.
      wkid ha1F; wkid ha1F'; wkid hb1F; wkid hb1F'; wkid ha2G; wkid ha2G'; wkid hb2G; wkid hb2G';
      wkid cF0; wkid cGa; wkid cGb.
      assert (cT1'' : [Γ |- tSigW g F' G' ≅ tSigW g A1' B1'])
        by (etransitivity; [symmetry; exact cS|exact cT1']).
      assert (cT2'' : [Γ |- tSigW g F' G' ≅ tSigW g A2' B2'])
        by (etransitivity; [symmetry; exact cS|exact cT2']).
      assert (ha1'F : [Γ |- a1' : F']) by (eapply ty_conv; [exact ha1F'|exact cF0]).
      assert (ha2'G : [Γ |- a2' : G'[a1'..]]) by (eapply ty_conv; [exact ha2G'|exact cGa]).
      assert (hb1'F : [Γ |- b1' : F']) by (eapply ty_conv; [exact hb1F'|exact cF0]).
      assert (hb2'G : [Γ |- b2' : G'[b1'..]]) by (eapply ty_conv; [exact hb2G'|exact cGb]).
      eapply propRed_red;
        [exact (redtm_eqSigWPair hF hG hA1 hB1 hA2 hB2 cT1 cT2 ha1F ha2G ha1 ha2 hb1F hb2G hb1 hb2)
        |exact (redtm_eqSigWPair hF' hG' hA1' hB1' hA2' hB2' cT1'' cT2'' ha1'F ha2'G ha1' ha2'
            hb1'F hb2'G hb1' hb2')|].
      exact (sigLikeRed ΣA hF hG hF' hG' ihdom ihcod (fun Δ ρ h => rfst Δ ρ h) (fun Δ ρ h => rsnd Δ ρ h)
        (fun Δ ρ h => rfst2 Δ ρ h) (fun Δ ρ h => rsnd2 Δ ρ h)).
    + (* a pair and a neutral *)
      apply propRed_ne.
      * apply ty_eq; [now apply wft_sigW|exact hnu|exact hn].
      * apply ty_eq; [now apply wft_sigW|exact hnu'|eapply ty_conv; [exact hn'|exact cS]].
      * apply convneu_eqSigWR; tea.
  - (* a neutral *)
    apply propRed_ne.
    + apply ty_eq; [now apply wft_sigW|exact hn|exact hv].
    + apply ty_eq; [now apply wft_sigW|eapply ty_conv; [exact hn'|exact cS]|exact hv'].
    + apply convneu_eqSigWL; tea.
Qed.

End EqSigW.

(** ** Natural numbers: the equality follows the two terms to their constructors *)
Lemma natTmEsc {Γ a a'} : NatRedTmEq Γ a a' ->
  [Γ |- a : tNat] × [Γ |- a' : tNat] × [Γ |- a ≅ a' : tNat].
Proof.
  intros [? ? nL nR rL rR e _].
  pose proof (wfc_ty (tmr_wf_l rL)) as hΓ.
  split; [exact (tmr_wf_l rL)|split; [exact (tmr_wf_l rR)|]].
  exact (convtm_wfexp (redtywf_refl (wft_term (ty_nat hΓ))) rL rR e (convty_term (convtm_nat hΓ))).
Qed.

Lemma natEqRed {Γ} (hΓ : [|- Γ]) :
  (forall a a', NatRedTmEq Γ a a' -> forall b b', NatRedTmEq Γ b b' ->
    [Γ ||-Prop tEq tNat a b ≅ tEq tNat a' b' :Prop]) ×
  (forall a a', NatPropEq Γ a a' -> forall b b', NatRedTmEq Γ b b' ->
    [Γ ||-Prop tEq tNat a b ≅ tEq tNat a' b' :Prop]).
Proof.
  pose proof (wft_term (ty_nat hΓ)) as hN.
  apply NatRedEqInduction.
  - intros a a' nL nR rL rR e p ih b b' Rb.
    destruct (natTmEsc Rb) as (hb & hb' & _).
    eapply propRed_red; [exact (redtm_eqNatL (tmr_wf_red rL) hb)
      |exact (redtm_eqNatL (tmr_wf_red rR) hb')|exact (ih b b' Rb)].
  - intros b b' [? ? mL mR sL sR e p].
    eapply propRed_red; [exact (redtm_eqNatZeroR (tmr_wf_red sL))
      |exact (redtm_eqNatZeroR (tmr_wf_red sR))|].
    destruct p as [|m m' Rm|n n' [hn hn' cn]].
    + exact (propRed_red (redtm_eqNatZZ hΓ) (redtm_eqNatZZ hΓ) (propRed_pTrue hΓ)).
    + destruct (natTmEsc Rm) as (hm & hm' & _).
      exact (propRed_red (redtm_eqNatZS hm) (redtm_eqNatZS hm') (propRed_pFalse hΓ)).
    + apply propRed_ne.
      * exact (ty_eq hN (ty_zero hΓ) hn).
      * exact (ty_eq hN (ty_zero hΓ) hn').
      * exact (convneu_eqNatZeroR cn).
  - intros n n' Rn ihn b b' [? ? mL mR sL sR e p].
    destruct (natTmEsc Rn) as (hn & hn' & cn).
    eapply propRed_red; [exact (redtm_eqNatSuccR hn (tmr_wf_red sL))
      |exact (redtm_eqNatSuccR hn' (tmr_wf_red sR))|].
    destruct p as [|m m' Rm|k k' [hk hk' ck]].
    + exact (propRed_red (redtm_eqNatSZ hn) (redtm_eqNatSZ hn') (propRed_pFalse hΓ)).
    + destruct (natTmEsc Rm) as (hm & hm' & _).
      exact (propRed_red (redtm_eqNatSS hn hm) (redtm_eqNatSS hn' hm') (ihn m m' Rm)).
    + apply propRed_ne.
      * exact (ty_eq hN (ty_succ hn) hk).
      * exact (ty_eq hN (ty_succ hn') hk').
      * exact (convneu_eqNatSuccR cn ck).
  - intros n n' [hn hn' cn] b b' Rb.
    destruct (natTmEsc Rb) as (hb & hb' & cb).
    apply propRed_ne.
    + exact (ty_eq hN hn hb).
    + exact (ty_eq hN hn' hb').
    + exact (convneu_eqNatL cn cb).
Qed.

Lemma eqRedNat {Γ l A A'} (NA : [Γ ||-Nat A ≅ A']) : eqRedStmt (LRNat_ l NA).
Proof.
  intros a a' b b' Ra Rb.
  apply (eqRed_wh _ Ra Rb); cbn.
  intros rA rA' cA cA' cAA ha hb ha' hb' ca cb.
  exact (fst (natEqRed (wfc_ty ha)) a a' Ra b b' Rb).
Qed.

(** ** Lists: the equality follows the two terms; two conses give a conjunction *)
Section EqList.
Context {Γ l A A'} (LA : [Γ ||-List<l> A ≅ A']) (ihpar : eqRedStmt (ListRedTy.parRed LA)).

Notation P := (ListRedTy.parL LA).
Notation P' := (ListRedTy.parR LA).

Lemma listTmEsc {a a'} : ListRedTmEq LA a a' ->
  [Γ |- a : tList P] × [Γ |- a' : tList P] × [Γ |- a ≅ a' : tList P].
Proof.
  intros [? ? nL nR rL rR e _].
  pose proof (ListRedTy.eq LA) as cL.
  split; [exact (tmr_wf_l rL)|split; [exact (tmr_wf_l rR)|]].
  exact (convtm_wfexp (redtywf_refl (wft_list (escape (ListRedTy.parRed LA)))) rL rR e (lrefl cL)).
Qed.

Lemma eqListAux :
  (forall a a', ListRedTmEq LA a a' -> forall b b', ListRedTmEq LA b b' ->
    [Γ ||-Prop tEq (tList P) a b ≅ tEq (tList P') a' b' :Prop]) ×
  (forall a a', ListPropEq LA a a' ->
    [Γ |- a : tList P] -> [Γ |- a' : tList P] -> [Γ |- a ≅ a' : tList P] ->
    forall b b', ListRedTmEq LA b b' ->
    [Γ ||-Prop tEq (tList P) a b ≅ tEq (tList P') a' b' :Prop]).
Proof.
  pose proof (escape (ListRedTy.parRed LA)) as hP.
  pose proof (escape (urefl (ListRedTy.parRed LA))) as hP'.
  pose proof (escapeEq (ListRedTy.parRed LA)) as cP.
  pose proof (ListRedTy.eq LA) as cL.
  pose proof (wfc_wft hP) as hΓ.
  pose proof (wft_list hP) as hL; pose proof (wft_list hP') as hL'.
  apply ListRedEqInduction.
  - intros a a' nL nR rL rR e p ih b b' Rb.
    destruct (listTmEsc Rb) as (hb & hb0 & _).
    assert (hb' : [Γ |- b' : tList P']) by (eapply ty_conv; [exact hb0|exact cL]).
    eapply propRed_red; [exact (redtm_eqListL hP (tmr_wf_red rL) hb)
      |exact (redtm_eqListL hP' (redtm_conv (tmr_wf_red rR) cL) hb')|].
    exact (ih (tmr_wf_r rL) (tmr_wf_r rR) e b b' Rb).
  - intros P0 P0' wfP0 wfP0' eqP0 eqP0' ha ha0 ea b b' [? ? mL mR sL sR eb pb]; cbn in * |-.
    assert (ha' : [Γ |- tNil P0' : tList P']) by (eapply ty_conv; [exact ha0|exact cL]).
    eapply propRed_red; [exact (redtm_eqListNilR hP ha (tmr_wf_red sL))
      |exact (redtm_eqListNilR hP' ha' (redtm_conv (tmr_wf_red sR) cL))|].
    pose proof (tmr_wf_r sL) as hm; pose proof (tmr_wf_r sR) as hm0.
    assert (hm' : [Γ |- mR : tList P']) by (eapply ty_conv; [exact hm0|exact cL]).
    destruct pb as [Q Q' wfQ wfQ' eqQ eqQ'|Q Q' h2 h2' t2 t2' wfQ wfQ' eqQ eqQ' Rh Rt|n n' [hn hn0 cn]].
    + exact (propRed_red (redtm_eqListNN hP ha hm) (redtm_eqListNN hP' ha' hm') (propRed_pTrue hΓ)).
    + exact (propRed_red (redtm_eqListNC hP ha hm) (redtm_eqListNC hP' ha' hm') (propRed_pFalse hΓ)).
    + apply propRed_ne.
      * exact (ty_eq hL ha hn).
      * exact (ty_eq hL' ha' hm').
      * exact (convneu_eqListNilR hP cL ea cn).
  - intros P0 P0' h h' t t' wfP0 wfP0' eqP0 eqP0' Rh Rt iht ha ha0 ea b b' [? ? mL mR sL sR eb pb];
      cbn in * |-.
    assert (ha' : [Γ |- tCons P0' h' t' : tList P']) by (eapply ty_conv; [exact ha0|exact cL]).
    eapply propRed_red; [exact (redtm_eqListConsR hP ha (tmr_wf_red sL))
      |exact (redtm_eqListConsR hP' ha' (redtm_conv (tmr_wf_red sR) cL))|].
    pose proof (tmr_wf_r sL) as hm; pose proof (tmr_wf_r sR) as hm0.
    assert (hm' : [Γ |- mR : tList P']) by (eapply ty_conv; [exact hm0|exact cL]).
    destruct pb as [Q Q' wfQ wfQ' eqQ eqQ'|Q Q' h2 h2' t2 t2' wfQ wfQ' eqQ eqQ' Rh2 Rt2
      |n n' [hn hn0 cn]].
    + exact (propRed_red (redtm_eqListCN hP ha hm) (redtm_eqListCN hP' ha' hm') (propRed_pFalse hΓ)).
    + pose proof (escapeTm _ Rh) as (hh & hh0 & _).
      pose proof (escapeTm _ Rh2) as (hh2 & hh20 & _).
      destruct (listTmEsc Rt) as (ht & ht0 & _).
      destruct (listTmEsc Rt2) as (ht2 & ht20 & _).
      assert (hh' : [Γ |- h' : P']) by (eapply ty_conv; [exact hh0|exact cP]).
      assert (hh2' : [Γ |- h2' : P']) by (eapply ty_conv; [exact hh20|exact cP]).
      assert (ht' : [Γ |- t' : tList P']) by (eapply ty_conv; [exact ht0|exact cL]).
      assert (ht2' : [Γ |- t2' : tList P']) by (eapply ty_conv; [exact ht20|exact cL]).
      assert (eqP0'' : [Γ |- P' ≅ P0']) by (etransitivity; [symmetry; exact cP|exact eqP0']).
      assert (eqQ'' : [Γ |- P' ≅ Q']) by (etransitivity; [symmetry; exact cP|exact eqQ']).
      eapply propRed_red; [exact (redtm_eqListCC hP wfP0 eqP0 hh ht wfQ eqQ hh2 ht2)
        |exact (redtm_eqListCC hP' wfP0' eqP0'' hh' ht' wfQ' eqQ'' hh2' ht2')|].
      destruct (escapeProp (ihpar h h' h2 h2' Rh Rh2)) as (e1 & e1' & c1).
      destruct (escapeProp (iht t2 t2' Rt2)) as (e2 & e2' & c2).
      exact (propRed_pAnd e1 e1' e2 e2' c1 c2).
    + apply propRed_ne.
      * exact (ty_eq hL ha hn).
      * exact (ty_eq hL' ha' hm').
      * exact (convneu_eqListConsR hP cL ea cn).
  - intros n n' [hn hn0 cn] _ _ _ b b' Rb.
    destruct (listTmEsc Rb) as (hb & hb0 & cb).
    apply propRed_ne.
    + exact (ty_eq hL hn hb).
    + eapply ty_eq; [exact hL'|eapply ty_conv; [exact hn0|exact cL]|eapply ty_conv; [exact hb0|exact cL]].
    + exact (convneu_eqListL hP cL cn cb).
Qed.

Lemma eqRedList : eqRedStmt (LRList' LA).
Proof.
  intros a a' b b' Ra Rb.
  apply (eqRed_wh _ Ra Rb); cbn.
  intros _ _ _ _ _ _ _ _ _ _ _.
  exact (fst eqListAux a a' Ra b b' Rb).
Qed.

End EqList.

(** ** The main theorem: given the reducibility of equalities of types at the lower levels *)
Theorem eqRed_gen {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) :
  (forall l', l' << l -> eqTyRedStmt l') -> eqRedStmt RA.
Proof.
  indLR RA.
  - intros h hT; exact (eqRedU h hT).
  - intros neA _; exact (eqRedNe neA).
  - intros ΠA _ ihc hT; exact (eqRedPi ΠA (fun Δ a b ρ h ha => @ihc Δ a b ρ h ha hT)).
  - intros NA _; exact (eqRedNat NA).
  - intros NA _; exact (eqRedEmpty NA).
  - intros ΣA ihd ihc hT.
    exact (eqRedSig ΣA (fun Δ ρ h => @ihd Δ ρ h hT) (fun Δ a b ρ h ha => @ihc Δ a b ρ h ha hT)).
  - intros IA _ _; exact (eqRedId IA).
  - intros ΣA ihd ihc hT.
    exact (eqRedSigW ΣA (fun Δ ρ h => @ihd Δ ρ h hT) (fun Δ a b ρ h ha => @ihc Δ a b ρ h ha hT)).
  - intros LA ih hT; exact (eqRedList LA (ih hT)).
  - intros PA _; exact (eqRedPropSort PA).
  - intros PA _; exact (eqRedPrf PA).
Qed.

(** At level [zero] there is no lower level. *)
Corollary eqRed0 {Γ A A'} (RA : [Γ ||-<zero> A ≅ A']) : eqRedStmt RA.
Proof. apply eqRed_gen; intros l' h; destruct (elim h). Qed.

End EqRed.
