(** * LogRel.LogicalRelation.Introductions.CastRed: reducibility of casts between any two reducible
  types (stage OB).

  [castRedClass Γ l A] says that every cast from or to a type reducibly related to [A] is
  reducible.  It is proved by induction on a reducible [A].  The cases where the source or the
  target is neutral, or where their heads differ, are uniform ([castDispatch]); when the heads
  agree, the lemmas of [Cast], [CastPi] and [CastSig] apply, with the induction hypotheses on the
  components of [A] moved along the relation between [A] and the actual source. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Cast CastPi CastSig.
From Stdlib Require Import PeanoNat.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section CastRed.
Context `{GenericTypingProperties}.

(** ** Heads of the weak-head normal forms of reducible types *)
Lemma head_eqb_sym A B : head_eqb A B = head_eqb B A.
Proof. destruct A, B; cbn; try reflexivity; apply Nat.eqb_sym. Qed.

Lemma whne_head_eqb {C T} : whne T -> head_eqb C T = false.
Proof. intros w; destruct w; destruct C; reflexivity. Qed.

Lemma headType_whne_False {T} : isHeadType T -> whne T -> False.
Proof. intros h w; destruct h; inversion w. Qed.

Lemma LR_heads_class {Γ l B B'} (RB : [Γ ||-<l> B ≅ B']) :
  (whne (whredtyL RB).(tyred_whnf) × whne (whredtyR RB).(tyred_whnf) × [Γ ||-ne B ≅ B']) +
  (isHeadType (whredtyL RB).(tyred_whnf) × isHeadType (whredtyR RB).(tyred_whnf) ×
   (forall C, head_eqb C (whredtyL RB).(tyred_whnf) = head_eqb C (whredtyR RB).(tyred_whnf))).
Proof.
  caseLR RB; intros; cbn.
  2: left; split; [|split; [|exact neA]]; destruct neA as [N rA N' rA' eqN]; cbn.
  2: now eapply convneu_whne.
  2: eapply convneu_whne; now symmetry.
  all: right; split; [constructor|split; [constructor|intros C; destruct C; reflexivity]].
Qed.

Lemma LR_whnf_facts' {Γ l B B'} (RB : [Γ ||-<l> B ≅ B']) :
  [× [Γ |- B :⤳*: (whredtyL RB).(tyred_whnf)], [Γ |- B' :⤳*: (whredtyR RB).(tyred_whnf)],
     [Γ |- B ≅ (whredtyL RB).(tyred_whnf)], [Γ |- B' ≅ (whredtyR RB).(tyred_whnf)]
   & [Γ |- (whredtyL RB).(tyred_whnf) ≅ (whredtyR RB).(tyred_whnf)]].
Proof.
  split.
  1,2: apply tyred_whnf_red.
  - exact (whredL_conv RB).
  - etransitivity; [symmetry; now eapply escapeEq|].
    etransitivity; [exact (whredL_conv RB)|apply whredty_conv].
  - apply whredty_conv.
Qed.

Lemma LR_whnfL_det {Γ l l' A B C} (R1 : [Γ ||-<l> A ≅ B]) (R2 : [Γ ||-<l'> A ≅ C]) :
  (whredtyL R1).(tyred_whnf) = (whredtyL R2).(tyred_whnf).
Proof. apply whredty_det. Qed.

Lemma LR_whnfRL_det {Γ l l' A B C} (R1 : [Γ ||-<l> A ≅ B]) (R2 : [Γ ||-<l'> B ≅ C]) :
  (whredtyR R1).(tyred_whnf) = (whredtyL R2).(tyred_whnf).
Proof. apply whredty_det. Qed.

Lemma invLR_whnfEq {Γ l B B' T} (RB : [Γ ||-<l> B ≅ B']) (w : isType T) :
  (whredtyL RB).(tyred_whnf) = T -> invLRTyEqL RB w.
Proof.
  intros e; apply invLREqL; rewrite <- e.
  exact (redtywf_red (tyred_whnf_red (whredtyL RB))).
Qed.

(** ** Irrelevance of the statement in the two relations *)
Lemma castStmt_irrL {Γ l A A' B B'} (RA RA2 : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B']) :
  castRedStmt RA RB -> castRedStmt RA2 RB.
Proof. intros c e e' t t' he he' Rt; exact (c e e' t t' he he' (fst (irrLR RA2 RA _ _) Rt)). Qed.

Lemma castStmt_irrR {Γ l A A' B B'} (RA : [Γ ||-<l> A ≅ A']) (RB RB2 : [Γ ||-<l> B ≅ B']) :
  castRedStmt RA RB -> castRedStmt RA RB2.
Proof. intros c e e' t t' he he' Rt; exact (fst (irrLR RB RB2 _ _) (c e e' t t' he he' Rt)). Qed.

(** ** Neutral types and different heads *)
Lemma castDispatch {Γ l X X2} (RX : [Γ ||-<l> X ≅ X2])
  (hsame : forall B B' (RB : [Γ ||-<l> B ≅ B']),
     isHeadType (whredtyL RB).(tyred_whnf) ->
     head_eqb (whredtyL RX).(tyred_whnf) (whredtyL RB).(tyred_whnf) = true ->
     castRedStmt RX RB × castRedStmt RB RX) :
  forall B B' (RB : [Γ ||-<l> B ≅ B']), castRedStmt RX RB × castRedStmt RB RX.
Proof.
  intros B B' RB.
  destruct (LR_whnf_facts' RX) as [hX hX2 cX cX2 cXX].
  destruct (LR_whnf_facts' RB) as [hB hB2 cB cB2 cBB].
  destruct (LR_heads_class RX) as [[wX [_ neX]]|[wX [wX2 eX]]];
  destruct (LR_heads_class RB) as [[wB [_ neB]]|[wB [wB2 eB]]].
  - split; eapply castStmt_irrL; [exact (castNeL neX RB)|exact (castNeL neB RX)].
  - split.
    + eapply castStmt_irrL; exact (castNeL neX RB).
    + eapply castStmt_irrR; exact (castNeR RB neX hB hB2 wB wB2 cB cB2 cBB).
  - split.
    + eapply castStmt_irrR; exact (castNeR RX neB hX hX2 wX wX2 cX cX2 cXX).
    + eapply castStmt_irrL; exact (castNeL neB RX).
  - destruct (head_eqb (whredtyL RX).(tyred_whnf) (whredtyL RB).(tyred_whnf)) eqn:hh.
    + exact (hsame B B' RB wB hh).
    + assert (hh' : head_eqb (whredtyR RX).(tyred_whnf) (whredtyR RB).(tyred_whnf) = false)
        by (rewrite head_eqb_sym, <- eX, head_eqb_sym, <- eB; exact hh).
      split.
      * exact (castHeadNeq RX RB hX hX2 wX wX2 cX cX2 cXX hB hB2 wB wB2 cB cB2 cBB hh hh').
      * eapply (castHeadNeq RB RX hB hB2 wB wB2 cB cB2 cBB hX hX2 wX wX2 cX cX2 cXX).
        -- rewrite head_eqb_sym; exact hh.
        -- rewrite head_eqb_sym; exact hh'.
Qed.

(** ** Same heads without type components *)
Lemma castSameU {Γ l X X2} (hX : [Γ ||-U<l> X ≅ X2]) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) -> head_eqb U (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRU_ hX) RB × castRedStmt RB (LRU_ hX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct s.
  destruct (invLR_whnfEq RB UnivType (eq_sym eBL)) as [hB eRB]; subst RB.
  split; [exact (castU hX hB)|exact (castU hB hX)].
Qed.

Lemma castSameNat {Γ l X X2} (hX : [Γ ||-Nat X ≅ X2]) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) -> head_eqb tNat (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRNat_ l hX) RB × castRedStmt RB (LRNat_ l hX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RB NatType (eq_sym eBL)) as [hB eRB]; subst RB.
  split; [exact (castNat hX hB)|exact (castNat hB hX)].
Qed.

Lemma castSameEmpty {Γ l X X2} (hX : [Γ ||-Empty X ≅ X2]) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) -> head_eqb tEmpty (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LREmpty_ l hX) RB × castRedStmt RB (LREmpty_ l hX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RB EmptyType (eq_sym eBL)) as [hB eRB]; subst RB.
  split; [exact (castEmpty hX hB)|exact (castEmpty hB hX)].
Qed.

Lemma castSamePropSort {Γ l X X2} (hX : [Γ ||-Prop X ≅ X2]) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) -> head_eqb tProp (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRPropSort_ l hX) RB × castRedStmt RB (LRPropSort_ l hX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RB PropSortType (eq_sym eBL)) as [hB eRB]; subst RB.
  split; [exact (castPropSort hX hB)|exact (castPropSort hB hX)].
Qed.

Lemma castSamePrf {Γ l X X2} (hX : [Γ ||-Prf X ≅ X2]) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) ->
  head_eqb (tPrf (PrfRedTy.propL hX)) (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRPrf_ l hX) RB × castRedStmt RB (LRPrf_ l hX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RB PrfType (eq_sym eBL)) as [hB [eRB _]]; subst RB.
  split; [exact (castPrf hX hB)|exact (castPrf hB hX)].
Qed.

(** ** The class of a type: casts from and to every type related to it *)
Definition castRedClass Γ l A : Type :=
  forall X (RAX : [Γ ||-<l> A ≅ X]) X2 (RX : [Γ ||-<l> X ≅ X2]) B B' (RB : [Γ ||-<l> B ≅ B']),
    castRedStmt RX RB × castRedStmt RB RX.

Lemma castRedClass_trans {Γ l A A2} : castRedClass Γ l A -> [Γ ||-<l> A ≅ A2] -> castRedClass Γ l A2.
Proof. intros c RAA2 X RAX; exact (c X (transLR RAA2 RAX).(transRed)). Qed.

(** The classes of the components of a Π-like type: its domain in every weakening, and its
  codomain at every reducible argument. *)
Definition PolyClass Γ l F G : Type :=
  (forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), castRedClass Δ l F⟨ρ⟩) ×
  (forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b F3 (RF : [Δ ||-<l> F⟨ρ⟩ ≅ F3]),
     [RF | Δ ||- a ≅ b : _] -> castRedClass Δ l G[a .: ρ >> tRel]).

Lemma polyClassOfIH {Γ l F F' G G'} (P : PolyRed Γ l F F' G G')
  (ihd : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), castRedClass Δ l F⟨ρ⟩)
  (ihc : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]), [PolyRed.shpRed P ρ h | Δ ||- a ≅ b : _] ->
     castRedClass Δ l G[a .: ρ >> tRel]) :
  PolyClass Γ l F G.
Proof.
  split; [exact ihd|].
  intros Δ ρ h a b F3 RF hab.
  exact (ihc Δ a b ρ h (fst (irrLR RF (PolyRed.shpRed P ρ h) _ _) hab)).
Qed.

Lemma polyClassTransfer {Γ l F1 F2 G1 G2} (P : PolyRed Γ l F1 F2 G1 G2) :
  PolyClass Γ l F1 G1 -> PolyClass Γ l F2 G2.
Proof.
  intros [cd cc]; split.
  - intros Δ ρ h; exact (castRedClass_trans (cd Δ ρ h) (PolyRed.shpRed P ρ h)).
  - intros Δ ρ h a b F3 RF hab.
    assert (haa : [PolyRed.shpRed P ρ h | Δ ||- a ≅ a : _]).
    { exact (irrLRConv (symmetry (PolyRed.shpRed P ρ h)) RF (PolyRed.shpRed P ρ h) (lreflRedTm hab)). }
    exact (castRedClass_trans (cc Δ ρ h a a _ (PolyRed.shpRed P ρ h) haa) (PolyRed.posRed P ρ h haa)).
Qed.

Lemma polyClassCod0 {Γ l F G} (wfΓ : [|- Γ]) (c : PolyClass Γ l F G) a b F3
  (RF : [Γ ||-<l> F ≅ F3]) : [RF | Γ ||- a ≅ b : _] -> castRedClass Γ l G[a..].
Proof.
  intros hab.
  assert (RF' : [Γ ||-<l> F⟨@wk_id Γ⟩ ≅ F3]) by (rewrite wk_id_ren_on; exact RF).
  assert (hab' : [RF' | Γ ||- a ≅ b : _]) by (eapply (irrLREq RF RF'); [now rewrite wk_id_ren_on|exact hab]).
  pose proof (snd c Γ wk_id wfΓ a b F3 RF' hab') as h.
  rewrite (eq_subst_scons (Γ := Γ) a G), wk_id_ren_on; exact h.
Qed.

(** ** Same heads, through the weak-head normal forms *)
Lemma castLiftWh {Γ l X X2 B B' XL XR BL BR} (RX : [Γ ||-<l> X ≅ X2]) (RB : [Γ ||-<l> B ≅ B'])
  (RX0 : [Γ ||-<l> XL ≅ XR]) (RB0 : [Γ ||-<l> BL ≅ BR]) :
  (whredtyL RX).(tyred_whnf) = XL -> (whredtyR RX).(tyred_whnf) = XR ->
  (whredtyL RB).(tyred_whnf) = BL -> (whredtyR RB).(tyred_whnf) = BR ->
  isHeadType XL -> isHeadType XR -> isHeadType BL -> isHeadType BR ->
  castRedStmt RX0 RB0 -> castRedStmt RB0 RX0 -> castRedStmt RX RB × castRedStmt RB RX.
Proof.
  intros eXL eXR eBL eBR wX wX2 wB wB2 c1 c2.
  destruct (LR_whnf_facts' RX) as [hX hX2 _ _ _].
  destruct (LR_whnf_facts' RB) as [hB hB2 _ _ _].
  rewrite eXL in hX; rewrite eXR in hX2; rewrite eBL in hB; rewrite eBR in hB2.
  split.
  - exact (castRedFwd RX RB RX0 RB0 hX hX2 hB hB2 wX wX2 c1).
  - exact (castRedFwd RB RX RB0 RX0 hB hB2 hX hX2 wB wB2 c2).
Qed.

Lemma castSameId {Γ l X X2} (IX : [Γ ||-Id<l> X ≅ X2]) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) ->
  head_eqb (tId (IdRedTy.tyL IX) (IdRedTy.lhsL IX) (IdRedTy.rhsL IX)) (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRId' IX) RB × castRedStmt RB (LRId' IX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RB IdType (eq_sym eBL)) as [IB [eRB _ _ _]]; subst RB.
  assert (RX0 : [Γ ||-<l> tId (IdRedTy.tyL IX) (IdRedTy.lhsL IX) (IdRedTy.rhsL IX)
                  ≅ tId (IdRedTy.tyR IX) (IdRedTy.lhsR IX) (IdRedTy.rhsR IX)])
    by exact (redFwd (LRId' IX)).
  assert (RB0 : [Γ ||-<l> tId (IdRedTy.tyL IB) (IdRedTy.lhsL IB) (IdRedTy.rhsL IB)
                  ≅ tId (IdRedTy.tyR IB) (IdRedTy.lhsR IB) (IdRedTy.rhsR IB)])
    by exact (redFwd (LRId' IB)).
  eapply (castLiftWh (LRId' IX) (LRId' IB) RX0 RB0).
  1-4: reflexivity.
  1-4: constructor.
  - exact (castIdWh RX0 RB0).
  - exact (castIdWh RB0 RX0).
Qed.

Lemma castSameList {Γ l X X2} (LX : [Γ ||-List<l> X ≅ X2])
  (cls : castRedClass Γ l (ListRedTy.parL LX)) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) ->
  head_eqb (tList (ListRedTy.parL LX)) (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRList' LX) RB × castRedStmt RB (LRList' LX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RB ListType (eq_sym eBL)) as [LB [eRB _]]; subst RB.
  assert (RX0 : [Γ ||-<l> tList (ListRedTy.parL LX) ≅ tList (ListRedTy.parR LX)])
    by exact (redFwd (LRList' LX)).
  assert (RB0 : [Γ ||-<l> tList (ListRedTy.parL LB) ≅ tList (ListRedTy.parR LB)])
    by exact (redFwd (LRList' LB)).
  eapply (castLiftWh (LRList' LX) (LRList' LB) RX0 RB0).
  1-4: reflexivity.
  1-4: constructor.
  - eapply castListWh; intros Z Z2 Y Y2 RZ RY hZ hY; exact (fst (cls Z hZ Z2 RZ Y Y2 RY)).
  - eapply castListWh; intros Z Z2 Y Y2 RZ RY hZ hY; exact (snd (cls Y hY Y2 RY Z Z2 RZ)).
Qed.

Lemma castPiClass {Γ l X X2 B B'} (ΠX : [Γ ||-Π<l> X ≅ X2]) (ΠB : [Γ ||-Π<l> B ≅ B'])
  (eqg : ParamRedTy.grd ΠX = ParamRedTy.grd ΠB)
  (cls : PolyClass Γ l (ParamRedTy.domL ΠX) (ParamRedTy.codL ΠX)) :
  castRedStmt (LRPi' ΠX) (LRPi' ΠB) × castRedStmt (LRPi' ΠB) (LRPi' ΠX).
Proof.
  destruct cls as [cd cc]; split.
  - eapply castPi; [exact eqg| |].
    + intros Δ ρ h Z Z2 Y Y2 RZ RY hZ hY; exact (snd (cd Δ ρ h Z hZ Z2 RZ Y Y2 RY)).
    + intros Δ ρ h a b a' b' hab hab' Z Z2 Y Y2 RZ RY hZ hY.
      exact (fst (cc Δ ρ h a b _ _ hab Z hZ Z2 RZ Y Y2 RY)).
  - eapply castPi; [symmetry; exact eqg| |].
    + intros Δ ρ h Z Z2 Y Y2 RZ RY hZ hY; exact (fst (cd Δ ρ h Y hY Y2 RY Z Z2 RZ)).
    + intros Δ ρ h a b a' b' hab hab' Z Z2 Y Y2 RZ RY hZ hY.
      exact (snd (cc Δ ρ h a' b' _ _ hab' Y hY Y2 RY Z Z2 RZ)).
Qed.

Lemma castSamePi {Γ l X X2} (ΠX : [Γ ||-Π<l> X ≅ X2])
  (cls : PolyClass Γ l (ParamRedTy.domL ΠX) (ParamRedTy.codL ΠX)) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) ->
  head_eqb (tProd (ParamRedTy.grd ΠX) (ParamRedTy.domL ΠX) (ParamRedTy.codL ΠX))
    (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRPi' ΠX) RB × castRedStmt RB (LRPi' ΠX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  apply Nat.eqb_eq in hh; subst gr.
  destruct (invLR_whnfEq RB ProdType (eq_sym eBL)) as [ΠB [eRB _ _ egB]]; subst RB.
  exact (castPiClass ΠX ΠB (eq_sym egB) cls).
Qed.

Lemma castSameSig {Γ l X X2} (ΣX : [Γ ||-Σ<l> X ≅ X2])
  (cls : PolyClass Γ l (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX)) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) ->
  head_eqb (tSig (ParamRedTy.grd ΣX) (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX))
    (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRSig' ΣX) RB × castRedStmt RB (LRSig' ΣX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  apply Nat.eqb_eq in hh; subst gr.
  destruct (invLR_whnfEq RB SigType (eq_sym eBL)) as [ΣB [eRB _ _ egB]]; subst RB; cbn in egB.
  pose proof (wfc_wft (ParamRedTyPack.domTy (ParamRedTy.redL ΣX))) as wfΓ.
  assert (RX0 : [Γ ||-<l> tSig (ParamRedTy.grd ΣX) (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX)
                  ≅ tSig (ParamRedTy.grd ΣX) (ParamRedTy.domR ΣX) (ParamRedTy.codR ΣX)])
    by exact (redFwd (LRSig' ΣX)).
  assert (RB0 : [Γ ||-<l> tSig (ParamRedTy.grd ΣX) (ParamRedTy.domL ΣB) (ParamRedTy.codL ΣB)
                  ≅ tSig (ParamRedTy.grd ΣX) (ParamRedTy.domR ΣB) (ParamRedTy.codR ΣB)])
    by (rewrite <- egB; exact (redFwd (LRSig' ΣB))).
  destruct cls as [cd cc].
  eapply (castLiftWh (LRSig' ΣX) (LRSig' ΣB) RX0 RB0).
  1-4: cbn; now rewrite ?egB.
  1-4: constructor.
  - eapply castSigWh.
    + intros Δ ρ h Z Z2 Y Y2 RZ RY hZ hY; exact (fst (cd Δ ρ h Z hZ Z2 RZ Y Y2 RY)).
    + intros a b a' b' FS2 FT2 RF RF' hab hab' Z Z2 Y Y2 RZ RY hZ hY.
      exact (fst (polyClassCod0 wfΓ (cd, cc) a b FS2 RF hab Z hZ Z2 RZ Y Y2 RY)).
  - eapply castSigWh.
    + intros Δ ρ h Z Z2 Y Y2 RZ RY hZ hY; exact (snd (cd Δ ρ h Y hY Y2 RY Z Z2 RZ)).
    + intros a b a' b' FS2 FT2 RF RF' hab hab' Z Z2 Y Y2 RZ RY hZ hY.
      exact (snd (polyClassCod0 wfΓ (cd, cc) a' b' FT2 RF' hab' Y hY Y2 RY Z Z2 RZ)).
Qed.

Lemma castSameSigW {Γ l X X2} (ΣX : [Γ ||-Σw<l> X ≅ X2])
  (cls : PolyClass Γ l (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX)) {B B'} (RB : [Γ ||-<l> B ≅ B']) :
  isHeadType (whredtyL RB).(tyred_whnf) ->
  head_eqb (tSigW (ParamRedTy.grd ΣX) (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX))
    (whredtyL RB).(tyred_whnf) = true ->
  castRedStmt (LRSigW' ΣX) RB × castRedStmt RB (LRSigW' ΣX).
Proof.
  intros wB hh.
  remember (whredtyL RB).(tyred_whnf) as BL eqn:eBL.
  destruct wB as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  apply Nat.eqb_eq in hh; subst gr.
  destruct (invLR_whnfEq RB SigWType (eq_sym eBL)) as [ΣB [eRB _ _ egB]]; subst RB; cbn in egB.
  pose proof (wfc_wft (ParamRedTyPack.domTy (ParamRedTy.redL ΣX))) as wfΓ.
  assert (RX0 : [Γ ||-<l> tSigW (ParamRedTy.grd ΣX) (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX)
                  ≅ tSigW (ParamRedTy.grd ΣX) (ParamRedTy.domR ΣX) (ParamRedTy.codR ΣX)])
    by exact (redFwd (LRSigW' ΣX)).
  assert (RB0 : [Γ ||-<l> tSigW (ParamRedTy.grd ΣX) (ParamRedTy.domL ΣB) (ParamRedTy.codL ΣB)
                  ≅ tSigW (ParamRedTy.grd ΣX) (ParamRedTy.domR ΣB) (ParamRedTy.codR ΣB)])
    by (rewrite <- egB; exact (redFwd (LRSigW' ΣB))).
  destruct cls as [cd cc].
  eapply (castLiftWh (LRSigW' ΣX) (LRSigW' ΣB) RX0 RB0).
  1-4: cbn; now rewrite ?egB.
  1-4: constructor.
  - eapply castSigWWh.
    + intros Δ ρ h Z Z2 Y Y2 RZ RY hZ hY; exact (fst (cd Δ ρ h Z hZ Z2 RZ Y Y2 RY)).
    + intros a b a' b' FS2 FT2 RF RF' hab hab' Z Z2 Y Y2 RZ RY hZ hY.
      exact (fst (polyClassCod0 wfΓ (cd, cc) a b FS2 RF hab Z hZ Z2 RZ Y Y2 RY)).
  - eapply castSigWWh.
    + intros Δ ρ h Z Z2 Y Y2 RZ RY hZ hY; exact (snd (cd Δ ρ h Y hY Y2 RY Z Z2 RZ)).
    + intros a b a' b' FS2 FT2 RF RF' hab hab' Z Z2 Y Y2 RZ RY hZ hY.
      exact (snd (polyClassCod0 wfΓ (cd, cc) a' b' FT2 RF' hab' Y hY Y2 RY Z Z2 RZ)).
Qed.

(** ** The main theorem *)
Theorem castRedClassAll {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) : castRedClass Γ l A.
Proof.
  indLR RA.
  - intros h X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (URedTy.redL h)) UnivType) as [hAX _].
    destruct (invLREqL RX (redtywf_red (URedTy.redR hAX)) UnivType) as [hX eRX]; subst RX.
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameU hX RB wB hh).
  - intros neA X RAX X2 RX.
    apply castDispatch; intros B0 B0' RB wB hh; exfalso.
    destruct (LR_heads_class RX) as [[wX _]|[wX _]].
    + rewrite head_eqb_sym, (whne_head_eqb wX) in hh; discriminate hh.
    + rewrite <- (LR_whnfRL_det RAX RX) in wX.
      destruct (LR_heads_class RAX) as [[_ [wAX _]]|[wA _]].
      * exact (headType_whne_False wX wAX).
      * rewrite (LR_whnfL_det RAX (LRne_ l neA)) in wA; cbn in wA.
        destruct neA as [N rA N' rA' eqN]; cbn in wA.
        eapply headType_whne_False; [exact wA|]; now eapply convneu_whne.
  - intros ΠA ihd ihc X RAX X2 RX.
    pose proof (polyClassOfIH ΠA ihd ihc) as clsA.
    destruct (invLREqL RAX (redtywf_red (ParamRedTyPack.red (ParamRedTy.redL ΠA))) ProdType)
      as [ΠAX [_ eF eG _]]; cbn in eF, eG.
    destruct (invLREqL RX (redtywf_red (ParamRedTyPack.red (ParamRedTy.redR ΠAX))) ProdType)
      as [ΠX [eRX eF' eG' _]]; subst RX; cbn in eF', eG'.
    assert (clsX : PolyClass Γ l (ParamRedTy.domL ΠX) (ParamRedTy.codL ΠX)).
    { rewrite eF', eG'; apply (polyClassTransfer ΠAX); rewrite eF, eG; exact clsA. }
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSamePi ΠX clsX RB wB hh).
  - intros h X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (NatRedTy.redL h)) NatType) as [hAX _].
    destruct (invLREqL RX (redtywf_red (NatRedTy.redR hAX)) NatType) as [hX eRX]; subst RX.
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameNat hX RB wB hh).
  - intros h X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (EmptyRedTy.redL h)) EmptyType) as [hAX _].
    destruct (invLREqL RX (redtywf_red (EmptyRedTy.redR hAX)) EmptyType) as [hX eRX]; subst RX.
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameEmpty hX RB wB hh).
  - intros ΣA ihd ihc X RAX X2 RX.
    pose proof (polyClassOfIH ΣA ihd ihc) as clsA.
    destruct (invLREqL RAX (redtywf_red (ParamRedTyPack.red (ParamRedTy.redL ΣA))) SigType)
      as [ΣAX [_ eF eG _]]; cbn in eF, eG.
    destruct (invLREqL RX (redtywf_red (ParamRedTyPack.red (ParamRedTy.redR ΣAX))) SigType)
      as [ΣX [eRX eF' eG' _]]; subst RX; cbn in eF', eG'.
    assert (clsX : PolyClass Γ l (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX)).
    { rewrite eF', eG'; apply (polyClassTransfer ΣAX); rewrite eF, eG; exact clsA. }
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameSig ΣX clsX RB wB hh).
  - intros IA _ X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (IdRedTy.redL IA)) IdType) as [IAX _].
    destruct (invLREqL RX (redtywf_red (IdRedTy.redR IAX)) IdType) as [IX [eRX _ _ _]]; subst RX.
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameId IX RB wB hh).
  - intros ΣA ihd ihc X RAX X2 RX.
    pose proof (polyClassOfIH ΣA ihd ihc) as clsA.
    destruct (invLREqL RAX (redtywf_red (ParamRedTyPack.red (ParamRedTy.redL ΣA))) SigWType)
      as [ΣAX [_ eF eG _]]; cbn in eF, eG.
    destruct (invLREqL RX (redtywf_red (ParamRedTyPack.red (ParamRedTy.redR ΣAX))) SigWType)
      as [ΣX [eRX eF' eG' _]]; subst RX; cbn in eF', eG'.
    assert (clsX : PolyClass Γ l (ParamRedTy.domL ΣX) (ParamRedTy.codL ΣX)).
    { rewrite eF', eG'; apply (polyClassTransfer ΣAX); rewrite eF, eG; exact clsA. }
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameSigW ΣX clsX RB wB hh).
  - intros LA ihp X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (ListRedTy.redL LA)) ListType) as [LAX [_ eP]]; cbn in eP.
    destruct (invLREqL RX (redtywf_red (ListRedTy.redR LAX)) ListType) as [LX [eRX eP']];
      subst RX; cbn in eP'.
    assert (clsX : castRedClass Γ l (ListRedTy.parL LX)).
    { rewrite eP'; apply (castRedClass_trans (A := ListRedTy.parL LAX)).
      - rewrite eP; exact ihp.
      - exact (ListRedTy.parRed LAX). }
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSameList LX clsX RB wB hh).
  - intros h X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (PropRedTy.redL h)) PropSortType) as [hAX _].
    destruct (invLREqL RX (redtywf_red (PropRedTy.redR hAX)) PropSortType) as [hX eRX]; subst RX.
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSamePropSort hX RB wB hh).
  - intros h X RAX X2 RX.
    destruct (invLREqL RAX (redtywf_red (PrfRedTy.redL h)) PrfType) as [hAX _].
    destruct (invLREqL RX (redtywf_red (PrfRedTy.redR hAX)) PrfType) as [hX [eRX _]]; subst RX.
    apply castDispatch; intros B0 B0' RB wB hh; exact (castSamePrf hX RB wB hh).
Qed.

Theorem castRed {Γ l A A' B B'} (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B']) :
  castRedStmt RA RB.
Proof. exact (fst (castRedClassAll RA A (lrefl RA) A' RA B B' RB)). Qed.

End CastRed.
