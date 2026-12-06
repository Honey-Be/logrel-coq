(** * LogRel.LogicalRelation.Introductions.Cast: reducibility of casts (stage OB).

  [castRedStmt RA RB] says that casting reducibly equal terms of [A] (related by [RA]) to [B]
  gives reducibly equal terms of [B] (related by [RB]).  It is proved for all pairs of reducible
  types by induction on [RA], with a case analysis on [RB], in both directions at once: the cast
  between Π types casts the domains the other way round. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section CastHelpers.
Context `{GenericTypingProperties}.

Definition castRedStmt {Γ l A A' B B'} (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B']) : Type :=
  forall e e' t t',
    [Γ |- e : tPrf (tEqTy A B)] ->
    [Γ |- e' : tPrf (tEqTy A' B')] ->
    [RA | Γ ||- t ≅ t' : A] ->
    [RB | Γ ||- tCast A B e t ≅ tCast A' B' e' t' : B].

Lemma isType_head_or_ne {A} : isType A -> isHeadType A + whne A.
Proof. intros []; first [now left; constructor | now right]. Qed.

Lemma isHeadType_isType {A} : isHeadType A -> isType A.
Proof. intros []; constructor. Qed.

(** The weak-head normal forms of a reducible pair of types, flattened. *)
Lemma LR_whnf_facts {Γ l B B'} (RB : [Γ ||-<l> B ≅ B']) :
  ∑ BL BR, [× [Γ |- B :⤳*: BL], [Γ |- B' :⤳*: BR], isType BL, isType BR,
    [Γ |- BL ≅ BR], [Γ |- B ≅ BL] & [Γ |- B' ≅ BR]].
Proof.
  exists (whredtyL RB).(tyred_whnf), (whredtyR RB).(tyred_whnf); split.
  1,2: apply tyred_whnf_red.
  1,2: apply tyred_whnf_isType.
  1: apply whredty_conv.
  1: exact (whredL_conv RB).
  etransitivity; [symmetry; now eapply escapeEq|].
  etransitivity; [exact (whredL_conv RB)|apply whredty_conv].
Qed.

Lemma redtm_cast_whnf {Γ A Aw B Bw e t} :
  [Γ |- A :⤳*: Aw] -> [Γ |- A ≅ Aw] -> [Γ |- B :⤳*: Bw] -> isType Aw ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- t : A] ->
  [Γ |- tCast A B e t ⤳* tCast Aw Bw e t : B].
Proof.
  intros hA cA hB wA he ht.
  etransitivity.
  - eapply redtm_castL; tea; [exact (tyr_wf_red hA)|exact (tyr_wf_l hB)].
  - eapply redtm_castR; tea.
    + exact (tyr_wf_r hA).
    + exact (tyr_wf_red hB).
    + eapply ty_prf_red; tea; eapply redtm_eqTyL; [exact (tyr_wf_red hA)|exact (tyr_wf_l hB)].
    + now eapply ty_conv.
Qed.

Lemma ty_eqTy_whnf_head {Γ A Aw B Bw e} :
  [Γ |- A :⤳*: Aw] -> [Γ |- B :⤳*: Bw] -> isHeadType Aw ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (tEqTy Aw Bw)].
Proof.
  intros hA hB wA he.
  eapply ty_prf_red; tea; etransitivity.
  - eapply redtm_eqTyL; [exact (tyr_wf_red hA)|exact (tyr_wf_l hB)].
  - eapply redtm_eqTyR; tea; [exact (tyr_wf_r hA)|exact (tyr_wf_red hB)].
Qed.

Lemma ty_eqTy_whnf_ne {Γ A Aw B Bw e} :
  [Γ |- A :⤳*: Aw] -> [Γ |- Aw ~ Aw : U] -> [Γ |- B :⤳*: Bw] -> [Γ |- B ≅ Bw] ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (tEqTy Aw Bw)].
Proof.
  intros hA nA hB cB he.
  assert (he' : [Γ |- e : tPrf (tEqTy Aw B)])
    by (eapply ty_prf_red; tea; eapply redtm_eqTyL; [exact (tyr_wf_red hA)|exact (tyr_wf_l hB)]).
  eapply ty_conv; tea.
  eapply convty_term, convtm_prf, convtm_convneu; [constructor|].
  eapply convneu_eqTyL; tea; [exact (tyr_wf_r hA)|exact (tyr_wf_l hB)].
Qed.

Lemma ty_eqTy_red_head {Γ A Aw B Bw e} :
  [Γ |- A :⤳*: Aw] -> [Γ |- B :⤳*: Bw] -> isHeadType Aw -> isHeadType Bw ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (eqTyRed Aw Bw)].
Proof.
  intros hA hB wA wB he.
  eapply ty_prf_red; [exact (ty_eqTy_whnf_head hA hB wA he)|].
  eapply redtm_eqTyHead; tea; [exact (tyr_wf_r hA)|exact (tyr_wf_r hB)].
Qed.

Lemma whne_cast_ne_src {A B e t} : whne A -> isType B -> whne t -> whne (tCast A B e t).
Proof.
  intros nA wB nt; destruct (isType_head_or_ne wB).
  - now eapply whne_tCastLH.
  - now eapply whne_tCastLN.
Qed.

Lemma neu_refl_l {Γ A t u} : [Γ |- t ~ u : A] -> [Γ |- t ~ t : A].
Proof. intros h; etransitivity; [exact h|now symmetry]. Qed.

Lemma neu_refl_r {Γ A t u} : [Γ |- t ~ u : A] -> [Γ |- u ~ u : A].
Proof. intros h; etransitivity; [symmetry; exact h|exact h]. Qed.

Lemma neu_conv_ty {Γ A B} : [Γ |- A ~ B : U] -> [Γ |- A ≅ B].
Proof.
  intros h; eapply convty_term, convtm_convneu; [constructor|exact h].
Qed.

(** ** A cast from a neutral type: it reduces its type arguments, then its argument, to a neutral. *)
Lemma castNeL {Γ l A A' B B'} (neA : [Γ ||-ne A ≅ A']) (RB : [Γ ||-<l> B ≅ B']) :
  castRedStmt (LRne_ l neA) RB.
Proof.
  intros e e' t t' he he' Rt.
  destruct (LR_whnf_facts RB) as (BL & BR & [hB hB' wBL wBR cBLR cBL cBR]).
  pose proof (whredL_conv (LRne_ l neA)) as cA; cbn in cA.
  pose proof (escapeEq (LRne_ l neA)) as cAA'.
  pose proof (escapeEq RB) as cBB'.
  destruct neA as [N rA N' rA' eqN]; cbn in *.
  destruct Rt as [nt nt' rt rt' eqt]; cbn in *.
  assert (wN : whne N) by now eapply convneu_whne.
  assert (wN' : whne N') by (eapply convneu_whne; now symmetry).
  assert (cNN' : [Γ |- N ≅ N']) by now eapply neu_conv_ty.
  assert (cA' : [Γ |- A' ≅ N']) by (etransitivity; [symmetry; exact cAA'|]; etransitivity; [exact cA|exact cNN']).
  assert (heN : [Γ |- e : tPrf (tEqTy N BL)])
    by (eapply ty_eqTy_whnf_ne; tea; now eapply neu_refl_l).
  assert (heN' : [Γ |- e' : tPrf (tEqTy N' BR)])
    by (eapply ty_eqTy_whnf_ne; tea; now eapply neu_refl_r).
  assert (wtBL : [Γ |- BL]) by exact (tyr_wf_r hB).
  assert (wtBR : [Γ |- BR]) by exact (tyr_wf_r hB').
  assert (wtN : [Γ |- N]) by exact (tyr_wf_r rA).
  assert (wtN' : [Γ |- N']) by exact (tyr_wf_r rA').
  assert (ht : [Γ |- t : A]) by (eapply ty_conv; [exact (tmr_wf_l rt)|now symmetry]).
  assert (ht' : [Γ |- t' : A']) by (eapply ty_conv; [exact (tmr_wf_l rt')|]; etransitivity; [exact cNN'|now symmetry]).
  assert (rL : [Γ |- tCast A B e t ⤳* tCast N BL e nt : B]).
  { etransitivity; [eapply redtm_cast_whnf; tea; now constructor|].
    eapply (redtm_conv (A := BL)); [|now symmetry].
    eapply redtm_castNe; tea; exact (tmr_wf_red rt). }
  assert (rR : [Γ |- tCast A' B' e' t' ⤳* tCast N' BR e' nt' : B']).
  { etransitivity; [eapply redtm_cast_whnf; tea; now constructor|].
    eapply (redtm_conv (A := BR)); [|now symmetry].
    eapply redtm_castNe; tea.
    eapply redtm_conv; [exact (tmr_wf_red rt')|exact cNN']. }
  assert (wnt : whne nt) by now eapply convneu_whne.
  assert (wnt' : whne nt') by (eapply convneu_whne; now symmetry).
  assert (hnt : [Γ |- nt : N]) by exact (tmr_wf_r rt).
  assert (hnt' : [Γ |- nt' : N']) by (eapply ty_conv; [exact (tmr_wf_r rt')|exact cNN']).
  assert (cBLB : [Γ |- BL ≅ B]) by now symmetry.
  assert (cBRB : [Γ |- BR ≅ B]) by (etransitivity; [symmetry; exact cBR|now symmetry]).
  eapply redSubstTmEq; [|exact rL|exact rR].
  eapply reflectLR.
  - eapply ty_conv; [now eapply ty_cast|exact cBLB].
  - eapply ty_conv; [now eapply ty_cast|exact cBRB].
  - eapply convneu_conv; [|exact cBLB].
    eapply convneu_castL; tea; now eapply whne_cast_ne_src.
Qed.

(** ** A cast from a type former to a neutral type is neutral. *)
Lemma castNeR {Γ l A A' B B' AL AR} (RA : [Γ ||-<l> A ≅ A']) (neB : [Γ ||-ne B ≅ B']) :
  [Γ |- A :⤳*: AL] -> [Γ |- A' :⤳*: AR] -> isHeadType AL -> isHeadType AR ->
  [Γ |- A ≅ AL] -> [Γ |- A' ≅ AR] -> [Γ |- AL ≅ AR] ->
  castRedStmt RA (LRne_ l neB).
Proof.
  intros hA hA' wA wA' cA cA' cAA e e' t t' he he' Rt.
  pose proof (escapeTm RA Rt) as (ht & ht0 & ctt).
  pose proof (escapeEq RA) as cAA'.
  pose proof (whredL_conv (LRne_ l neB)) as cB; cbn in cB.
  pose proof (escapeEq (LRne_ l neB)) as cBB'.
  destruct neB as [N rB N' rB' eqN]; cbn in cB.
  assert (wN : whne N) by now eapply convneu_whne.
  assert (wN' : whne N') by (eapply convneu_whne; now symmetry).
  assert (cNN' : [Γ |- N ≅ N']) by now eapply neu_conv_ty.
  assert (cB' : [Γ |- B' ≅ N']) by (etransitivity; [symmetry; exact cBB'|]; etransitivity; [exact cB|exact cNN']).
  assert (ht' : [Γ |- t' : A']) by (eapply ty_conv; [exact ht0|exact cAA']).
  assert (heN : [Γ |- e : tPrf (tEqTy AL N)]) by now eapply ty_eqTy_whnf_head.
  assert (heN' : [Γ |- e' : tPrf (tEqTy AR N')]) by now eapply ty_eqTy_whnf_head.
  assert (rL : [Γ |- tCast A B e t ⤳* tCast AL N e t : B])
    by (eapply redtm_cast_whnf; tea; now eapply isHeadType_isType).
  assert (rR : [Γ |- tCast A' B' e' t' ⤳* tCast AR N' e' t' : B'])
    by (eapply redtm_cast_whnf; tea; now eapply isHeadType_isType).
  assert (cNB : [Γ |- N ≅ B]) by now symmetry.
  assert (cN'B : [Γ |- N' ≅ B]) by (etransitivity; [symmetry; exact cNN'|exact cNB]).
  assert (htL : [Γ |- t : AL]) by now eapply ty_conv.
  assert (htR : [Γ |- t' : AR]) by now eapply ty_conv.
  eapply redSubstTmEq; [|exact rL|exact rR].
  eapply reflectLR.
  - eapply ty_conv; [eapply ty_cast; tea|exact cNB]; exact (tyr_wf_r hA) + exact (tyr_wf_r rB).
  - eapply ty_conv; [eapply ty_cast; tea|exact cN'B]; exact (tyr_wf_r hA') + exact (tyr_wf_r rB').
  - eapply convneu_conv; [|exact cNB].
    eapply convneu_castR; tea.
    + exact (tyr_wf_r hA).
    + exact (tyr_wf_r rB).
    + now eapply convtm_conv.
Qed.

(** ** A cast between type formers with different heads is neutral. *)
Lemma castHeadNeq {Γ l A A' B B' AL AR BL BR} (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B']) :
  [Γ |- A :⤳*: AL] -> [Γ |- A' :⤳*: AR] -> isHeadType AL -> isHeadType AR ->
  [Γ |- A ≅ AL] -> [Γ |- A' ≅ AR] -> [Γ |- AL ≅ AR] ->
  [Γ |- B :⤳*: BL] -> [Γ |- B' :⤳*: BR] -> isHeadType BL -> isHeadType BR ->
  [Γ |- B ≅ BL] -> [Γ |- B' ≅ BR] -> [Γ |- BL ≅ BR] ->
  head_eqb AL BL = false -> head_eqb AR BR = false ->
  castRedStmt RA RB.
Proof.
  intros hA hA' wA wA' cA cA' cAA hB hB' wB wB' cB cB' cBB hd hd' e e' t t' he he' Rt.
  pose proof (escapeTm RA Rt) as (ht & ht0 & ctt).
  pose proof (escapeEq RA) as cAA'.
  assert (ht' : [Γ |- t' : A']) by (eapply ty_conv; [exact ht0|exact cAA']).
  assert (heN : [Γ |- e : tPrf (tEqTy AL BL)]) by now eapply ty_eqTy_whnf_head.
  assert (heN' : [Γ |- e' : tPrf (tEqTy AR BR)]) by now eapply ty_eqTy_whnf_head.
  assert (rL : [Γ |- tCast A B e t ⤳* tCast AL BL e t : B])
    by (eapply redtm_cast_whnf; tea; now eapply isHeadType_isType).
  assert (rR : [Γ |- tCast A' B' e' t' ⤳* tCast AR BR e' t' : B'])
    by (eapply redtm_cast_whnf; tea; now eapply isHeadType_isType).
  pose proof (escapeEq RB) as cBB'.
  assert (cBLB : [Γ |- BL ≅ B]) by now symmetry.
  assert (cBRB : [Γ |- BR ≅ B]) by (etransitivity; [symmetry; exact cB'|]; now symmetry).
  assert (htL : [Γ |- t : AL]) by now eapply ty_conv.
  assert (htR : [Γ |- t' : AR]) by now eapply ty_conv.
  eapply redSubstTmEq; [|exact rL|exact rR].
  eapply reflectLR.
  - eapply ty_conv; [eapply ty_cast; tea|exact cBLB]; exact (tyr_wf_r hA) + exact (tyr_wf_r hB).
  - eapply ty_conv; [eapply ty_cast; tea|exact cBRB]; exact (tyr_wf_r hA') + exact (tyr_wf_r hB').
  - eapply convneu_conv; [|exact cBLB].
    eapply convneu_castHead; tea.
    + exact (tyr_wf_r hA).
    + exact (tyr_wf_r hB).
    + now eapply convtm_conv.
Qed.

(** ** A cast between two types reducing to the same sort ([U], [ℕ], [Empty], [Prop]) reduces to
  its argument. *)
Lemma castSameSort {Γ l A A' B B' S} (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B'])
  (RAB : [Γ ||-<l> A ≅ B]) :
  isHeadType S ->
  [Γ |- A :⤳*: S] -> [Γ |- A' :⤳*: S] -> [Γ |- B :⤳*: S] -> [Γ |- B' :⤳*: S] ->
  [Γ |- A ≅ S] -> [Γ |- B ≅ S] ->
  (forall e t, [Γ |- e : tPrf (tEqTy S S)] -> [Γ |- t : S] -> [Γ |- tCast S S e t ⤳* t : S]) ->
  castRedStmt RA RB.
Proof.
  intros wS hA hA' hB hB' cA cB hred e e' t t' he he' Rt.
  pose proof (escapeTm RA Rt) as (ht & ht0 & ctt).
  pose proof (escapeEq RA) as cAA'.
  pose proof (escapeEq RB) as cBB'.
  assert (cA' : [Γ |- A' ≅ S]) by (etransitivity; [symmetry; exact cAA'|exact cA]).
  assert (cB' : [Γ |- B' ≅ S]) by (etransitivity; [symmetry; exact cBB'|exact cB]).
  assert (ht' : [Γ |- t' : A']) by (eapply ty_conv; [exact ht0|exact cAA']).
  assert (rL : [Γ |- tCast A B e t ⤳* t : B]).
  { etransitivity; [eapply redtm_cast_whnf; tea; now eapply isHeadType_isType|].
    eapply (redtm_conv (A := S)); [|now symmetry].
    eapply hred; [exact (ty_eqTy_whnf_head hA hB wS he)|now eapply ty_conv]. }
  assert (rR : [Γ |- tCast A' B' e' t' ⤳* t' : B']).
  { etransitivity; [eapply redtm_cast_whnf; tea; now eapply isHeadType_isType|].
    eapply (redtm_conv (A := S)); [|now symmetry].
    eapply hred; [exact (ty_eqTy_whnf_head hA' hB' wS he')|now eapply ty_conv]. }
  eapply redSubstTmEq; [|exact rL|exact rR].
  exact (irrLRConv RAB RA RB Rt).
Qed.

Lemma castU {Γ l A A' B B'} (hA : [Γ ||-U<l> A ≅ A']) (hB : [Γ ||-U<l> B ≅ B']) :
  castRedStmt (LRU_ hA) (LRU_ hB).
Proof.
  assert (RAB : [Γ ||-<l> A ≅ B]).
  { apply LRU_; destruct hA as [? lt rA _], hB as [? _ rB _]; econstructor; [exact lt|exact rA|exact rB]. }
  pose proof (whredL_conv (LRU_ hA)) as cA; cbn in cA.
  pose proof (whredL_conv (LRU_ hB)) as cB; cbn in cB.
  eapply (castSameSort _ _ RAB); tea.
  - constructor.
  - exact (URedTy.redL hA).
  - exact (URedTy.redR hA).
  - exact (URedTy.redL hB).
  - exact (URedTy.redR hB).
  - intros; now eapply redtm_castUniv.
Qed.

Lemma castNat {Γ l A A' B B'} (hA : [Γ ||-Nat A ≅ A']) (hB : [Γ ||-Nat B ≅ B']) :
  castRedStmt (LRNat_ l hA) (LRNat_ l hB).
Proof.
  assert (RAB : [Γ ||-<l> A ≅ B]).
  { apply LRNat_; destruct hA as [rA _], hB as [rB _]; econstructor; [exact rA|exact rB]. }
  pose proof (whredL_conv (LRNat_ l hA)) as cA; cbn in cA.
  pose proof (whredL_conv (LRNat_ l hB)) as cB; cbn in cB.
  eapply (castSameSort _ _ RAB); tea.
  - constructor.
  - exact (NatRedTy.redL hA).
  - exact (NatRedTy.redR hA).
  - exact (NatRedTy.redL hB).
  - exact (NatRedTy.redR hB).
  - intros; now eapply redtm_castNat.
Qed.

Lemma castEmpty {Γ l A A' B B'} (hA : [Γ ||-Empty A ≅ A']) (hB : [Γ ||-Empty B ≅ B']) :
  castRedStmt (LREmpty_ l hA) (LREmpty_ l hB).
Proof.
  assert (RAB : [Γ ||-<l> A ≅ B]).
  { apply LREmpty_; destruct hA as [rA _], hB as [rB _]; econstructor; [exact rA|exact rB]. }
  pose proof (whredL_conv (LREmpty_ l hA)) as cA; cbn in cA.
  pose proof (whredL_conv (LREmpty_ l hB)) as cB; cbn in cB.
  eapply (castSameSort _ _ RAB); tea.
  - constructor.
  - exact (EmptyRedTy.redL hA).
  - exact (EmptyRedTy.redR hA).
  - exact (EmptyRedTy.redL hB).
  - exact (EmptyRedTy.redR hB).
  - intros; now eapply redtm_castEmpty.
Qed.

Lemma castPropSort {Γ l A A' B B'} (hA : [Γ ||-Prop A ≅ A']) (hB : [Γ ||-Prop B ≅ B']) :
  castRedStmt (LRPropSort_ l hA) (LRPropSort_ l hB).
Proof.
  assert (RAB : [Γ ||-<l> A ≅ B]).
  { apply LRPropSort_; destruct hA as [rA _], hB as [rB _]; econstructor; [exact rA|exact rB]. }
  pose proof (whredL_conv (LRPropSort_ l hA)) as cA; cbn in cA.
  pose proof (whredL_conv (LRPropSort_ l hB)) as cB; cbn in cB.
  eapply (castSameSort _ _ RAB); tea.
  - constructor.
  - exact (PropRedTy.redL hA).
  - exact (PropRedTy.redR hA).
  - exact (PropRedTy.redL hB).
  - exact (PropRedTy.redR hB).
  - intros; now eapply redtm_castProp.
Qed.

(** ** A cast between proof types reduces to the proof transported along the first half of the
  equivalence; any two such proofs are related. *)
Lemma ty_castPrf_reduct {Γ P Q e t} :
  [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
  [Γ |- e : tPrf (eqTyRed (tPrf P) (tPrf Q))] -> [Γ |- t : tPrf P] ->
  [Γ |- tPapp (pFst (pImp P Q) (pImp Q P) e) t : tPrf Q].
Proof.
  intros hP hQ he ht.
  change (eqTyRed (tPrf P) (tPrf Q)) with (pAnd (pImp P Q) (pImp Q P)) in he.
  eapply (gobs_papp_imp hP hQ); [|exact ht].
  exact (gobs_pFst (gobs_pImp hP hQ) (gobs_pImp hQ hP) he).
Qed.

Lemma redtm_castPrf_full {Γ A B P Q e t} :
  [Γ |- A :⤳*: tPrf P] -> [Γ |- A ≅ tPrf P] -> [Γ |- B :⤳*: tPrf Q] -> [Γ |- B ≅ tPrf Q] ->
  [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- t : A] ->
  [Γ |- tCast A B e t :⤳*: tPapp (pFst (pImp P Q) (pImp Q P) e) t : tPrf Q].
Proof.
  intros hA cA hB cB hP hQ he ht.
  assert (ht' : [Γ |- t : tPrf P]) by now eapply ty_conv.
  assert (he' : [Γ |- e : tPrf (tEqTy (tPrf P) (tPrf Q))]) by (eapply ty_eqTy_whnf_head; tea; constructor).
  assert (hr : [Γ |- tPapp (pFst (pImp P Q) (pImp Q P) e) t : tPrf Q]).
  { eapply ty_castPrf_reduct; tea; eapply ty_eqTy_red_head; tea; constructor. }
  split; [exact hr|].
  eapply redtm_conv; [|exact cB].
  etransitivity; [eapply redtm_cast_whnf; tea; constructor|].
  eapply redtm_conv; [|symmetry; exact cB].
  now eapply redtm_castPrf.
Qed.

Lemma castPrf {Γ l A A' B B'} (hA : [Γ ||-Prf A ≅ A']) (hB : [Γ ||-Prf B ≅ B']) :
  castRedStmt (LRPrf_ l hA) (LRPrf_ l hB).
Proof.
  intros e e' t t' he he' Rt.
  pose proof (escapeTm (LRPrf_ l hA) Rt) as (ht & ht0 & ctt).
  pose proof (escapeEq (LRPrf_ l hA)) as cAA'.
  pose proof (escapeEq (LRPrf_ l hB)) as cBB'.
  pose proof (whredL_conv (LRPrf_ l hA)) as cA; cbn in cA.
  pose proof (whredL_conv (LRPrf_ l hB)) as cB; cbn in cB.
  destruct hA as [PA PA' rA rA' wPA wPA' ePA], hB as [PB PB' rB rB' wPB wPB' ePB]; cbn in cA, cB.
  assert (cPA : [Γ |- tPrf PA ≅ tPrf PA']) by (eapply convty_term, convtm_prf; exact ePA).
  assert (cPB : [Γ |- tPrf PB ≅ tPrf PB']) by (eapply convty_term, convtm_prf; exact ePB).
  assert (cA' : [Γ |- A' ≅ tPrf PA'])
    by (etransitivity; [symmetry; exact cAA'|]; etransitivity; [exact cA|exact cPA]).
  assert (cB' : [Γ |- B' ≅ tPrf PB'])
    by (etransitivity; [symmetry; exact cBB'|]; etransitivity; [exact cB|exact cPB]).
  assert (ht' : [Γ |- t' : A']) by (eapply ty_conv; [exact ht0|exact cAA']).
  pose proof (redtm_castPrf_full rA cA rB cB wPA wPB he ht) as hL.
  pose proof (redtm_castPrf_full rA' cA' rB' cB' wPA' wPB' he' ht') as hR.
  exists (tPapp (pFst (pImp PA PB) (pImp PB PA) e) t) (tPapp (pFst (pImp PA' PB') (pImp PB' PA') e') t'); cbn.
  - exact hL.
  - destruct hR as [hR1 hR2]; split.
    + eapply ty_conv; [exact hR1|now symmetry].
    + eapply redtm_conv; [exact hR2|now symmetry].
  - constructor.
  - constructor.
  - intros h; inversion h.
  - intros h; inversion h.
Qed.

End CastHelpers.
