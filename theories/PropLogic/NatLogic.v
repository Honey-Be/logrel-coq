(** * Stage J7: arithmetic facts in J's logic

    The facts about ℕ that stage I proved in its logic layer, here as J proofs:
    - [prov_zero_neq_succ]: [0 ≠ S n] (large elimination into [Prop] by [pnrec]),
    - [prov_succ_inj]: [S a = S b → a = b] (congruence along the predecessor),
    - [prov_nat_eq_dec]: equality of natural numbers is decidable in the intuitionistic
      layer, [∀n m. n = m ∨ n ≠ m], by induction on [n] and case analysis on [m]
      ([prov_natCase]). *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties
  SubstConsequences LogRelConsequences.
From LogRel.PropLogic Require Import Connectives Rules.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel.

Lemma succ_ren x (ρ : nat -> nat) : (tSucc x)⟨ρ⟩ = tSucc x⟨ρ⟩.
Proof. reflexivity. Qed.

(** ** Zero is not a successor *)

Theorem prov_zero_neq_succ Γ n : [Γ |- n : tNat] -> Prov Γ (pNot (pEq tNat tZero (tSucc n))).
Proof.
  intros hn; pose proof (wfc_ty hn) as hΓ.
  pose proof (wfTypeNat hΓ) as hN; pose proof (wfTermZero hΓ) as h0.
  pose proof (wfTermSucc hn) as h1.
  pose proof (ty_pEq _ _ _ _ hN h0 h1) as hE; pose proof (wfTypePrf hE) as hE'.
  apply imp_intro; [exact hE|exact (ty_pFalse _ hΓ)|].
  pose proof (wfc_cons hΓ hE') as hΓ'.
  pose proof (wfTypeNat hΓ') as hN'; pose proof (wfTermZero hΓ') as h0'.
  pose proof (ty_wk1 _ _ _ _ hE' hn) as hn'; pose proof (wfTermSucc hn') as h1'.
  pose proof (prov_hyp _ _ hE) as e; rewrite pEq_ren in e.
  change (Prov (Γ,, tPrf (pEq tNat tZero (tSucc n))) (pEq tNat tZero (tSucc n⟨↑⟩))) in e.
  pose proof (ty_isZeroStep _ hΓ') as hst; pose proof (ty_pTrue _ hΓ') as hT.
  pose proof (wft_nat1 _ hΓ') as hΓ'N.
  assert (hM : [Γ,, tPrf (pEq tNat tZero (tSucc n)),, tNat |- pnrec pTrue isZeroStep (tRel 0) : tProp])
    by exact (ty_pnrec _ _ _ _ (ty_pTrue _ hΓ'N) (ty_isZeroStep _ hΓ'N) (ty_var0 hN')).
  assert (m0 : Prov (Γ,, tPrf (pEq tNat tZero (tSucc n))) (pnrec pTrue isZeroStep (tRel 0))[tZero..])
    by exact (prov_conv _ _ _ (TermSym (pnrec_zero _ _ _ hT hst)) (true_intro _ hΓ')).
  pose proof (eq_subst _ tNat _ tZero (tSucc n⟨↑⟩) hN' hM h0' h1' e m0) as m1.
  assert (hR : [Γ,, tPrf (pEq tNat tZero (tSucc n)) |- pnrec pTrue isZeroStep n⟨↑⟩ : tProp])
    by exact (ty_pnrec _ _ _ _ hT hst hn').
  pose proof (wfTypeProp hΓ') as hp'.
  assert (b1 : [Γ,, tPrf (pEq tNat tZero (tSucc n)) |- tApp pg isZeroStep n⟨↑⟩ ≅ tLambda pg tProp pFalse : tProd pg tProp tProp])
    by exact (TermBRed hN' (wfTermLam (gr := pg) (wfTypeProp hΓ'N) (ty_pFalse _ (wfc_cons hΓ'N (wfTypeProp hΓ'N)))) hn').
  pose proof (TermAppCong b1 (TermRefl hR)) as b2.
  pose proof (TermBRed (gr := pg) hp' (ty_pFalse _ (wfc_cons hΓ' hp')) hR) as b3.
  pose proof (TermTrans (pnrec_succ _ _ _ _ hT hst hn') (TermTrans b2 b3)) as c.
  exact (prov_conv _ _ _ c m1).
Qed.

(** ** The successor is injective *)

Definition predStep : term := tLambda pg tNat (tLambda pg tNat (tRel 1)).
Definition tPred (x : term) : term := tNatElim pg pg tNat tZero predStep x.

Lemma ty_predStep Γ : [|- Γ] -> [Γ |- predStep : elimSuccHypTy pg pg tNat].
Proof.
  intros hΓ; pose proof (wft_nat1 _ hΓ) as hΓN; pose proof (wft_nat1 _ hΓN) as hΓNN.
  exact (wfTermLam (gr := pg) (wfTypeNat hΓ) (wfTermLam (gr := pg) (wfTypeNat hΓN)
    (ty_var hΓNN (in_there _ _ _ _ (in_here _ _))))).
Qed.

Lemma ty_tPred Γ x : [Γ |- x : tNat] -> [Γ |- tPred x : tNat].
Proof.
  intros hx; pose proof (wfc_ty hx) as hΓ.
  exact (wfTermNatElim (P := tNat) (wfTypeNat (wft_nat1 _ hΓ)) (wfTermZero hΓ) (ty_predStep _ hΓ) hx).
Qed.

Lemma tPred_succ Γ x : [Γ |- x : tNat] -> [Γ |- tPred (tSucc x) ≅ x : tNat].
Proof.
  intros hx; pose proof (wfc_ty hx) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  pose proof (wft_nat1 _ hΓ) as hΓN; pose proof (wft_nat1 _ hΓN) as hΓNN.
  pose proof (TermNatElimSucc (P := tNat) (wfTypeNat hΓN) (wfTermZero hΓ) (ty_predStep _ hΓ) hx) as c1.
  assert (hl : [Γ,, tNat |- tLambda pg tNat (tRel 1) : tProd pg tNat tNat])
    by exact (wfTermLam (gr := pg) (wfTypeNat hΓN) (ty_var hΓNN (in_there _ _ _ _ (in_here _ _)))).
  assert (b1 : [Γ |- tApp pg predStep x ≅ tLambda pg tNat x⟨↑⟩ : tProd pg tNat tNat])
    by exact (TermBRed hN hl hx).
  pose proof (TermAppCong b1 (TermRefl (ty_tPred _ _ hx))) as b2.
  pose proof (TermBRed (gr := pg) hN (ty_wk1 _ _ _ _ hN hx) (ty_tPred _ _ hx)) as b3.
  rewrite !shift_subst1 in b3.
  exact (TermTrans c1 (TermTrans b2 b3)).
Qed.

Theorem prov_succ_inj Γ a b : [Γ |- a : tNat] -> [Γ |- b : tNat] ->
  Prov Γ (pEq tNat (tSucc a) (tSucc b)) -> Prov Γ (pEq tNat a b).
Proof.
  intros ha hb e; pose proof (wfc_ty ha) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  pose proof (wfTermSucc ha) as hSa; pose proof (wfTermSucc hb) as hSb.
  pose proof (ty_tPred _ _ hSa) as hPa; pose proof (ty_tPred _ _ hSb) as hPb.
  assert (hf : [Γ,, tNat |- tPred (tRel 0) : tNat⟨↑⟩]) by exact (ty_tPred _ _ (ty_var0 hN)).
  pose proof (eq_cong _ tNat tNat (tPred (tRel 0)) (tSucc a) (tSucc b) hN hN hf hPa hSa hSb e) as c.
  change (Prov Γ (pEq tNat (tPred (tSucc a)) (tPred (tSucc b)))) in c.
  pose proof (eq_of_conv _ _ _ _ hN hPa ha (tPred_succ _ _ ha)) as da.
  pose proof (eq_of_conv _ _ _ _ hN hPb hb (tPred_succ _ _ hb)) as db.
  pose proof (eq_sym _ _ _ _ hN hPa ha da) as da'.
  exact (eq_trans _ _ _ _ _ hN ha hPb hb (eq_trans _ _ _ _ _ hN ha hPa hPb da' c) db).
Qed.

(** ** Decidable equality of natural numbers *)

(** [x = y ∨ x ≠ y] *)
Definition pDec (x y : term) : term := pOr (pEq tNat x y) (pNot (pEq tNat x y)).

Lemma pDec_ren x y (ρ : nat -> nat) : (pDec x y)⟨ρ⟩ = pDec x⟨ρ⟩ y⟨ρ⟩.
Proof. unfold pDec; now rewrite pOr_ren, pNot_ren, pEq_ren. Qed.

Lemma ty_pDec Γ x y : [Γ |- x : tNat] -> [Γ |- y : tNat] -> [Γ |- pDec x y : tProp].
Proof.
  intros hx hy; pose proof (wfTypeNat (wfc_ty hx)) as hN.
  pose proof (ty_pEq _ _ _ _ hN hx hy) as hE; exact (ty_pOr _ _ _ hE (ty_pNot _ _ hE)).
Qed.

Lemma dec_zero_zero Γ : [|- Γ] -> Prov Γ (pDec tZero tZero).
Proof.
  intros hΓ; pose proof (wfTypeNat hΓ) as hN; pose proof (wfTermZero hΓ) as h0.
  pose proof (ty_pEq _ _ _ _ hN h0 h0) as hE.
  exact (or_intro1 _ _ _ hE (ty_pNot _ _ hE) (eq_refl_prov _ _ _ hN h0)).
Qed.

Lemma dec_zero_succ Γ x : [Γ |- x : tNat] -> Prov Γ (pDec tZero (tSucc x)).
Proof.
  intros hx; pose proof (wfc_ty hx) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  pose proof (ty_pEq _ _ _ _ hN (wfTermZero hΓ) (wfTermSucc hx)) as hE.
  exact (or_intro2 _ _ _ hE (ty_pNot _ _ hE) (prov_zero_neq_succ _ _ hx)).
Qed.

Lemma dec_succ_zero Γ x : [Γ |- x : tNat] -> Prov Γ (pDec (tSucc x) tZero).
Proof.
  intros hx; pose proof (wfc_ty hx) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  pose proof (ty_pEq _ _ _ _ hN (wfTermSucc hx) (wfTermZero hΓ)) as hE.
  apply (or_intro2 _ _ _ hE (ty_pNot _ _ hE)).
  apply imp_intro; [exact hE|exact (ty_pFalse _ hΓ)|].
  pose proof (wfTypePrf hE) as hE'; pose proof (wfc_cons hΓ hE') as hΓ1.
  pose proof (wfTypeNat hΓ1) as hN1; pose proof (wfTermZero hΓ1) as h01.
  pose proof (ty_wk1 _ _ _ _ hE' hx) as hx1; pose proof (wfTermSucc hx1) as hSx1.
  pose proof (prov_hyp _ _ hE) as e; rewrite pEq_ren, succ_ren in e.
  pose proof (eq_sym _ _ _ _ hN1 hSx1 h01 e) as e'.
  pose proof (ty_pEq _ _ _ _ hN1 h01 hSx1) as hE1.
  exact (imp_elim _ _ _ hE1 (ty_pFalse _ hΓ1) (prov_zero_neq_succ _ _ hx1) e').
Qed.

Lemma dec_succ Γ x y : [Γ |- x : tNat] -> [Γ |- y : tNat] -> Prov Γ (pDec x y) ->
  Prov Γ (pDec (tSucc x) (tSucc y)).
Proof.
  intros hx hy d; pose proof (wfc_ty hx) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  pose proof (ty_pEq _ _ _ _ hN hx hy) as hE; pose proof (ty_pNot _ _ hE) as hNE.
  pose proof (ty_pDec _ _ _ (wfTermSucc hx) (wfTermSucc hy)) as hR.
  apply (or_elim _ _ _ _ hE hNE hR d).
  - apply imp_intro; [exact hE|exact hR|].
    rewrite pDec_ren, !succ_ren.
    pose proof (wfTypePrf hE) as hA; pose proof (wfc_cons hΓ hA) as hΓ1.
    pose proof (wfTypeNat hΓ1) as hN1.
    pose proof (ty_wk1 _ _ _ _ hA hx) as hx1; pose proof (ty_wk1 _ _ _ _ hA hy) as hy1.
    pose proof (ty_pEq _ _ _ _ hN1 (wfTermSucc hx1) (wfTermSucc hy1)) as hE1.
    apply (or_intro1 _ _ _ hE1 (ty_pNot _ _ hE1)).
    pose proof (prov_hyp _ _ hE) as e; rewrite pEq_ren in e.
    exact (eq_cong _ tNat tNat (tSucc (tRel 0)) x⟨↑⟩ y⟨↑⟩ hN1 hN1 (wfTermSucc (ty_var0 hN1))
      (wfTermSucc hx1) hx1 hy1 e).
  - apply imp_intro; [exact hNE|exact hR|].
    rewrite pDec_ren, !succ_ren.
    pose proof (wfTypePrf hNE) as hA; pose proof (wfc_cons hΓ hA) as hΓ1.
    pose proof (wfTypeNat hΓ1) as hN1.
    pose proof (ty_wk1 _ _ _ _ hA hx) as hx1; pose proof (ty_wk1 _ _ _ _ hA hy) as hy1.
    pose proof (ty_pEq _ _ _ _ hN1 (wfTermSucc hx1) (wfTermSucc hy1)) as hE1.
    apply (or_intro2 _ _ _ hE1 (ty_pNot _ _ hE1)).
    apply imp_intro; [exact hE1|exact (ty_pFalse _ hΓ1)|].
    pose proof (wfTypePrf hE1) as hB; pose proof (wfc_cons hΓ1 hB) as hΓ2.
    pose proof (wfTypeNat hΓ2) as hN2.
    pose proof (ty_wk1 _ _ _ _ hB hx1) as hx2; pose proof (ty_wk1 _ _ _ _ hB hy1) as hy2.
    pose proof (prov_hyp _ _ hE1) as e; rewrite pEq_ren, !succ_ren in e.
    pose proof (prov_wk1 _ _ _ hB (prov_hyp _ _ hNE)) as ne; rewrite !pNot_ren, !pEq_ren in ne.
    pose proof (ty_pEq _ _ _ _ hN2 hx2 hy2) as hE2.
    exact (imp_elim _ _ _ hE2 (ty_pFalse _ hΓ2) ne (prov_succ_inj _ _ _ hx2 hy2 e)).
Qed.

(** Case analysis: induction without the induction hypothesis. *)
Lemma prov_natCase Γ Q : [Γ,, tNat |- Q : tProp] -> Prov Γ Q[tZero..] ->
  Prov (Γ,, tNat) Q[tSucc (tRel 0)]⇑ -> Prov Γ (tPall tNat Q).
Proof.
  intros hQ q0 qS; pose proof (wfc_ty hQ) as hΓN.
  assert (hΓ : [|- Γ]) by (inversion hΓN; assumption).
  pose proof (wfTypeNat hΓ) as hN.
  assert (hSN : [Γ,, tNat |- tSucc (tRel 0) : tNat⟨↑⟩]) by exact (wfTermSucc (ty_var0 hN)).
  pose proof (fst (snd (typing_substmap1 Γ tNat)) _ hSN tProp _ hQ) as hS.
  apply prov_natInd; [exact hQ|exact q0|].
  apply all_intro; [exact hN|exact (ty_pImp _ _ _ hQ hS)|].
  apply imp_intro; [exact hQ|exact hS|].
  exact (prov_wk1 _ _ _ (wfTypePrf hQ) qS).
Qed.

Theorem prov_nat_eq_dec Γ : [|- Γ] -> Prov Γ (tPall tNat (tPall tNat (pDec (tRel 1) (tRel 0)))).
Proof.
  intros hΓ; pose proof (wfTypeNat hΓ) as hN; pose proof (wft_nat1 _ hΓ) as hΓN.
  pose proof (wfTypeNat hΓN) as hN1; pose proof (wft_nat1 _ hΓN) as hΓNN.
  assert (hD : [Γ,, tNat,, tNat |- pDec (tRel 1) (tRel 0) : tProp])
    by exact (ty_pDec _ _ _ (ty_var hΓNN (in_there _ _ _ _ (in_here _ _))) (ty_var0 hN1)).
  assert (hP : [Γ,, tNat |- tPall tNat (pDec (tRel 1) (tRel 0)) : tProp]) by exact (wfTermPall hN1 hD).
  apply prov_natInd; [exact hP| |].
  - change (Prov Γ (tPall tNat (pDec tZero (tRel 0)))).
    apply prov_natCase.
    + exact (ty_pDec _ _ _ (wfTermZero hΓN) (ty_var0 hN)).
    + change (Prov Γ (pDec tZero tZero)); exact (dec_zero_zero _ hΓ).
    + change (Prov (Γ,, tNat) (pDec tZero (tSucc (tRel 0)))); exact (dec_zero_succ _ _ (ty_var0 hN)).
  - assert (hS : [Γ,, tNat |- tPall tNat (pDec (tSucc (tRel 1)) (tRel 0)) : tProp]).
    { exact (wfTermPall hN1 (ty_pDec _ _ _ (wfTermSucc (ty_var hΓNN (in_there _ _ _ _ (in_here _ _)))) (ty_var0 hN1))). }
    change (Prov Γ (tPall tNat (pImp (tPall tNat (pDec (tRel 1) (tRel 0))) (tPall tNat (pDec (tSucc (tRel 1)) (tRel 0)))))).
    apply all_intro; [exact hN|exact (ty_pImp _ _ _ hP hS)|].
    apply imp_intro; [exact hP|exact hS|].
    change (Prov (Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0)))) (tPall tNat (pDec (tSucc (tRel 2)) (tRel 0)))).
    pose proof (wfc_cons hΓN (wfTypePrf hP)) as hΔ.
    pose proof (prov_hyp _ _ hP) as ih.
    change (Prov (Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0)))) (tPall tNat (pDec (tRel 2) (tRel 0)))) in ih.
    pose proof (wfTypeNat hΔ) as hNΔ; pose proof (wft_nat1 _ hΔ) as hΔN.
    pose proof (wfTypeNat hΔN) as hNΔN; pose proof (wft_nat1 _ hΔN) as hΔNN.
    assert (hn : [Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0))) |- tRel 1 : tNat])
      by exact (ty_var hΔ (in_there _ _ _ _ (in_here _ _))).
    apply prov_natCase.
    + exact (ty_pDec _ _ _ (wfTermSucc (ty_var hΔN (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _))))) (ty_var0 hNΔ)).
    + change (Prov (Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0)))) (pDec (tSucc (tRel 1)) tZero)).
      exact (dec_succ_zero _ _ hn).
    + change (Prov (Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0))),, tNat) (pDec (tSucc (tRel 2)) (tSucc (tRel 0)))).
      pose proof (prov_wk1 _ _ _ hNΔ ih) as ih1.
      change (Prov (Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0))),, tNat) (tPall tNat (pDec (tRel 3) (tRel 0)))) in ih1.
      assert (h2 : [Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0))),, tNat |- tRel 2 : tNat])
        by exact (ty_var hΔN (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _)))).
      assert (hD3 : [Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0))),, tNat,, tNat |- pDec (tRel 3) (tRel 0) : tProp])
        by exact (ty_pDec _ _ _ (ty_var hΔNN (in_there _ _ _ _ (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _))))) (ty_var0 hNΔN)).
      pose proof (all_elim _ tNat _ (tRel 0) hNΔN hD3 ih1 (ty_var0 hNΔ)) as d.
      change (Prov (Γ,, tNat,, tPrf (tPall tNat (pDec (tRel 1) (tRel 0))),, tNat) (pDec (tRel 2) (tRel 0))) in d.
      exact (dec_succ _ _ _ h2 (ty_var0 hNΔ) d).
Qed.

Print Assumptions prov_zero_neq_succ.
Print Assumptions prov_succ_inj.
Print Assumptions prov_nat_eq_dec.
