(** * Stage J7: the logic of J, derived rules

    [Prov Γ P]: a proof term [p] with [Γ ⊢ p : Prf P].  Every rule below builds the proof
    term of its conclusion from those of its premises with J's own rules ([tPlam], [tPapp],
    [natElim], conversion), so a derivation is a J term that J's checker accepts.
    - Formation of every connective ([ty_pFalse] … [ty_pLEM], [ty_pnrec]).
    - Introduction and elimination of →, ∀ (over any type: data, [Prop], families
      [A → Prop]), ⊤, ⊥, ∧, ∨, ∃, Leibniz equality (reflexivity and transport [ptr]);
      symmetry, transitivity and congruence of equality.
    - Judgmental equalities: the two computation rules of [pnrec] ([pnrec_zero],
      [pnrec_succ]), and definitional proof irrelevance ([prov_irr]): any two proofs of a
      proposition are convertible, so every β and η law for proofs holds judgmentally.
    - Induction over ℕ ([prov_natInd]).
    - Examples: [0 ≠ 1] ([prov_zero_neq_one], needs [pnrec] and transport) and
      [∀n. n + 0 = n] ([prov_plus0], needs induction). *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties
  SubstConsequences LogRelConsequences.
From LogRel.PropLogic Require Import Connectives.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel.

Lemma ty_subst1 Γ A a t T : [Γ |- a : A] -> [Γ,, A |- t : T] -> [Γ |- t[a..] : T[a..]].
Proof. intros ha ht; exact (fst (snd (typing_subst1 Γ A)) a ha T t ht). Qed.

Definition Prov (Γ : context) (P : term) : Type := ∑ p, [Γ |- p : tPrf P].

(** ** Weakening *)

Lemma ty_wk1 Γ A t T : [Γ |- A] -> [Γ |- t : T] -> [Γ,, A |- t⟨↑⟩ : T⟨↑⟩].
Proof.
  intros hA ht; rewrite <- (wk1_ren_on Γ A t), <- (wk1_ren_on Γ A T).
  apply ty_wk; [apply wfc_cons; [exact (wfc_wft hA)|exact hA]|exact ht].
Qed.

Lemma ty_wkup1 Γ A B t T : [Γ |- A] -> [Γ |- B] -> [Γ,, B |- t : T] ->
  [Γ,, A,, B⟨↑⟩ |- t⟨upRen_term_term ↑⟩ : T⟨upRen_term_term ↑⟩].
Proof.
  intros hA hB ht.
  assert (hΓA : [|- Γ,, A]) by (apply wfc_cons; [exact (wfc_wft hA)|exact hA]).
  assert (hc : [|- Γ,, A,, B⟨@wk1 Γ A⟩]) by (apply wfc_cons; [exact hΓA|exact (wft_wk _ hΓA hB)]).
  pose proof (ty_wk (wk_up B (@wk1 Γ A)) hc ht) as h.
  rewrite !wk_up_wk1_ren_on, wk1_ren_on in h; exact h.
Qed.

Lemma conv_wk1 Γ A t u T : [Γ |- A] -> [Γ |- t ≅ u : T] -> [Γ,, A |- t⟨↑⟩ ≅ u⟨↑⟩ : T⟨↑⟩].
Proof.
  intros hA h; rewrite <- (wk1_ren_on Γ A t), <- (wk1_ren_on Γ A u), <- (wk1_ren_on Γ A T).
  exact (snd (snd (snd (snd typing_wk))) Γ T t u h _ (@wk1 Γ A) (wfc_cons (wfc_wft hA) hA)).
Qed.

Lemma ty_prop_wk1 Γ A P : [Γ |- A] -> [Γ |- P : tProp] -> [Γ,, A |- P⟨↑⟩ : tProp].
Proof. intros hA hP; exact (ty_wk1 _ _ _ _ hA hP). Qed.

Lemma ty_rel0_prop Γ : [|- Γ] -> [Γ,, tProp |- tRel 0 : tProp].
Proof. intros h; exact (ty_var0 (wfTypeProp h)). Qed.

(** ** Formation *)

Lemma ty_pFalse Γ : [|- Γ] -> [Γ |- pFalse : tProp].
Proof. intros h; exact (wfTermPall (wfTypeProp h) (ty_rel0_prop _ h)). Qed.

Lemma ty_pImp Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pImp P Q : tProp].
Proof. intros hP hQ; exact (wfTermPall (wfTypePrf hP) (ty_prop_wk1 _ _ _ (wfTypePrf hP) hQ)). Qed.

Lemma ty_pTrue Γ : [|- Γ] -> [Γ |- pTrue : tProp].
Proof.
  intros h; pose proof (ty_rel0_prop _ h) as hX.
  exact (wfTermPall (wfTypeProp h) (ty_pImp _ _ _ hX hX)).
Qed.

Lemma ty_pNot Γ P : [Γ |- P : tProp] -> [Γ |- pNot P : tProp].
Proof. intros hP; exact (ty_pImp _ _ _ hP (ty_pFalse _ (wfc_ty hP))). Qed.

Lemma ty_pAnd Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pAnd P Q : tProp].
Proof.
  intros hP hQ; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  exact (wfTermPall hp (ty_pImp _ _ _ (ty_pImp _ _ _ hP1 (ty_pImp _ _ _ hQ1 hX)) hX)).
Qed.

Lemma ty_pOr Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pOr P Q : tProp].
Proof.
  intros hP hQ; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  exact (wfTermPall hp (ty_pImp _ _ _ (ty_pImp _ _ _ hP1 hX) (ty_pImp _ _ _ (ty_pImp _ _ _ hQ1 hX) hX))).
Qed.

Lemma ty_pEx Γ A P : [Γ |- A] -> [Γ,, A |- P : tProp] -> [Γ |- pEx A P : tProp].
Proof.
  intros hA hP; pose proof (wfc_wft hA) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (wft_wk1 hp hA) as hA1.
  pose proof (ty_wkup1 _ _ _ _ _ hp hA hP) as hP1.
  pose proof (ty_prop_wk1 _ _ _ hA1 hX) as hX1.
  exact (wfTermPall hp (ty_pImp _ _ _ (wfTermPall hA1 (ty_pImp _ _ _ hP1 hX1)) hX)).
Qed.

Lemma wft_pred Γ A : [Γ |- A] -> [Γ |- tProd pg A tProp].
Proof. intros hA; apply wft_prod; [exact hA|exact (wfTypeProp (wfc_cons (wfc_wft hA) hA))]. Qed.

Lemma ty_app_pred Γ A X z : [Γ |- A] -> [Γ |- X : tProd pg A tProp] -> [Γ |- z : A] ->
  [Γ |- tApp pg X z : tProp].
Proof. intros hA hX hz; exact (ty_simple_app (B := tProp) hA (wfTypeProp (wfc_wft hA)) hX hz). Qed.

Lemma ty_pEq Γ A x y : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> [Γ |- pEq A x y : tProp].
Proof.
  intros hA hx hy; pose proof (wft_pred _ _ hA) as hK.
  pose proof (ty_var0 hK) as hf; pose proof (wft_wk1 hK hA) as hA1.
  exact (wfTermPall hK (ty_pImp _ _ _ (ty_app_pred _ _ _ _ hA1 hf (ty_wk1 _ _ _ _ hK hx))
    (ty_app_pred _ _ _ _ hA1 hf (ty_wk1 _ _ _ _ hK hy)))).
Qed.

Lemma ty_pLEM Γ : [|- Γ] -> [Γ |- pLEM : tProp].
Proof.
  intros h; pose proof (ty_rel0_prop _ h) as hX.
  exact (wfTermPall (wfTypeProp h) (ty_pOr _ _ _ hX (ty_pNot _ _ hX))).
Qed.

Lemma wft_nat1 Γ : [|- Γ] -> [|- Γ,, tNat].
Proof. intros h; exact (wfc_cons h (wfTypeNat h)). Qed.

Lemma ty_pnrec Γ z s n : [Γ |- z : tProp] -> [Γ |- s : elimSuccHypTy pg pg tProp] -> [Γ |- n : tNat] ->
  [Γ |- pnrec z s n : tProp].
Proof. intros hz hs hn; exact (wfTermNatElim (P := tProp) (wfTypeProp (wft_nat1 _ (wfc_ty hz))) hz hs hn). Qed.

(** The two computation rules of [pnrec], as judgmental equalities. *)
Lemma pnrec_zero Γ z s : [Γ |- z : tProp] -> [Γ |- s : elimSuccHypTy pg pg tProp] ->
  [Γ |- pnrec z s tZero ≅ z : tProp].
Proof. intros hz hs; exact (TermNatElimZero (P := tProp) (wfTypeProp (wft_nat1 _ (wfc_ty hz))) hz hs). Qed.

Lemma pnrec_succ Γ z s n : [Γ |- z : tProp] -> [Γ |- s : elimSuccHypTy pg pg tProp] -> [Γ |- n : tNat] ->
  [Γ |- pnrec z s (tSucc n) ≅ tApp pg (tApp pg s n) (pnrec z s n) : tProp].
Proof. intros hz hs hn; exact (TermNatElimSucc (P := tProp) (wfTypeProp (wft_nat1 _ (wfc_ty hz))) hz hs hn). Qed.

(** ** Proofs *)

Lemma prov_hyp Γ P : [Γ |- P : tProp] -> Prov (Γ,, tPrf P) P⟨↑⟩.
Proof. intros hP; exists (tRel 0); exact (ty_var0 (wfTypePrf hP)). Qed.

Lemma prov_wk1 Γ A P : [Γ |- A] -> Prov Γ P -> Prov (Γ,, A) P⟨↑⟩.
Proof. intros hA [p hp]; exists p⟨↑⟩; exact (ty_wk1 _ _ _ _ hA hp). Qed.

Lemma prov_conv Γ P Q : [Γ |- P ≅ Q : tProp] -> Prov Γ P -> Prov Γ Q.
Proof. intros e [p hp]; exists p; exact (wfTermConv hp (TypePrfCong e)). Qed.

(** Definitional proof irrelevance. *)
Lemma prov_irr Γ P p q : [Γ |- P : tProp] -> [Γ |- p : tPrf P] -> [Γ |- q : tPrf P] -> [Γ |- p ≅ q : tPrf P].
Proof. intros hP hp hq; exact (TermProofIrr hP hp hq). Qed.

Lemma all_intro Γ A B : [Γ |- A] -> [Γ,, A |- B : tProp] -> Prov (Γ,, A) B -> Prov Γ (tPall A B).
Proof. intros hA hB [p hp]; exists (tPlam A p); exact (wfTermPlam hA hB hp). Qed.

Lemma all_elim Γ A B a : [Γ |- A] -> [Γ,, A |- B : tProp] -> Prov Γ (tPall A B) -> [Γ |- a : A] ->
  Prov Γ B[a..].
Proof. intros hA hB [f hf] ha; exists (tPapp f a); exact (wfTermPapp hA hB hf ha). Qed.

Lemma imp_intro Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov (Γ,, tPrf P) Q⟨↑⟩ ->
  Prov Γ (pImp P Q).
Proof. intros hP hQ h; exact (all_intro _ _ _ (wfTypePrf hP) (ty_prop_wk1 _ _ _ (wfTypePrf hP) hQ) h). Qed.

Lemma imp_elim Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ (pImp P Q) -> Prov Γ P -> Prov Γ Q.
Proof.
  intros hP hQ f [p hp].
  pose proof (all_elim _ _ _ _ (wfTypePrf hP) (ty_prop_wk1 _ _ _ (wfTypePrf hP) hQ) f hp) as h.
  rewrite shift_subst1 in h; exact h.
Qed.

Lemma false_elim Γ Q : [Γ |- Q : tProp] -> Prov Γ pFalse -> Prov Γ Q.
Proof.
  intros hQ h; pose proof (wfc_ty hQ) as hΓ.
  exact (all_elim _ tProp (tRel 0) Q (wfTypeProp hΓ) (ty_rel0_prop _ hΓ) h hQ).
Qed.

(** A proof of [⊥] gives a term of every type ([absurd]). *)
Lemma false_elim_data Γ A : [Γ |- A] -> Prov Γ pFalse -> ∑ t, [Γ |- t : A].
Proof. intros hA [e he]; exists (tPAbsurd A e); exact (wfTermPAbsurd hA he). Qed.

Lemma true_intro Γ : [|- Γ] -> Prov Γ pTrue.
Proof.
  intros h; pose proof (ty_rel0_prop _ h) as hX.
  apply all_intro; [exact (wfTypeProp h)|exact (ty_pImp _ _ _ hX hX)|].
  exact (imp_intro _ _ _ hX hX (prov_hyp _ _ hX)).
Qed.

(** [P → Q → P] and [P → Q → Q]. *)
Lemma prov_K Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ (pImp P (pImp Q P)).
Proof.
  intros hP hQ; pose proof (wfTypePrf hP) as hP'.
  apply imp_intro; [exact hP|exact (ty_pImp _ _ _ hQ hP)|]; rewrite pImp_ren.
  pose proof (ty_prop_wk1 _ _ _ hP' hQ) as hQ1; pose proof (ty_prop_wk1 _ _ _ hP' hP) as hP1.
  apply imp_intro; [exact hQ1|exact hP1|].
  exact (prov_wk1 _ _ _ (wfTypePrf hQ1) (prov_hyp _ _ hP)).
Qed.

Lemma prov_K2 Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ (pImp P (pImp Q Q)).
Proof.
  intros hP hQ; pose proof (wfTypePrf hP) as hP'.
  apply imp_intro; [exact hP|exact (ty_pImp _ _ _ hQ hQ)|]; rewrite pImp_ren.
  pose proof (ty_prop_wk1 _ _ _ hP' hQ) as hQ1.
  exact (imp_intro _ _ _ hQ1 hQ1 (prov_hyp _ _ hQ1)).
Qed.

(** ** Conjunction *)

Lemma and_intro Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ P -> Prov Γ Q -> Prov Γ (pAnd P Q).
Proof.
  intros hP hQ p q; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (ty_pImp _ _ _ hP1 (ty_pImp _ _ _ hQ1 hX)) as hK.
  apply all_intro; [exact hp|exact (ty_pImp _ _ _ hK hX)|].
  apply imp_intro; [exact hK|exact hX|].
  pose proof (wfTypePrf hK) as hK'.
  pose proof (prov_hyp _ _ hK) as k; rewrite !pImp_ren in k.
  pose proof (prov_wk1 _ _ _ hK' (prov_wk1 _ _ _ hp p)) as p2.
  pose proof (prov_wk1 _ _ _ hK' (prov_wk1 _ _ _ hp q)) as q2.
  pose proof (ty_prop_wk1 _ _ _ hK' hP1) as hP2; pose proof (ty_prop_wk1 _ _ _ hK' hQ1) as hQ2.
  pose proof (ty_prop_wk1 _ _ _ hK' hX) as hX2.
  exact (imp_elim _ _ _ hQ2 hX2 (imp_elim _ _ _ hP2 (ty_pImp _ _ _ hQ2 hX2) k p2) q2).
Qed.

(** Instantiating an impredicative encoding at the proposition [R]. *)
Lemma and_inst Γ P Q R : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- R : tProp] ->
  Prov Γ (pAnd P Q) -> Prov Γ (pImp (pImp P (pImp Q R)) R).
Proof.
  intros hP hQ hR h; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (all_elim _ _ _ _ hp (ty_pImp _ _ _ (ty_pImp _ _ _ hP1 (ty_pImp _ _ _ hQ1 hX)) hX) h hR) as h1.
  rewrite !pImp_subst, !shift_subst1 in h1; exact h1.
Qed.

Lemma and_elim1 Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ (pAnd P Q) -> Prov Γ P.
Proof.
  intros hP hQ h.
  exact (imp_elim _ _ _ (ty_pImp _ _ _ hP (ty_pImp _ _ _ hQ hP)) hP (and_inst _ _ _ _ hP hQ hP h) (prov_K _ _ _ hP hQ)).
Qed.

Lemma and_elim2 Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ (pAnd P Q) -> Prov Γ Q.
Proof.
  intros hP hQ h.
  exact (imp_elim _ _ _ (ty_pImp _ _ _ hP (ty_pImp _ _ _ hQ hQ)) hQ (and_inst _ _ _ _ hP hQ hQ h) (prov_K2 _ _ _ hP hQ)).
Qed.

(** ** Disjunction *)

Lemma or_inst Γ P Q R : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- R : tProp] ->
  Prov Γ (pOr P Q) -> Prov Γ (pImp (pImp P R) (pImp (pImp Q R) R)).
Proof.
  intros hP hQ hR h; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (all_elim _ _ _ _ hp (ty_pImp _ _ _ (ty_pImp _ _ _ hP1 hX) (ty_pImp _ _ _ (ty_pImp _ _ _ hQ1 hX) hX)) h hR) as h1.
  rewrite !pImp_subst, !shift_subst1 in h1; exact h1.
Qed.

Lemma or_elim Γ P Q R : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- R : tProp] ->
  Prov Γ (pOr P Q) -> Prov Γ (pImp P R) -> Prov Γ (pImp Q R) -> Prov Γ R.
Proof.
  intros hP hQ hR h f g.
  pose proof (ty_pImp _ _ _ hP hR) as hPR; pose proof (ty_pImp _ _ _ hQ hR) as hQR.
  exact (imp_elim _ _ _ hQR hR (imp_elim _ _ _ hPR (ty_pImp _ _ _ hQR hR) (or_inst _ _ _ _ hP hQ hR h) f) g).
Qed.

Lemma or_intro1 Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ P -> Prov Γ (pOr P Q).
Proof.
  intros hP hQ p; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (ty_pImp _ _ _ hP1 hX) as hF; pose proof (ty_pImp _ _ _ hQ1 hX) as hG.
  apply all_intro; [exact hp|exact (ty_pImp _ _ _ hF (ty_pImp _ _ _ hG hX))|].
  apply imp_intro; [exact hF|exact (ty_pImp _ _ _ hG hX)|]; rewrite !pImp_ren.
  pose proof (wfTypePrf hF) as hF'.
  pose proof (ty_prop_wk1 _ _ _ hF' hQ1) as hQ2; pose proof (ty_prop_wk1 _ _ _ hF' hX) as hX2.
  pose proof (ty_prop_wk1 _ _ _ hF' hP1) as hP2.
  pose proof (ty_pImp _ _ _ hQ2 hX2) as hG2; pose proof (wfTypePrf hG2) as hG2'.
  apply imp_intro; [exact hG2|exact hX2|].
  pose proof (prov_wk1 _ _ _ hG2' (prov_hyp _ _ hF)) as f; rewrite !pImp_ren in f.
  pose proof (prov_wk1 _ _ _ hG2' (prov_wk1 _ _ _ hF' (prov_wk1 _ _ _ hp p))) as p3.
  exact (imp_elim _ _ _ (ty_prop_wk1 _ _ _ hG2' hP2) (ty_prop_wk1 _ _ _ hG2' hX2) f p3).
Qed.

Lemma or_intro2 Γ P Q : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> Prov Γ Q -> Prov Γ (pOr P Q).
Proof.
  intros hP hQ q; pose proof (wfc_ty hP) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_prop_wk1 _ _ _ hp hP) as hP1; pose proof (ty_prop_wk1 _ _ _ hp hQ) as hQ1.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (ty_pImp _ _ _ hP1 hX) as hF; pose proof (ty_pImp _ _ _ hQ1 hX) as hG.
  apply all_intro; [exact hp|exact (ty_pImp _ _ _ hF (ty_pImp _ _ _ hG hX))|].
  apply imp_intro; [exact hF|exact (ty_pImp _ _ _ hG hX)|]; rewrite !pImp_ren.
  pose proof (wfTypePrf hF) as hF'.
  pose proof (ty_prop_wk1 _ _ _ hF' hQ1) as hQ2; pose proof (ty_prop_wk1 _ _ _ hF' hX) as hX2.
  pose proof (ty_pImp _ _ _ hQ2 hX2) as hG2; pose proof (wfTypePrf hG2) as hG2'.
  apply imp_intro; [exact hG2|exact hX2|].
  pose proof (prov_hyp _ _ hG2) as g; rewrite !pImp_ren in g.
  pose proof (prov_wk1 _ _ _ hG2' (prov_wk1 _ _ _ hF' (prov_wk1 _ _ _ hp q))) as q3.
  exact (imp_elim _ _ _ (ty_prop_wk1 _ _ _ hG2' hQ2) (ty_prop_wk1 _ _ _ hG2' hX2) g q3).
Qed.

(** ** Existential quantification *)

Lemma ex_inst Γ A P R : [Γ |- A] -> [Γ,, A |- P : tProp] -> [Γ |- R : tProp] ->
  Prov Γ (pEx A P) -> Prov Γ (pImp (tPall A (pImp P R⟨↑⟩)) R).
Proof.
  intros hA hP hR h; pose proof (wfc_wft hA) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (wft_wk1 hp hA) as hA1.
  pose proof (ty_wkup1 _ _ _ _ _ hp hA hP) as hP1.
  pose proof (ty_prop_wk1 _ _ _ hA1 hX) as hX1.
  pose proof (all_elim _ _ _ _ hp (ty_pImp _ _ _ (wfTermPall hA1 (ty_pImp _ _ _ hP1 hX1)) hX) h hR) as h1.
  assert (E : (pImp (tPall A⟨↑⟩ (pImp P⟨upRen_term_term ↑⟩ (tRel 1))) (tRel 0))[R..] =
    pImp (tPall A (pImp P R⟨↑⟩)) R) by (unfold pImp; cbn; now bsimpl).
  change (Prov Γ (pImp (tPall A⟨↑⟩ (pImp P⟨upRen_term_term ↑⟩ (tRel 1))) (tRel 0))[R..]) in h1.
  rewrite E in h1; exact h1.
Qed.

Lemma ex_elim Γ A P R : [Γ |- A] -> [Γ,, A |- P : tProp] -> [Γ |- R : tProp] ->
  Prov Γ (pEx A P) -> Prov Γ (tPall A (pImp P R⟨↑⟩)) -> Prov Γ R.
Proof.
  intros hA hP hR h f.
  pose proof (wfTermPall hA (ty_pImp _ _ _ hP (ty_prop_wk1 _ _ _ hA hR))) as hF.
  exact (imp_elim _ _ _ hF hR (ex_inst _ _ _ _ hA hP hR h) f).
Qed.

Lemma ex_intro_core Γ A P R a : [Γ |- A] -> [Γ,, A |- P : tProp] -> [Γ |- R : tProp] -> [Γ |- a : A] ->
  Prov Γ P[a..] -> Prov Γ (pImp (tPall A (pImp P R⟨↑⟩)) R).
Proof.
  intros hA hP hR ha p.
  pose proof (ty_pImp _ _ _ hP (ty_prop_wk1 _ _ _ hA hR)) as hB.
  pose proof (wfTermPall hA hB) as hF; pose proof (wfTypePrf hF) as hF'.
  apply imp_intro; [exact hF|exact hR|].
  pose proof (prov_hyp _ _ hF) as f.
  pose proof (all_elim _ A⟨↑⟩ (pImp P R⟨↑⟩)⟨upRen_term_term ↑⟩ a⟨↑⟩ (wft_wk1 hF' hA)
    (ty_wkup1 _ _ _ _ _ hF' hA hB) f (ty_wk1 _ _ _ _ hF' ha)) as h.
  rewrite pImp_ren, pImp_subst in h.
  replace (P⟨upRen_term_term ↑⟩[a⟨↑⟩..]) with (P[a..])⟨↑⟩ in h by (asimpl; reflexivity).
  replace (R⟨↑⟩⟨upRen_term_term ↑⟩[a⟨↑⟩..]) with R⟨↑⟩ in h by (now rewrite upRen_ren1, shift_subst1).
  pose proof (prov_wk1 _ _ _ hF' p) as p1.
  assert (hPa : [Γ,, tPrf (tPall A (pImp P R⟨↑⟩)) |- (P[a..])⟨↑⟩ : tProp]).
  { apply ty_prop_wk1; [exact hF'|].
    exact (ty_subst1 _ _ _ _ _ ha hP). }
  exact (imp_elim _ _ _ hPa (ty_prop_wk1 _ _ _ hF' hR) h p1).
Qed.

Lemma ex_intro Γ A P a : [Γ |- A] -> [Γ,, A |- P : tProp] -> [Γ |- a : A] -> Prov Γ P[a..] ->
  Prov Γ (pEx A P).
Proof.
  intros hA hP ha p; pose proof (wfc_wft hA) as hΓ; pose proof (wfTypeProp hΓ) as hp.
  pose proof (ty_rel0_prop _ hΓ) as hX.
  pose proof (wft_wk1 hp hA) as hA1.
  pose proof (ty_wkup1 _ _ _ _ _ hp hA hP) as hP1.
  pose proof (ty_prop_wk1 _ _ _ hA1 hX) as hX1.
  apply all_intro; [exact hp|exact (ty_pImp _ _ _ (wfTermPall hA1 (ty_pImp _ _ _ hP1 hX1)) hX)|].
  pose proof (prov_wk1 _ _ _ hp p) as p1.
  replace ((P[a..])⟨↑⟩) with (P⟨upRen_term_term ↑⟩[a⟨↑⟩..]) in p1 by (asimpl; reflexivity).
  exact (ex_intro_core _ _ _ _ _ hA1 hP1 hX (ty_wk1 _ _ _ _ hp ha) p1).
Qed.

(** ** Leibniz equality *)

Lemma pEq_body_ty Γ A x y : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
  [Γ,, tProd pg A tProp |- pImp (tApp pg (tRel 0) x⟨↑⟩) (tApp pg (tRel 0) y⟨↑⟩) : tProp].
Proof.
  intros hA hx hy; pose proof (wft_pred _ _ hA) as hK.
  pose proof (ty_var0 hK) as hf; pose proof (wft_wk1 hK hA) as hA1.
  exact (ty_pImp _ _ _ (ty_app_pred _ _ _ _ hA1 hf (ty_wk1 _ _ _ _ hK hx))
    (ty_app_pred _ _ _ _ hA1 hf (ty_wk1 _ _ _ _ hK hy))).
Qed.

Lemma eq_refl_prov Γ A x : [Γ |- A] -> [Γ |- x : A] -> Prov Γ (pEq A x x).
Proof.
  intros hA hx; pose proof (wft_pred _ _ hA) as hK.
  pose proof (ty_app_pred _ _ _ _ (wft_wk1 hK hA) (ty_var0 hK) (ty_wk1 _ _ _ _ hK hx)) as hZ.
  apply all_intro; [exact hK|exact (ty_pImp _ _ _ hZ hZ)|].
  exact (imp_intro _ _ _ hZ hZ (prov_hyp _ _ hZ)).
Qed.

(** Transport: [ptr X e p] is a proof of [X y] when [e : x = y] and [p : X x]. *)
Lemma ty_ptr Γ A x y X e p : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> [Γ |- X : tProd pg A tProp] ->
  [Γ |- e : tPrf (pEq A x y)] -> [Γ |- p : tPrf (tApp pg X x)] -> [Γ |- ptr X e p : tPrf (tApp pg X y)].
Proof.
  intros hA hx hy hX he hp; unfold ptr.
  pose proof (wfTermPapp (wft_pred _ _ hA) (pEq_body_ty _ _ _ _ hA hx hy) he hX) as h1.
  assert (E : (pImp (tApp pg (tRel 0) x⟨↑⟩) (tApp pg (tRel 0) y⟨↑⟩))[X..] = pImp (tApp pg X x) (tApp pg X y))
    by (rewrite pImp_subst; cbn; now rewrite !shift_subst1).
  rewrite E in h1.
  pose proof (ty_app_pred _ _ _ _ hA hX hx) as hXx; pose proof (ty_app_pred _ _ _ _ hA hX hy) as hXy.
  pose proof (wfTermPapp (wfTypePrf hXx) (ty_prop_wk1 _ _ _ (wfTypePrf hXx) hXy) h1 hp) as h2.
  rewrite shift_subst1 in h2; exact h2.
Qed.

Lemma eq_transport Γ A x y X : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> [Γ |- X : tProd pg A tProp] ->
  Prov Γ (pEq A x y) -> Prov Γ (tApp pg X x) -> Prov Γ (tApp pg X y).
Proof. intros hA hx hy hX [e he] [p hp]; exists (ptr X e p); exact (ty_ptr _ _ _ _ _ _ _ hA hx hy hX he hp). Qed.

(** Leibniz's rule with a motive [M] over [A]. *)
Lemma eq_subst Γ A M x y : [Γ |- A] -> [Γ,, A |- M : tProp] -> [Γ |- x : A] -> [Γ |- y : A] ->
  Prov Γ (pEq A x y) -> Prov Γ M[x..] -> Prov Γ M[y..].
Proof.
  intros hA hM hx hy e m.
  pose proof (wfTermLam (gr := pg) hA hM) as hX.
  apply (prov_conv _ (tApp pg (tLambda pg A M) y)); [exact (TermBRed hA hM hy)|].
  apply (eq_transport _ A x y); [exact hA|exact hx|exact hy|exact hX|exact e|].
  exact (prov_conv _ _ _ (TermSym (TermBRed hA hM hx)) m).
Qed.

Lemma eq_sym Γ A x y : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> Prov Γ (pEq A x y) -> Prov Γ (pEq A y x).
Proof.
  intros hA hx hy e; pose proof (wft_wk1 hA hA) as hA1.
  assert (hM : [Γ,, A |- pEq A⟨↑⟩ (tRel 0) x⟨↑⟩ : tProp])
    by exact (ty_pEq _ _ _ _ hA1 (ty_var0 hA) (ty_wk1 _ _ _ _ hA hx)).
  pose proof (eq_subst _ _ _ x y hA hM hx hy e) as h.
  rewrite !pEq_subst, !shift_subst1 in h; exact (h (eq_refl_prov _ _ _ hA hx)).
Qed.

Lemma eq_trans Γ A x y z : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> [Γ |- z : A] ->
  Prov Γ (pEq A x y) -> Prov Γ (pEq A y z) -> Prov Γ (pEq A x z).
Proof.
  intros hA hx hy hz e1 e2; pose proof (wft_wk1 hA hA) as hA1.
  assert (hM : [Γ,, A |- pEq A⟨↑⟩ x⟨↑⟩ (tRel 0) : tProp])
    by exact (ty_pEq _ _ _ _ hA1 (ty_wk1 _ _ _ _ hA hx) (ty_var0 hA)).
  pose proof (eq_subst _ _ _ y z hA hM hy hz e2) as h.
  rewrite !pEq_subst, !shift_subst1 in h; exact (h e1).
Qed.

(** Congruence: [x = y] gives [t[x] = t[y]] for a term [t] over [A]. *)
Lemma eq_cong Γ A B t x y : [Γ |- A] -> [Γ |- B] -> [Γ,, A |- t : B⟨↑⟩] -> [Γ |- t[x..] : B] ->
  [Γ |- x : A] -> [Γ |- y : A] -> Prov Γ (pEq A x y) -> Prov Γ (pEq B t[x..] t[y..]).
Proof.
  intros hA hB ht htx hx hy e; pose proof (wft_wk1 hA hB) as hB1.
  assert (hM : [Γ,, A |- pEq B⟨↑⟩ (t[x..])⟨↑⟩ t : tProp])
    by exact (ty_pEq _ _ _ _ hB1 (ty_wk1 _ _ _ _ hA htx) ht).
  pose proof (eq_subst _ _ _ x y hA hM hx hy e) as h.
  rewrite !pEq_subst, !shift_subst1 in h; exact (h (eq_refl_prov _ _ _ hB htx)).
Qed.

(** Convertible terms are equal. *)
Lemma eq_of_conv Γ A x y : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> [Γ |- x ≅ y : A] -> Prov Γ (pEq A x y).
Proof.
  intros hA hx hy hxy; pose proof (wft_pred _ _ hA) as hK.
  pose proof (ty_var0 hK) as hf; pose proof (wft_wk1 hK hA) as hA1.
  pose proof (ty_app_pred _ _ _ _ hA1 hf (ty_wk1 _ _ _ _ hK hx)) as hZx.
  pose proof (ty_app_pred _ _ _ _ hA1 hf (ty_wk1 _ _ _ _ hK hy)) as hZy.
  apply all_intro; [exact hK|exact (ty_pImp _ _ _ hZx hZy)|].
  apply imp_intro; [exact hZx|exact hZy|].
  apply (prov_conv _ _ _ (conv_wk1 _ _ _ _ _ (wfTypePrf hZx)
    (TermAppCong (TermRefl hf) (conv_wk1 _ _ _ _ _ hK hxy)))).
  exact (prov_hyp _ _ hZx).
Qed.

(** ** Induction over ℕ *)

Lemma prov_natElim Γ P n : [Γ,, tNat |- P : tProp] -> Prov Γ P[tZero..] ->
  Prov Γ (tPall tNat (pImp P P[tSucc (tRel 0)]⇑)) -> [Γ |- n : tNat] -> Prov Γ P[n..].
Proof.
  intros hP [z hz] s hn; pose proof (wfc_ty hn) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  assert (hSN : [Γ,, tNat |- tSucc (tRel 0) : tNat⟨↑⟩]) by exact (wfTermSucc (ty_var0 hN)).
  pose proof (fst (snd (typing_substmap1 Γ tNat)) _ hSN tProp P hP) as hS.
  pose proof (wfTypePrf hP) as hPt.
  pose proof (prov_wk1 _ _ _ hN s) as s1.
  pose proof (all_elim (Γ,, tNat) tNat (pImp P P[tSucc (tRel 0)]⇑)⟨upRen_term_term ↑⟩ (tRel 0) (wft_wk1 hN hN)
     (ty_wkup1 _ _ _ _ _ hN hN (ty_pImp _ _ _ hP hS)) s1 (ty_var0 hN)) as s2.
  rewrite pImp_ren, pImp_subst, !upRen_subst_rel0 in s2.
  pose proof (prov_wk1 _ _ _ hPt s2) as s3; rewrite pImp_ren in s3.
  destruct (imp_elim _ _ _ (ty_prop_wk1 _ _ _ hPt hP) (ty_prop_wk1 _ _ _ hPt hS) s3 (prov_hyp _ _ hP)) as [b hb].
  pose proof (wfTermLam (gr := pg) hN (wfTermLam (gr := pg) hPt hb)) as hs.
  exists (tNatElim pg pg (tPrf P) z (tLambda pg tNat (tLambda pg (tPrf P) b)) n).
  exact (wfTermNatElim hPt hz hs hn).
Qed.

Lemma prov_natInd Γ P : [Γ,, tNat |- P : tProp] -> Prov Γ P[tZero..] ->
  Prov Γ (tPall tNat (pImp P P[tSucc (tRel 0)]⇑)) -> Prov Γ (tPall tNat P).
Proof.
  intros hP z s; pose proof (wfc_ty (projT2 z)) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  apply all_intro; [exact hN|exact hP|].
  pose proof (ty_wkup1 _ _ _ _ _ hN hN hP) as hP1.
  pose proof (prov_wk1 _ _ _ hN z) as z1.
  replace ((P[tZero..])⟨↑⟩) with (P⟨upRen_term_term ↑⟩[tZero..]) in z1 by (asimpl; reflexivity).
  pose proof (prov_wk1 _ _ _ hN s) as s1.
  assert (E : (tPall tNat (pImp P P[tSucc (tRel 0)]⇑))⟨↑⟩ =
    tPall tNat (pImp P⟨upRen_term_term ↑⟩ (P⟨upRen_term_term ↑⟩)[tSucc (tRel 0)]⇑))
    by (unfold pImp; cbn; asimpl; reflexivity).
  rewrite E in s1.
  pose proof (prov_natElim (Γ,, tNat) P⟨upRen_term_term ↑⟩ (tRel 0) hP1 z1 s1 (ty_var0 hN)) as h.
  rewrite upRen_subst_rel0 in h; exact h.
Qed.

(** ** Examples *)

(** [0 ≠ 1]: transport along [0 = 1] in the family [pnrec ⊤ (λ_ _. ⊥)], which is [⊤] at 0 and
    [⊥] at 1 by the computation rules of [pnrec]. *)
Definition isZeroStep : term := tLambda pg tNat (tLambda pg tProp pFalse).

Lemma ty_isZeroStep Γ : [|- Γ] -> [Γ |- isZeroStep : elimSuccHypTy pg pg tProp].
Proof.
  intros hΓ; pose proof (wft_nat1 _ hΓ) as hΓN.
  exact (wfTermLam (gr := pg) (wfTypeNat hΓ) (wfTermLam (gr := pg) (wfTypeProp hΓN)
    (ty_pFalse _ (wfc_cons hΓN (wfTypeProp hΓN))))).
Qed.

Theorem prov_zero_neq_one Γ : [|- Γ] -> Prov Γ (pNot (pEq tNat tZero (tSucc tZero))).
Proof.
  intros hΓ; pose proof (wfTypeNat hΓ) as hN; pose proof (wfTermZero hΓ) as h0.
  pose proof (wfTermSucc h0) as h1.
  pose proof (ty_pEq _ _ _ _ hN h0 h1) as hE; pose proof (wfTypePrf hE) as hE'.
  apply imp_intro; [exact hE|exact (ty_pFalse _ hΓ)|].
  pose proof (wfc_cons hΓ hE') as hΓ'.
  pose proof (wfTypeNat hΓ') as hN'; pose proof (wfTermZero hΓ') as h0'; pose proof (wfTermSucc h0') as h1'.
  pose proof (prov_hyp _ _ hE) as e; rewrite pEq_ren in e.
  pose proof (ty_isZeroStep _ hΓ') as hst; pose proof (ty_pTrue _ hΓ') as hT.
  pose proof (wft_nat1 _ hΓ') as hΓ'N.
  assert (hM : [Γ,, tPrf (pEq tNat tZero (tSucc tZero)),, tNat |- pnrec pTrue isZeroStep (tRel 0) : tProp])
    by exact (ty_pnrec _ _ _ _ (ty_pTrue _ hΓ'N) (ty_isZeroStep _ hΓ'N) (ty_var0 hN')).
  assert (m0 : Prov (Γ,, tPrf (pEq tNat tZero (tSucc tZero))) (pnrec pTrue isZeroStep (tRel 0))[tZero..])
    by exact (prov_conv _ _ _ (TermSym (pnrec_zero _ _ _ hT hst)) (true_intro _ hΓ')).
  pose proof (eq_subst _ tNat _ tZero (tSucc tZero) hN' hM h0' h1' e m0) as m1.
  assert (hR : [Γ,, tPrf (pEq tNat tZero (tSucc tZero)) |- pnrec pTrue isZeroStep tZero : tProp])
    by exact (ty_pnrec _ _ _ _ hT hst h0').
  pose proof (wfTypeProp hΓ') as hp'.
  assert (b1 : [Γ,, tPrf (pEq tNat tZero (tSucc tZero)) |- tApp pg isZeroStep tZero ≅ tLambda pg tProp pFalse : tProd pg tProp tProp])
    by exact (TermBRed hN' (wfTermLam (gr := pg) (wfTypeProp hΓ'N) (ty_pFalse _ (wfc_cons hΓ'N (wfTypeProp hΓ'N)))) h0').
  pose proof (TermAppCong b1 (TermRefl hR)) as b2.
  pose proof (TermBRed (gr := pg) hp' (ty_pFalse _ (wfc_cons hΓ' hp')) hR) as b3.
  pose proof (TermTrans (pnrec_succ _ _ _ _ hT hst h0') (TermTrans b2 b3)) as c.
  exact (prov_conv _ _ _ c m1).
Qed.

(** [∀n. n + 0 = n], with addition by recursion on its first argument: by induction, as
    [n + 0] and [n] are not convertible for a variable [n]. *)
Definition addStep : term := tLambda pg tNat (tLambda pg tNat (tSucc (tRel 0))).
Definition tAdd (a b : term) : term := tNatElim pg pg tNat b addStep a.

Lemma ty_addStep Γ : [|- Γ] -> [Γ |- addStep : elimSuccHypTy pg pg tNat].
Proof.
  intros hΓ; pose proof (wft_nat1 _ hΓ) as hΓN; pose proof (wft_nat1 _ hΓN) as hΓNN.
  exact (wfTermLam (gr := pg) (wfTypeNat hΓ) (wfTermLam (gr := pg) (wfTypeNat hΓN)
    (wfTermSucc (ty_var0 (wfTypeNat hΓN))))).
Qed.

Lemma ty_tAdd Γ a b : [Γ |- a : tNat] -> [Γ |- b : tNat] -> [Γ |- tAdd a b : tNat].
Proof.
  intros ha hb; pose proof (wfc_ty ha) as hΓ.
  exact (wfTermNatElim (P := tNat) (wfTypeNat (wft_nat1 _ hΓ)) hb (ty_addStep _ hΓ) ha).
Qed.

Lemma tAdd_succ Γ m b : [Γ |- m : tNat] -> [Γ |- b : tNat] -> [Γ |- tAdd (tSucc m) b ≅ tSucc (tAdd m b) : tNat].
Proof.
  intros hm hb; pose proof (wfc_ty hm) as hΓ; pose proof (wfTypeNat hΓ) as hN.
  pose proof (wft_nat1 _ hΓ) as hΓN.
  pose proof (TermNatElimSucc (P := tNat) (wfTypeNat hΓN) hb (ty_addStep _ hΓ) hm) as c1.
  assert (hl : [Γ,, tNat |- tLambda pg tNat (tSucc (tRel 0)) : tProd pg tNat tNat])
    by exact (wfTermLam (gr := pg) (wfTypeNat hΓN) (wfTermSucc (ty_var0 (wfTypeNat hΓN)))).
  assert (b1 : [Γ |- tApp pg addStep m ≅ tLambda pg tNat (tSucc (tRel 0)) : tProd pg tNat tNat])
    by exact (TermBRed hN hl hm).
  pose proof (TermAppCong b1 (TermRefl (ty_tAdd _ _ _ hm hb))) as b2.
  pose proof (TermBRed (gr := pg) hN (wfTermSucc (ty_var0 hN)) (ty_tAdd _ _ _ hm hb)) as b3.
  exact (TermTrans c1 (TermTrans b2 b3)).
Qed.

Theorem prov_add_zero Γ : [|- Γ] -> Prov Γ (tPall tNat (pEq tNat (tAdd (tRel 0) tZero) (tRel 0))).
Proof.
  intros hΓ; pose proof (wfTypeNat hΓ) as hN; pose proof (wft_nat1 _ hΓ) as hΓN.
  pose proof (wfTypeNat hΓN) as hN1.
  assert (hP : [Γ,, tNat |- pEq tNat (tAdd (tRel 0) tZero) (tRel 0) : tProp])
    by exact (ty_pEq _ _ _ _ hN1 (ty_tAdd _ _ _ (ty_var0 hN) (wfTermZero hΓN)) (ty_var0 hN)).
  apply prov_natInd; [exact hP| |].
  - pose proof (wfTermZero hΓ) as h0.
    exact (eq_of_conv _ _ _ _ hN (ty_tAdd _ _ _ h0 h0) h0
      (TermNatElimZero (P := tNat) hN1 h0 (ty_addStep _ hΓ))).
  - assert (hSN : [Γ,, tNat |- tSucc (tRel 0) : tNat⟨↑⟩]) by exact (wfTermSucc (ty_var0 hN)).
    pose proof (fst (snd (typing_substmap1 Γ tNat)) _ hSN tProp _ hP) as hS.
    apply all_intro; [exact hN|exact (ty_pImp _ _ _ hP hS)|].
    apply imp_intro; [exact hP|exact hS|].
    pose proof (wfTypePrf hP) as hPt; pose proof (wfc_cons hΓN hPt) as hΓ2.
    pose proof (wfTypeNat hΓ2) as hN2; pose proof (wfTermZero hΓ2) as h02.
    assert (hm : [Γ,, tNat,, tPrf (pEq tNat (tAdd (tRel 0) tZero) (tRel 0)) |- tRel 1 : tNat])
      by exact (ty_var hΓ2 (in_there _ _ _ _ (in_here _ _))).
    pose proof (ty_tAdd _ _ _ hm h02) as ha.
    pose proof (prov_hyp _ _ hP) as ih; rewrite pEq_ren in ih.
    assert (hsx : [Γ,, tNat,, tPrf (pEq tNat (tAdd (tRel 0) tZero) (tRel 0)),, tNat |- tSucc (tRel 0) : tNat⟨↑⟩])
      by exact (wfTermSucc (ty_var0 hN2)).
    pose proof (eq_cong _ tNat tNat (tSucc (tRel 0)) (tAdd (tRel 1) tZero) (tRel 1) hN2 hN2 hsx
      (wfTermSucc ha) ha hm ih) as c.
    pose proof (wfTermSucc hm) as hSm.
    pose proof (eq_of_conv _ _ _ _ hN2 (ty_tAdd _ _ _ hSm h02) (wfTermSucc ha) (tAdd_succ _ _ _ hm h02)) as d.
    exact (eq_trans _ _ _ _ _ hN2 (ty_tAdd _ _ _ hSm h02) (wfTermSucc ha) hSm d c).
Qed.

Print Assumptions and_elim2.
Print Assumptions or_elim.
Print Assumptions ex_elim.
Print Assumptions ex_intro.
Print Assumptions eq_trans.
Print Assumptions ty_ptr.
Print Assumptions prov_natInd.
Print Assumptions prov_zero_neq_one.
Print Assumptions prov_add_zero.
