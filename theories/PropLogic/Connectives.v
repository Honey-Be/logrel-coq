(** * Stage J7: the logical connectives of J

    J's propositions are impredicative: [tPall A B] quantifies over any type [A], so also
    over [tProp] and over families [A → Prop].  The connectives are the second-order
    encodings (Russell, Prawitz):
    - [pFalse := ∀X:Prop. X] and [pImp P Q := ∀_:Prf P. Q] (both in [AutoSubst/Extra.v]),
    - [pTrue := ∀X:Prop. X → X], [pNot P := P → ⊥],
    - [pAnd P Q := ∀X:Prop. (P → Q → X) → X],
    - [pOr P Q := ∀X:Prop. (P → X) → (Q → X) → X],
    - [pEx A P := ∀X:Prop. (∀x:A. P → X) → X] ([P] lives in the context extended by [x : A]),
    - Leibniz equality [pEq A x y := ∀X:A→Prop. X x → X y], and transport along it,
      [ptr X e p := e X p] ([p : X x] gives [X y]),
    - recursion into propositions over ℕ, [pnrec z s n], is [natElim] with motive [tProp],
    - excluded middle [pLEM := ∀X:Prop. X ∨ ¬X].
    The arrows into [tProp] carry the grade [pg := 1], the [ε] code of the grade table
    (code [0] is the zero grade, code [1] is [ε]; see [Graded/RhoMod.v]).  Typing reads no
    grade but [is0], so [pg] only has to be a nonzero code: with [pg := 0] the stage-O rules
    for grade-0 arguments (an argument at grade [0] is irrelevant for conversion) would
    make [X ·0 x ≅ X ·0 y] for any [x], [y], so Leibniz equality [pEq] would collapse, and
    [λ0]-bodies may not mention their bound variable ([eq_subst], [predStep], [addStep]
    and the motive of [prov_natInd] do).  Proofs and propositions are erased (stage J6). *)
From LogRel Require Import Utils Syntax.All.

Definition pg : grade := 1.

Definition pTrue : term := tPall tProp (pImp (tRel 0) (tRel 0)).
Definition pNot (P : term) : term := pImp P pFalse.
Definition pAnd (P Q : term) : term :=
  tPall tProp (pImp (pImp P⟨↑⟩ (pImp Q⟨↑⟩ (tRel 0))) (tRel 0)).
Definition pOr (P Q : term) : term :=
  tPall tProp (pImp (pImp P⟨↑⟩ (tRel 0)) (pImp (pImp Q⟨↑⟩ (tRel 0)) (tRel 0))).
Definition pEx (A P : term) : term :=
  tPall tProp (pImp (tPall A⟨↑⟩ (pImp P⟨upRen_term_term ↑⟩ (tRel 1))) (tRel 0)).
Definition pEq (A x y : term) : term :=
  tPall (tProd pg A tProp) (pImp (tApp pg (tRel 0) x⟨↑⟩) (tApp pg (tRel 0) y⟨↑⟩)).
Definition ptr (X e p : term) : term := tPapp (tPapp e X) p.
Definition pnrec (z s n : term) : term := tNatElim pg pg tProp z s n.
Definition pLEM : term := tPall tProp (pOr (tRel 0) (pNot (tRel 0))).

(** ** Renaming and substitution *)

Lemma up_ren1 t σ : t⟨↑⟩[up_term_term σ] = t[σ]⟨↑⟩.
Proof. now asimpl. Qed.

Lemma upRen_ren1 t (ρ : nat -> nat) : t⟨↑⟩⟨upRen_term_term ρ⟩ = t⟨ρ⟩⟨↑⟩.
Proof. now asimpl. Qed.

Lemma pFalse_subst σ : pFalse[σ] = pFalse.
Proof. reflexivity. Qed.

Lemma pFalse_ren (ρ : nat -> nat) : pFalse⟨ρ⟩ = pFalse.
Proof. reflexivity. Qed.

Lemma pImp_subst P Q σ : (pImp P Q)[σ] = pImp P[σ] Q[σ].
Proof. unfold pImp; cbn; now asimpl. Qed.

Lemma pImp_ren P Q (ρ : nat -> nat) : (pImp P Q)⟨ρ⟩ = pImp P⟨ρ⟩ Q⟨ρ⟩.
Proof. unfold pImp; cbn; now asimpl. Qed.

Lemma pTrue_subst σ : pTrue[σ] = pTrue.
Proof. unfold pTrue, pImp; cbn; now asimpl. Qed.

Lemma pTrue_ren (ρ : nat -> nat) : pTrue⟨ρ⟩ = pTrue.
Proof. unfold pTrue, pImp; cbn; now asimpl. Qed.

Lemma pNot_subst P σ : (pNot P)[σ] = pNot P[σ].
Proof. unfold pNot, pImp, pFalse; cbn; now asimpl. Qed.

Lemma pNot_ren P (ρ : nat -> nat) : (pNot P)⟨ρ⟩ = pNot P⟨ρ⟩.
Proof. unfold pNot, pImp, pFalse; cbn; now asimpl. Qed.

Lemma pAnd_subst P Q σ : (pAnd P Q)[σ] = pAnd P[σ] Q[σ].
Proof. unfold pAnd, pImp; cbn; now asimpl. Qed.

Lemma pAnd_ren P Q (ρ : nat -> nat) : (pAnd P Q)⟨ρ⟩ = pAnd P⟨ρ⟩ Q⟨ρ⟩.
Proof. unfold pAnd, pImp; cbn; now asimpl. Qed.

Lemma pOr_subst P Q σ : (pOr P Q)[σ] = pOr P[σ] Q[σ].
Proof. unfold pOr, pImp; cbn; now asimpl. Qed.

Lemma pOr_ren P Q (ρ : nat -> nat) : (pOr P Q)⟨ρ⟩ = pOr P⟨ρ⟩ Q⟨ρ⟩.
Proof. unfold pOr, pImp; cbn; now asimpl. Qed.

Lemma pEx_subst A P σ : (pEx A P)[σ] = pEx A[σ] P[up_term_term σ].
Proof. unfold pEx, pImp; cbn; now asimpl. Qed.

Lemma pEx_ren A P (ρ : nat -> nat) : (pEx A P)⟨ρ⟩ = pEx A⟨ρ⟩ P⟨upRen_term_term ρ⟩.
Proof. unfold pEx, pImp; cbn; now asimpl. Qed.

Lemma pEq_subst A x y σ : (pEq A x y)[σ] = pEq A[σ] x[σ] y[σ].
Proof. unfold pEq, pImp; cbn; now asimpl. Qed.

Lemma pEq_ren A x y (ρ : nat -> nat) : (pEq A x y)⟨ρ⟩ = pEq A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩.
Proof. unfold pEq, pImp; cbn; now asimpl. Qed.

Lemma pLEM_subst σ : pLEM[σ] = pLEM.
Proof. unfold pLEM, pOr, pNot, pImp, pFalse; cbn; now asimpl. Qed.

Lemma pLEM_ren (ρ : nat -> nat) : pLEM⟨ρ⟩ = pLEM.
Proof. unfold pLEM, pOr, pNot, pImp, pFalse; cbn; now asimpl. Qed.

Lemma pnrec_subst z s n σ : (pnrec z s n)[σ] = pnrec z[σ] s[σ] n[σ].
Proof. reflexivity. Qed.

Lemma ptr_subst X e p σ : (ptr X e p)[σ] = ptr X[σ] e[σ] p[σ].
Proof. reflexivity. Qed.

Lemma subst_rel0_up t : t[tRel 0 .: ↑ >> tRel] = t.
Proof. transitivity (t[tRel]); [apply ext_term; now intros []|apply instId'_term]. Qed.

Lemma upRen_subst_rel0 t : t⟨upRen_term_term ↑⟩[(tRel 0)..] = t.
Proof. asimpl; apply subst_rel0_up. Qed.
