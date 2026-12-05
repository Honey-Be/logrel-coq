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
    The arrows into [tProp] carry the grade [pg := 0]: proofs and propositions are erased
    (stage J6), so the grade is never read. *)
From LogRel Require Import Utils Syntax.All.

Definition pg : grade := 0.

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
