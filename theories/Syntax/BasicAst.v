(** * LogRel.Syntax.BasicAst: definitions preceding those of the AST of terms: sorts, binder annotations… *)

Inductive sort : Set :=
  | set : sort.

Definition sort_of_product (s s' : sort) := set.
From Stdlib Require Arith.PeanoNat.

(** Grade annotations (graded fork). Grades are codes; a separate usage judgment interprets
    them in a modality. Typing never decodes a grade: besides comparing grades for equality,
    it only asks whether a grade is the zero code ([is0], stage O: code 0 is the zero grade,
    whose positions are irrelevant). *)
Definition grade := nat.
Definition grade_eq_dec : forall (p q : grade), {p = q} + {p <> q} := Stdlib.Arith.PeanoNat.Nat.eq_dec.

(** [is0 g]: [g] is the zero code. *)
Definition is0 (g : grade) : bool := Stdlib.Arith.PeanoNat.Nat.eqb g 0.

Lemma is0_spec (g : grade) : reflect (g = 0) (is0 g).
Proof. exact (Stdlib.Arith.PeanoNat.Nat.eqb_spec g 0). Qed.

Lemma is0_true_iff (g : grade) : is0 g = true <-> g = 0.
Proof. exact (Stdlib.Arith.PeanoNat.Nat.eqb_eq g 0). Qed.

Lemma is0_false_iff (g : grade) : is0 g = false <-> g <> 0.
Proof. exact (Stdlib.Arith.PeanoNat.Nat.eqb_neq g 0). Qed.

Lemma is0_true {g : grade} : is0 g = true -> g = 0.
Proof. apply is0_true_iff. Qed.

Lemma is0_false {g : grade} : is0 g = false -> g <> 0.
Proof. apply is0_false_iff. Qed.

Lemma is0_zero : is0 0 = true.
Proof. reflexivity. Qed.

Lemma is0_succ (n : nat) : is0 (S n) = false.
Proof. reflexivity. Qed.

(** [is0 g] decided as a sum, for case analyses in proofs that build data. *)
Definition is0_dec (g : grade) : {is0 g = true} + {is0 g = false} :=
  match is0 g as b return {b = true} + {b = false} with
  | true => left eq_refl
  | false => right eq_refl
  end.
