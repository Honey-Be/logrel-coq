(** * LogRel.Syntax.BasicAst: definitions preceding those of the AST of terms: sorts, binder annotations… *)

Inductive sort : Set :=
  | set : sort.

Definition sort_of_product (s s' : sort) := set.
From Stdlib Require Arith.PeanoNat.

(** Grade annotations (graded fork). Typing only compares grades for equality;
    a separate usage judgment interprets them in a modality. *)
Definition grade := nat.
Definition grade_eq_dec : forall (p q : grade), {p = q} + {p <> q} := Stdlib.Arith.PeanoNat.Nat.eq_dec.
