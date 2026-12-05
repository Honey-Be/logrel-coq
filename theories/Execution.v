(** * LogRel.Checkers.Execution: example executions of the type checker, in Coq. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping AlgorithmicJudgments.
From LogRel.Algorithmic Require Import Bundled AlgorithmicTypingProperties.
From LogRel.TypingProperties Require Import LogRelConsequences.

From PartialFun Require Import Monad PartialFun MonadExn.
From LogRel.Checkers Require Import Functions Soundness.

From LogRel Require TermNotations.

Import DeclarativeTypingData.
#[local] Existing Instances TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel PropConstructorsInjLogRel.


#[local] Definition infer (Γ : context) (t : term) : Fueled (exn errors term) :=
  (fueled (typing tconv) 1000 (inf_state;Γ;tt;t)).

#[local] Definition check (Γ : context) (T t : term) : Fueled (exn errors unit) := 
  (fueled (typing tconv) 1000 (check_state;Γ;T;t)).

#[local] Definition check_ty (Γ : context) (t : term) : Fueled (exn errors unit) := 
  (fueled (typing tconv) 1000 (wf_ty_state;Γ;tt;t)).

#[local] Definition conv_tm (Γ : context) (T: term) (t1 : term) (t2 : term) : Fueled (exn errors unit) :=
  (fueled _conv 1000 (tm_state;Γ;T;t1;t2)).


Ltac infer_auto :=
  match goal with
  | |- [ε |- ?t : ?T] =>
    assert [|- ε] by econstructor ;
      eassert (graph (typing tconv) (inf_state;ε;tt;t) (success _))
        as ?%(implem_typing_sound _ implem_tconv_sound)%algo_typing_sound
        by (apply (fueled_graph_sound (typing tconv) 1000 (inf_state;_)) ; reflexivity)
  end ; auto using implem_tconv_sound.

Ltac wf_ty_auto :=
  match goal with
  | |- [ε |- ?T] =>
      assert [|- ε] by econstructor ;
      eassert (graph (typing tconv) (wf_ty_state;ε;tt;T) (success _))
        as ?%(implem_typing_sound _ implem_tconv_sound)%algo_typing_sound
        by (apply (fueled_graph_sound (typing tconv) 1000 (wf_ty_state;_)) ; reflexivity)
  end ; auto using implem_tconv_sound.

Ltac check_auto :=
  match goal with
  | |- [ε |- ?t : ?T] =>
    assert [|- ε] by econstructor ;
    eassert (graph (typing tconv) (check_state;ε;T;t) (success _))
      as ?%(implem_typing_sound _ implem_tconv_sound)%algo_typing_sound
      by (apply (fueled_graph_sound (typing tconv) 1000 (check_state;_)) ; reflexivity) ;
    eassert (graph (typing tconv) (wf_ty_state;ε;tt;T) (success _))
      as ?%(implem_typing_sound _ implem_tconv_sound)%algo_typing_sound
      by (apply (fueled_graph_sound (typing tconv) 1000 (wf_ty_state;_)) ; reflexivity)
end ; auto using implem_tconv_sound.


Import TermNotations.

(** Graded fork: every binder, application and eliminator carries a grade
    (written [^ g]); the checker compares grades, so they must match. *)

(*** A series of example, each time the term in Coq first, then a proof that it type-checks
  in our system, proven via reification. *)

Check ((0;0) : ∑ x : nat, nat).

Goal ⟪ ε |- (0 : ℕ ;^ 1 0 : ℕ) : ℕ ×^ 1 ℕ⟫.
Proof.
  infer_auto.
Qed.
From LogRel.TypingProperties Require Import LogRelConsequences.

Succeed Check ((fun x => nat_rec (fun _ => nat) 0 (fun _ ih => S (S ih)) x) : nat -> nat).

Goal ⟪ε |- λ^ 1 ℕ, indℕ^ 1 1 ℕ 0 (λ^ 1 ℕ, λ^ 1 ℕ, x₀.+2) 2 : ℕ →^ 1 ℕ⟫.
Proof.
  infer_auto.
Qed.

Succeed Check (eq_refl : (nat_rect (fun _ => Type) nat (fun _ ih => nat -> ih) 3) = (nat -> nat -> nat -> nat)).

Goal ⟪ ε |- rfl □ (ℕ →^ 1 ℕ →^ 1 ℕ →^ 1 ℕ) :
  (ℕ →^ 1 ℕ →^ 1 ℕ →^ 1 ℕ) =⟨ □ ⟩ indℕ^ 1 1 □ ℕ (λ^ 1 ℕ, λ^ 1 □, ℕ →^ 1 x₀) 3⟫.
Proof.
  check_auto.
Qed.
(** Graded fork: the checker rejects a grade mismatch. The identity with grade 0
    does not check against a Π type of grade 1, ... *)
Example grade_mismatch_rejected :
  match check ε ⟪tm ℕ →^ 1 ℕ⟫ ⟪tm λ^ 0 ℕ, x₀⟫ with
  | Success (exception _) => True
  | _ => False
  end.
Proof. vm_compute. exact I. Qed.

(** ... nor does an application whose grade differs from the function's Π grade, ... *)
Example app_grade_mismatch_rejected :
  match infer ε ⟪tm (λ^ 1 ℕ, x₀) @^ 0 0⟫ with
  | Success (exception _) => True
  | _ => False
  end.
Proof. vm_compute. exact I. Qed.

(** ... nor does a projection whose grade differs from the pair's Σ grade, ... *)
Example fst_grade_mismatch_rejected :
  match infer ε ⟪tm (0 : ℕ ;^ 1 0 : ℕ).1^ 0⟫ with
  | Success (exception _) => True
  | _ => False
  end.
Proof. vm_compute. exact I. Qed.

Goal ⟪ ε |- (0 : ℕ ;^ 1 0 : ℕ).2^ 1 : ℕ⟫.
Proof.
  infer_auto.
Qed.

(** ... and conversion separates types that differ only in a grade. *)
Example conv_grade_mismatch_rejected :
  match conv_tm ε U ⟪tm ℕ →^ 0 ℕ⟫ ⟪tm ℕ →^ 1 ℕ⟫ with
  | Success (exception _) => True
  | _ => False
  end.
Proof. vm_compute. exact I. Qed.

(** The declarative side agrees (by type injectivity). *)
Example grade_mismatch_untypable :
  ¬ ⟪ ε |- λ^ 0 ℕ, x₀ : ℕ →^ 1 ℕ ⟫.
Proof.
  intros H%TypeInjectivityConsequences.lam_ty_grade.
  discriminate.
Qed.
