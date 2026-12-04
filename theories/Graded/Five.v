(** * LogRel.Graded.Five: copied from grade-rocq/theories/Five.v (only the import changed). *)
(** The five-element structure {0, ε, π, 1, ω} for Verus [tracked].
    ε = erased & linear (tracked), π = erased & unrestricted (ghost),
    1 = runtime & linear, ω = runtime & unrestricted.  E = {0, ε, π}.
    All laws are proved by exhaustive kernel computation (finite case split). *)
From Stdlib Require Import Bool List.
Import ListNotations.
From LogRel.Graded Require Import Modality.

Inductive G5 := O | Ep | Pi | I | W.
Definition all5 := [O; Ep; Pi; I; W].
Lemma all5_complete x : In x all5. Proof. destruct x; simpl; tauto. Qed.
Definition eqb5 (p q : G5) : bool :=
  match p, q with O,O | Ep,Ep | Pi,Pi | I,I | W,W => true | _,_ => false end.
Lemma eqb5_spec p q : eqb5 p q = true <-> p = q. Proof. destruct p, q; simpl; split; congruence. Qed.
Definition G5_dec (p q : G5) : {p = q} + {p <> q}. Proof. decide equality. Defined.
Definition add5 (p q : G5) : G5 :=
  match p, q with
  | O, O => O
  | O, Ep => Ep
  | O, Pi => Pi
  | O, I => I
  | O, W => W
  | Ep, O => Ep
  | Ep, Ep => Pi
  | Ep, Pi => Pi
  | Ep, I => W
  | Ep, W => W
  | Pi, O => Pi
  | Pi, Ep => Pi
  | Pi, Pi => Pi
  | Pi, I => W
  | Pi, W => W
  | I, O => I
  | I, Ep => W
  | I, Pi => W
  | I, I => W
  | I, W => W
  | W, O => W
  | W, Ep => W
  | W, Pi => W
  | W, I => W
  | W, W => W
  end.
Definition mul5 (p q : G5) : G5 :=
  match p, q with
  | O, O => O
  | O, Ep => O
  | O, Pi => O
  | O, I => O
  | O, W => O
  | Ep, O => O
  | Ep, Ep => Ep
  | Ep, Pi => Pi
  | Ep, I => Ep
  | Ep, W => Pi
  | Pi, O => O
  | Pi, Ep => Pi
  | Pi, Pi => Pi
  | Pi, I => Pi
  | Pi, W => Pi
  | I, O => O
  | I, Ep => Ep
  | I, Pi => Pi
  | I, I => I
  | I, W => W
  | W, O => O
  | W, Ep => Pi
  | W, Pi => Pi
  | W, I => W
  | W, W => W
  end.
Definition meet5 (p q : G5) : G5 :=
  match p, q with
  | O, O => O
  | O, Ep => Ep
  | O, Pi => Pi
  | O, I => I
  | O, W => W
  | Ep, O => Ep
  | Ep, Ep => Ep
  | Ep, Pi => Pi
  | Ep, I => I
  | Ep, W => W
  | Pi, O => Pi
  | Pi, Ep => Pi
  | Pi, Pi => Pi
  | Pi, I => W
  | Pi, W => W
  | I, O => I
  | I, Ep => I
  | I, Pi => W
  | I, I => I
  | I, W => W
  | W, O => W
  | W, Ep => W
  | W, Pi => W
  | W, I => W
  | W, W => W
  end.
Definition inE5 (p : G5) : bool := match p with O | Ep | Pi => true | _ => false end.
Definition le5b (p q : G5) : bool := eqb5 p (meet5 p q).
(** nr: Abel–Danielsson–Eriksson's affine nr transplanted
    (r = 0; r with multiplicity 1 (ε or 1); otherwise). *)
Definition nr5 (p r z s n : G5) : G5 :=
  match r with
  | O => meet5 (add5 (mul5 (meet5 I p) n) s) (add5 n z)
  | Ep | I => add5 (add5 (mul5 (add5 I p) n) (mul5 W s)) z
  | _ => mul5 W (add5 (add5 n s) z)
  end.


Definition fa (f : G5 -> bool) := forallb f all5.
Lemma fa_ok f : fa f = true -> forall x, f x = true.
Proof. intros H x. unfold fa in H. rewrite forallb_forall in H. apply H, all5_complete. Qed.

Ltac ex := intros; repeat match goal with x : G5 |- _ => destruct x; clear x end;
           try reflexivity; try (simpl; first [tauto | discriminate | split; reflexivity | auto]).
Ltac ex_imp := intros; repeat match goal with x : G5 |- _ => destruct x; clear x end;
           vm_compute in *; first [reflexivity | discriminate | tauto | (split; reflexivity) | (repeat split; reflexivity) | congruence].

Definition nr_mono_b := fa (fun p => fa (fun r => fa (fun z => fa (fun s => fa (fun n =>
  fa (fun z' => fa (fun s' => fa (fun n' =>
   implb (eqb5 z (meet5 z z') && eqb5 s (meet5 s s') && eqb5 n (meet5 n n'))
         (eqb5 (nr5 p r z s n) (meet5 (nr5 p r z s n) (nr5 p r z' s' n'))))))))))).
Lemma nr_mono_b_ok : nr_mono_b = true. Proof. vm_compute. reflexivity. Qed.
Definition nr_inter_b := fa (fun p => fa (fun r => fa (fun z => fa (fun s => fa (fun n =>
  fa (fun z' => fa (fun s' => fa (fun n' =>
   eqb5 (add5 (nr5 p r z s n) (nr5 p r z' s' n'))
        (meet5 (add5 (nr5 p r z s n) (nr5 p r z' s' n')) (nr5 p r (add5 z z') (add5 s s') (add5 n n'))))))))))).
Lemma nr_inter_b_ok : nr_inter_b = true. Proof. vm_compute. reflexivity. Qed.

Definition Five : Modality.
Proof.
  refine {| M := G5; zero := O; one := I; add := add5; mul := mul5; meet := meet5;
            nr := nr5; inE := inE5; eq_dec := G5_dec |}.
  1-16: abstract ex.
  { (* nr_base *) abstract ex_imp.
  }
  { (* nr_step *) abstract ex.
  }
  { (* nr_mono *)
    intros p r z s n z' s' n' H1 H2 H3.
    pose proof (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ nr_mono_b_ok p) r) z) s) n) z') s') n') as Hb.
    cbv beta in Hb. rewrite <- H1, <- H2, <- H3 in Hb.
    rewrite !(proj2 (eqb5_spec _ _) eq_refl) in Hb. simpl in Hb. now apply eqb5_spec.
  }
  { (* nr_subdistr *) abstract ex.
  }
  { (* nr_interchange *)
    intros p r z s n z' s' n'.
    pose proof (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ nr_inter_b_ok p) r) z) s) n) z') s') n') as Hb.
    cbv beta in Hb. now apply eqb5_spec.
  }
  all: abstract ex_imp.
Defined.

