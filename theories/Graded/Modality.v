(** * LogRel.Graded.Modality: copied from grade-rocq/theories/Modality.v (same record and laws). *)
(** Abstract modality structure with an erasure ideal.
    Follows Abel–Danielsson–Eriksson (journal version, arXiv 2603.29716, Def. 3.1):
    a semiring with a meet-semilattice, [+] and [·] distributing over meet, and an
    [nr] function for ℕ-recursion.  The order is [p ≤ q := p = p ∧ q]
    ("p may be used where q is demanded").
    Generalisation (this project): erasure is given by a set [E] (boolean predicate)
    instead of the single grade 0.  "Well-behaved zero" (Def. 6.1) becomes the
    ideal laws below; E = {0} recovers it. *)
From Stdlib Require Import Bool Setoid.

Record Modality := {
  M : Type;
  zero : M; one : M;
  add : M -> M -> M; mul : M -> M -> M; meet : M -> M -> M;
  nr : M -> M -> M -> M -> M -> M;  (* nr p r qz qs qn *)
  inE : M -> bool;
  eq_dec : forall p q : M, {p = q} + {p <> q};

  add_assoc : forall p q r, add (add p q) r = add p (add q r);
  add_comm  : forall p q, add p q = add q p;
  add_0_l   : forall p, add zero p = p;
  mul_assoc : forall p q r, mul (mul p q) r = mul p (mul q r);
  mul_1_l   : forall p, mul one p = p;
  mul_1_r   : forall p, mul p one = p;
  mul_0_l   : forall p, mul zero p = zero;
  mul_0_r   : forall p, mul p zero = zero;
  mul_add_l : forall p q r, mul p (add q r) = add (mul p q) (mul p r);
  mul_add_r : forall p q r, mul (add q r) p = add (mul q p) (mul r p);

  meet_assoc : forall p q r, meet (meet p q) r = meet p (meet q r);
  meet_comm  : forall p q, meet p q = meet q p;
  meet_idem  : forall p, meet p p = p;
  add_meet   : forall p q r, add p (meet q r) = meet (add p q) (add p r);
  mul_meet_l : forall p q r, mul p (meet q r) = meet (mul p q) (mul p r);
  mul_meet_r : forall p q r, mul (meet q r) p = meet (mul q p) (mul r p);

  nr_base  : forall p r z s n, n = meet n zero -> nr p r z s n = meet (nr p r z s n) z;
  nr_step  : forall p r z s n,
      nr p r z s n = meet (nr p r z s n) (add (add s (mul p n)) (mul r (nr p r z s n)));
  nr_mono  : forall p r z s n z' s' n',
      z = meet z z' -> s = meet s s' -> n = meet n n' ->
      nr p r z s n = meet (nr p r z s n) (nr p r z' s' n');
  nr_subdistr : forall p r z s n q,
      mul (nr p r z s n) q = meet (mul (nr p r z s n) q) (nr p r (mul z q) (mul s q) (mul n q));
  nr_interchange : forall p r z s n z' s' n',
      add (nr p r z s n) (nr p r z' s' n')
      = meet (add (nr p r z s n) (nr p r z' s' n')) (nr p r (add z z') (add s s') (add n n'));

  (* erasure ideal *)
  inE_zero  : inE zero = true;
  inE_one   : inE one = false;
  inE_mul_l : forall p q, inE q = true -> inE (mul p q) = true;
  inE_mul_r : forall p q, inE p = true -> inE (mul p q) = true;
  inE_add   : forall p q, inE (add p q) = true -> inE p = true /\ inE q = true;
  inE_prime : forall p q, inE (mul p q) = true -> inE p = true \/ inE q = true;
  inE_meet  : forall p q, inE (meet p q) = true -> inE p = true /\ inE q = true;
  inE_up    : forall p q, inE p = true -> p = meet p q -> inE q = true;
  inE_nr    : forall p r z s n, inE (nr p r z s n) = true ->
      inE z = true /\ inE s = true /\ inE n = true
}.

Section Theory.
Variable R : Modality.
Notation "p + q" := (add R p q).
Notation "p * q" := (mul R p q).
Notation "p ∧ q" := (meet R p q) (at level 40).
Definition le (p q : M R) : Prop := p = p ∧ q.
Notation "p ≤ q" := (le p q) (at level 70).

Lemma le_refl p : p ≤ p.  Proof. unfold le; now rewrite meet_idem. Qed.
Lemma le_trans p q r : p ≤ q -> q ≤ r -> p ≤ r.
Proof. unfold le; intros H1 H2. rewrite H1. rewrite meet_assoc, <- H2. reflexivity. Qed.
Lemma le_antisym p q : p ≤ q -> q ≤ p -> p = q.
Proof. unfold le; intros H1 H2. transitivity (p ∧ q); [exact H1|]. rewrite meet_comm. symmetry. exact H2. Qed.
Lemma meet_le_l p q : p ∧ q ≤ p.
Proof. unfold le. rewrite meet_assoc, (meet_comm _ q p), <- meet_assoc, meet_idem. reflexivity. Qed.
Lemma meet_le_r p q : p ∧ q ≤ q.
Proof. unfold le. now rewrite meet_assoc, meet_idem. Qed.
Lemma meet_glb c p q : c ≤ p -> c ≤ q -> c ≤ p ∧ q.
Proof. unfold le; intros H1 H2. rewrite <- meet_assoc, <- H1. exact H2. Qed.
Lemma add_mono_l p q r : p ≤ q -> r + p ≤ r + q.
Proof. unfold le; intro H. rewrite <- add_meet. now rewrite <- H. Qed.
Lemma add_mono p q p' q' : p ≤ q -> p' ≤ q' -> p + p' ≤ q + q'.
Proof.
  intros H H'. apply le_trans with (q + p').
  - rewrite (add_comm R p p'), (add_comm R q p'). now apply add_mono_l.
  - now apply add_mono_l.
Qed.
Lemma mul_mono_l p q r : p ≤ q -> r * p ≤ r * q.
Proof. unfold le; intro H. rewrite <- mul_meet_l. now rewrite <- H. Qed.
Lemma mul_mono_r p q r : p ≤ q -> p * r ≤ q * r.
Proof. unfold le; intro H. rewrite <- mul_meet_r. now rewrite <- H. Qed.
Lemma mul_mono p q p' q' : p ≤ q -> p' ≤ q' -> p * p' ≤ q * q'.
Proof. intros. apply le_trans with (q * p'); [now apply mul_mono_r | now apply mul_mono_l]. Qed.

End Theory.
