(** * LogRel.Graded.Frac: copied from grade-rocq/theories/Frac.v (only the import changed). *)
(** Fractional permissions with an unbounded element:
    {0} ∪ {erased, runtime} × (ℚ>0 ∪ {∞}).
    Order: p ≤ q iff q = 0, or (runtime(q) → runtime(p)) and frac(p) ≥ frac(q).
    So 0 is the top, meet takes the larger fraction, ∞ is the most permissive amount.
    E = {0} ∪ erased.  ∞ is needed only for nr (r ≠ 0 case). *)
From Stdlib Require Import Bool QArith Qcanon Psatz Lqa Eqdep_dec.
From LogRel.Graded Require Import Modality.

Arguments Qred : simpl never.
Arguments Qmult : simpl never.
Arguments Qplus : simpl never.

Definition qinf := option Qc.   (* None = ∞ *)
Definition qpos (q : Qc) : bool := if Qclt_le_dec 0 q then true else false.
Definition wfq (x : qinf) : bool := match x with None => true | Some q => qpos q end.

Inductive F := FZ | FN (ph : bool) (f : qinf) (H : wfq f = true).

Lemma FN_ext a f H a' f' H' : a = a' -> f = f' -> FN a f H = FN a' f' H'.
Proof. intros -> ->. f_equal. apply UIP_dec, bool_dec. Qed.

Definition raw (g : F) : option (bool * qinf) := match g with FZ => None | FN a f _ => Some (a, f) end.

Definition qmax (a b : Qc) : Qc := if Qclt_le_dec a b then b else a.
Definition fadd (x y : qinf) : qinf := match x, y with Some a, Some b => Some (a + b) | _, _ => None end.
Definition fmul (x y : qinf) : qinf := match x, y with Some a, Some b => Some (a * b) | _, _ => None end.
Definition fmax (x y : qinf) : qinf := match x, y with Some a, Some b => Some (qmax a b) | _, _ => None end.

Lemma Qred_eq x : Qred x == x. Proof. apply Qred_correct. Qed.
Ltac qc2q :=
  repeat match goal with
  | H : @eq Qc ?x ?y |- _ =>
      let H' := fresh in assert (H' : this x == this y) by (rewrite H; reflexivity); clear H
  end;
  unfold qpos, qmax, Qcle, Qclt, Qcplus, Qcmult in *; simpl in *;
  repeat match goal with
  | |- @eq Qc _ _ => apply Qc_is_canon
  end; simpl in *; repeat rewrite Qred_eq in *.
Ltac qdec := repeat match goal with
  | |- context [Qclt_le_dec ?a ?b] => destruct (Qclt_le_dec a b)
  | H : context [Qclt_le_dec ?a ?b] |- _ => destruct (Qclt_le_dec a b)
  end.

Lemma wf_fadd x y : wfq x = true -> wfq y = true -> wfq (fadd x y) = true.
Proof. destruct x, y; simpl; auto. unfold qpos; intros; qdec; try discriminate; reflexivity || (exfalso; qc2q; lra). Qed.
Lemma wf_fmul x y : wfq x = true -> wfq y = true -> wfq (fmul x y) = true.
Proof. destruct x, y; simpl; auto. unfold qpos; intros; qdec; try discriminate; reflexivity || (exfalso; qc2q; nra). Qed.
Lemma wf_fmax x y : wfq x = true -> wfq y = true -> wfq (fmax x y) = true.
Proof. destruct x, y; simpl; auto. unfold qpos, qmax; intros; qdec; try discriminate; try reflexivity; exfalso; qc2q; lra. Qed.

Definition fgadd (p q : F) : F :=
  match p, q with
  | FZ, _ => q | _, FZ => p
  | FN a f H, FN a' f' H' => FN (a || a') (fadd f f') (wf_fadd f f' H H') end.
Definition fgmul (p q : F) : F :=
  match p, q with
  | FZ, _ => FZ | _, FZ => FZ
  | FN a f H, FN a' f' H' => FN (a && a') (fmul f f') (wf_fmul f f' H H') end.
Definition fgmeet (p q : F) : F :=
  match p, q with
  | FZ, _ => q | _, FZ => p
  | FN a f H, FN a' f' H' => FN (a || a') (fmax f f') (wf_fmax f f' H H') end.
Definition fgone : F := FN true (Some 1) eq_refl.
Definition fgOmega : F := FN true None eq_refl.
Definition fginE (p : F) : bool := match p with FZ => true | FN a _ _ => negb a end.
Definition fgnr (p r z s n : F) : F :=
  match r with
  | FZ => fgmeet (fgadd (fgmul (fgmeet fgone p) n) s) (fgadd n z)
  | FN _ _ _ => fgmul fgOmega (fgadd (fgadd n s) z)
  end.

Definition F_dec (p q : F) : {p = q} + {p <> q}.
Proof.
  destruct p as [|a f H], q as [|a' f' H']; try (right; discriminate); [left; reflexivity|].
  assert (Hf : {f = f'} + {f <> f'}) by (decide equality; apply Qc_eq_dec).
  destruct (bool_dec a a'), Hf; subst;
    try (left; apply FN_ext; reflexivity);
    right; intro E; apply (f_equal raw) in E; simpl in E; injection E; intros; contradiction.
Defined.

Ltac fsplit := repeat match goal with x : F |- _ => destruct x as [|? ? ?] end.
Ltac fhyp := repeat match goal with
  | E : ?x = ?x |- _ => clear E
  | E : FN _ _ _ = FN _ _ _ |- _ => apply (f_equal raw) in E; simpl in E; injection E; clear E; intros
  | E : FZ = FN _ _ _ |- _ => discriminate E
  | E : FN _ _ _ = FZ |- _ => discriminate E
  end.
Ltac osplit := repeat (match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x
  end; simpl in *).
Ltac ohyp := repeat match goal with
  | H : Some _ = Some _ |- _ => injection H; clear H; intros
  | H : Some _ = None |- _ => discriminate H
  | H : None = Some _ |- _ => discriminate H
  | H : qpos _ = true |- _ => unfold qpos in H
  end.
Ltac qfin := unfold qmax in *; qdec; try discriminate; try reflexivity;
  try (exfalso; qc2q; nra); try (qc2q; nra).
Ltac btac := repeat match goal with b : bool |- _ => destruct b end; simpl in *;
  try reflexivity; try discriminate; try congruence;
  try (split; reflexivity); try (left; reflexivity); try (right; reflexivity);
  intuition (try discriminate; try congruence).
Ltac comp1 := match goal with
  | |- @eq bool _ _ => btac
  | |- Some _ = Some _ => apply (f_equal Some); qfin
  | |- None = None => reflexivity
  | |- @eq (option Qc) _ _ => qfin
  | |- _ => btac
  end.
Ltac flaw := intros; fsplit; simpl in *; fhyp; simpl in *; unfold fadd, fmul, fmax in *; osplit; ohyp;
  try reflexivity; try discriminate;
  try (apply FN_ext; simpl); comp1.

Section L.
Notation "p + q" := (fgadd p q). Notation "p * q" := (fgmul p q). Notation "p ∧ q" := (fgmeet p q) (at level 40).
Lemma f_add_assoc p q r : (p + q) + r = p + (q + r). Proof. flaw. Qed.
Lemma f_add_comm p q : p + q = q + p. Proof. flaw. Qed.
Lemma f_mul_assoc p q r : (p * q) * r = p * (q * r). Proof. flaw. Qed.
Lemma f_mul_add_l p q r : p * (q + r) = p * q + p * r. Proof. flaw. Qed.
Lemma f_mul_add_r p q r : (q + r) * p = q * p + r * p. Proof. flaw. Qed.
Lemma f_meet_assoc p q r : (p ∧ q) ∧ r = p ∧ (q ∧ r). Proof. flaw. Qed.
Lemma f_meet_comm p q : p ∧ q = q ∧ p. Proof. flaw. Qed.
Lemma f_meet_idem p : p ∧ p = p. Proof. flaw. Qed.
Lemma f_add_meet p q r : p + (q ∧ r) = (p + q) ∧ (p + r). Proof. flaw. Qed.
Lemma f_mul_meet_l p q r : p * (q ∧ r) = (p * q) ∧ (p * r). Proof. flaw. Qed.
Lemma f_mul_meet_r p q r : (q ∧ r) * p = (q * p) ∧ (r * p). Proof. flaw. Qed.
Lemma f_mul_1_l p : fgone * p = p. Proof. flaw. Qed.
Lemma f_mul_1_r p : p * fgone = p. Proof. flaw. Qed.
Lemma f_inE_mul_l p q : fginE q = true -> fginE (p * q) = true. Proof. flaw. Qed.
Lemma f_inE_mul_r p q : fginE p = true -> fginE (p * q) = true. Proof. flaw. Qed.
Lemma f_inE_add p q : fginE (p + q) = true -> fginE p = true /\ fginE q = true. Proof. flaw. Qed.
Lemma f_inE_prime p q : fginE (p * q) = true -> fginE p = true \/ fginE q = true. Proof. flaw. Qed.
Lemma f_inE_meet p q : fginE (p ∧ q) = true -> fginE p = true /\ fginE q = true. Proof. flaw. Qed.
Lemma f_inE_up p q : fginE p = true -> p = p ∧ q -> fginE q = true. Proof. flaw. Qed.
Lemma f_inE_nr p r z s n : fginE (fgnr p r z s n) = true -> fginE z = true /\ fginE s = true /\ fginE n = true. Proof. flaw. Qed.
Lemma f_nr_base p r z s n : n = n ∧ FZ -> fgnr p r z s n = fgnr p r z s n ∧ z. Proof. flaw. Qed.
Lemma f_nr_step p r z s n : fgnr p r z s n = fgnr p r z s n ∧ ((s + p * n) + r * fgnr p r z s n). Proof. flaw. Qed.
Lemma f_nr_subdistr p r z s n q : fgnr p r z s n * q = (fgnr p r z s n * q) ∧ fgnr p r (z * q) (s * q) (n * q). Proof. flaw. Qed.

(** nr_mono and nr_interchange quantify over 8 grades; a direct case split runs out of
    memory, so they are derived from small order lemmas. *)
Definition fle p q := p = p ∧ q.
Lemma fle_refl p : fle p p. Proof. unfold fle; now rewrite f_meet_idem. Qed.
Lemma fle_trans p q r : fle p q -> fle q r -> fle p r.
Proof. unfold fle; intros H1 H2. rewrite H1, f_meet_assoc, <- H2. reflexivity. Qed.
Lemma fle_add a b c d : fle a b -> fle c d -> fle (a + c) (b + d). Proof. unfold fle. flaw. Qed.
Lemma fle_mul a b c d : fle a b -> fle c d -> fle (a * c) (b * d). Proof. unfold fle. flaw. Qed.
Lemma fle_meet a b c d : fle a b -> fle c d -> fle (a ∧ c) (b ∧ d). Proof. unfold fle. flaw. Qed.
Lemma fle_meet_add a b c d : fle ((a ∧ b) + (c ∧ d)) ((a + c) ∧ (b + d)). Proof. unfold fle. flaw. Qed.
Lemma f_eq1 x n s n' s' : (x * n + s) + (x * n' + s') = x * (n + n') + (s + s'). Proof. flaw. Qed.
Lemma f_eq2 n z n' z' : (n + z) + (n' + z') = (n + n') + (z + z'). Proof. flaw. Qed.

Lemma f_nr_mono p r z s n z' s' n' : z = z ∧ z' -> s = s ∧ s' -> n = n ∧ n' ->
  fgnr p r z s n = fgnr p r z s n ∧ fgnr p r z' s' n'.
Proof.
  intros Hz Hs Hn. change (fle (fgnr p r z s n) (fgnr p r z' s' n')). destruct r; cbn [fgnr].
  - apply fle_meet; apply fle_add; try assumption. apply fle_mul; [apply fle_refl|assumption].
  - apply fle_mul; [apply fle_refl|]. repeat apply fle_add; assumption.
Qed.
Lemma f_nr_interchange p r z s n z' s' n' :
  fgnr p r z s n + fgnr p r z' s' n' = (fgnr p r z s n + fgnr p r z' s' n') ∧ fgnr p r (z + z') (s + s') (n + n').
Proof.
  change (fle (fgnr p r z s n + fgnr p r z' s' n') (fgnr p r (z + z') (s + s') (n + n'))). destruct r; cbn [fgnr].
  - rewrite <- (f_eq1 (fgone ∧ p) n s n' s'), <- (f_eq2 n z n' z'). apply fle_meet_add.
  - rewrite <- f_mul_add_l. apply fle_mul; [apply fle_refl|].
    rewrite (f_eq2 (n + s) z (n' + s') z'), (f_eq2 n s n' s'). apply fle_refl.
Qed.
End L.

Definition FracMod : Modality.
Proof.
  refine {| M := F; zero := FZ; one := fgone; add := fgadd; mul := fgmul; meet := fgmeet;
            nr := fgnr; inE := fginE; eq_dec := F_dec;
            add_assoc := f_add_assoc; add_comm := f_add_comm; mul_assoc := f_mul_assoc;
            mul_1_l := f_mul_1_l; mul_1_r := f_mul_1_r;
            mul_add_l := f_mul_add_l; mul_add_r := f_mul_add_r;
            meet_assoc := f_meet_assoc; meet_comm := f_meet_comm; meet_idem := f_meet_idem;
            add_meet := f_add_meet; mul_meet_l := f_mul_meet_l; mul_meet_r := f_mul_meet_r;
            nr_base := f_nr_base; nr_step := f_nr_step; nr_mono := f_nr_mono;
            nr_subdistr := f_nr_subdistr; nr_interchange := f_nr_interchange;
            inE_mul_l := f_inE_mul_l; inE_mul_r := f_inE_mul_r; inE_add := f_inE_add;
            inE_prime := f_inE_prime; inE_meet := f_inE_meet; inE_up := f_inE_up;
            inE_nr := f_inE_nr |}.
  all: abstract flaw.
Defined.
