(** * LogRel.Graded.IntRT: copied from grade-rocq/theories/IntRT.v (only the import changed). *)
(** Intervals split by phase: a grade is a pair (runtime interval, total interval).

    The runtime interval [[a,b]] (b may be ∞) says how many times the program forces the
    variable when it runs; the total interval also counts ghost uses (in types, proofs,
    erased arguments).  Every kind of usage contract is an interval:
      unused             [0,0]          at most n    [0,n]
      at least n         [n,∞]          any (ω)      [0,∞]
      between a and b    [a,b]          exactly n    [n,n]
    In [IntExt.v] the phase was one bit joined by [+], so one runtime use plus one ghost
    use was the runtime grade [[2,2]] and lower ends bound nothing at runtime.  Here the
    two counts are kept apart: [+], [·] and [∧] act componentwise, a ghost use has runtime
    interval [[0,0]], and adding it leaves the runtime interval unchanged.

    Order: [p ≤ q] iff each interval of [p] contains the one of [q] (a wider interval is
    more permissive).  E = {runtime interval [0,0]} (whatever the ghost uses).
    0·∞ = 0.  nr follows [IntExt.v]: for [r = 0], [((1∧p)·n + s) ∧ (n + z)]; otherwise
    [[0,∞]·(n + s + z)], per component. *)
From Stdlib Require Import Bool Arith Lia PeanoNat Eqdep_dec.
From LogRel.Graded Require Import Modality.

Arguments Nat.min : simpl never.
Arguments Nat.max : simpl never.

(** * Upper ends: ℕ ∪ {∞} with 0·∞ = 0 *)
Definition ninf := option nat.  (* None = ∞ *)
Definition oadd (x y : ninf) : ninf :=
  match x, y with Some a, Some b => Some (a + b) | _, _ => None end.
Definition omul (x y : ninf) : ninf :=
  match x, y with
  | Some a, Some b => Some (a * b)
  | Some a, None => if a =? 0 then Some 0 else None
  | None, Some b => if b =? 0 then Some 0 else None
  | None, None => None end.
Definition omax (x y : ninf) : ninf :=
  match x, y with Some a, Some b => Some (Nat.max a b) | _, _ => None end.
Definition ois0 (x : ninf) : bool := match x with Some a => a =? 0 | None => false end.
Definition oleb (a : nat) (y : ninf) : bool := match y with None => true | Some b => a <=? b end.

(** nr on each end; [b] says whether [r] is 0 *)
Definition lnr (p : nat) (b : bool) (z s n : nat) : nat :=
  if b then Nat.min (Nat.min 1 p * n + s) (n + z) else 0.
Definition hnr (p : ninf) (b : bool) (z s n : ninf) : ninf :=
  if b then omax (oadd (omul (omax (Some 1) p) n) s) (oadd n z)
  else omul None (oadd (oadd n s) z).

Ltac nsplit :=
  repeat match goal with
  | |- context [Nat.min ?a ?b] =>
      let E := fresh in destruct (Nat.min_spec a b) as [[? E]|[? E]]; rewrite E in *; clear E
  | |- context [Nat.max ?a ?b] =>
      let E := fresh in destruct (Nat.max_spec a b) as [[? E]|[? E]]; rewrite E in *; clear E
  | H : context [Nat.min ?a ?b] |- _ =>
      let E := fresh in destruct (Nat.min_spec a b) as [[? E]|[? E]]; rewrite E in *; clear E
  | H : context [Nat.max ?a ?b] |- _ =>
      let E := fresh in destruct (Nat.max_spec a b) as [[? E]|[? E]]; rewrite E in *; clear E
  end.
Ltac osplit :=
  repeat match goal with
  | o : ninf |- _ => destruct o
  | b : bool |- _ => destruct b
  end; simpl in *;
  repeat (match goal with
  | |- context [?a =? 0] => destruct (Nat.eqb_spec a 0)
  | H : context [?a =? 0] |- _ => destruct (Nat.eqb_spec a 0)
  | H : Some _ = Some _ |- _ => injection H; clear H; intros
  | H : Some _ = None |- _ => discriminate H
  | H : None = Some _ |- _ => discriminate H
  end; simpl in *).
Ltac osolve := intros; osplit; try reflexivity; try discriminate; try congruence;
  try (f_equal; nsplit; nia); try (nsplit; nia);
  try (exfalso; nsplit; nia).

(** ** Laws of the lower ends (ℕ, +, ·, min) *)
Section Lo.
Lemma lnr_zero p b : lnr p b 0 0 0 = 0.
Proof. unfold lnr; destruct b; nsplit; nia. Qed.
End Lo.

(** * Intervals *)
Record I := mkI { lo : nat; hi : ninf; iwf : oleb lo hi = true }.

Lemma I_ext x y : lo x = lo y -> hi x = hi y -> x = y.
Proof.
  destruct x as [a b H], y as [a' b' H']; simpl. intros -> ->. f_equal. apply UIP_dec, bool_dec.
Qed.

Ltac wf := intros; unfold oleb in *; osplit; repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H end;
  try reflexivity; try (apply Nat.leb_le; nsplit; nia).

Lemma wf_add x y : oleb (lo x + lo y) (oadd (hi x) (hi y)) = true.
Proof. destruct x as [a b H], y as [c d K]; simpl. revert H K; wf. Qed.
Lemma wf_mul x y : oleb (lo x * lo y) (omul (hi x) (hi y)) = true.
Proof. destruct x as [a b H], y as [c d K]; simpl. revert H K; wf. Qed.
Lemma wf_meet x y : oleb (Nat.min (lo x) (lo y)) (omax (hi x) (hi y)) = true.
Proof. destruct x as [a b H], y as [c d K]; simpl. revert H K; wf. Qed.
Lemma wf_nr p b z s n :
  oleb (lnr (lo p) b (lo z) (lo s) (lo n)) (hnr (hi p) b (hi z) (hi s) (hi n)) = true.
Proof.
  destruct p as [p1 p2 Hp], z as [z1 z2 Hz], s as [s1 s2 Hs], n as [n1 n2 Hn]; simpl.
  unfold lnr, hnr. revert Hp Hz Hs Hn. wf.
Qed.

Definition iadd x y := mkI _ _ (wf_add x y).
Definition imul x y := mkI _ _ (wf_mul x y).
Definition imeet x y := mkI _ _ (wf_meet x y).
Definition inr p r z s n := mkI _ _ (wf_nr p (ois0 (hi r)) z s n).
Definition izero := mkI 0 (Some 0) eq_refl.
Definition ione := mkI 1 (Some 1) eq_refl.

Definition ninf_dec (x y : ninf) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition I_dec (x y : I) : {x = y} + {x <> y}.
Proof.
  destruct (Nat.eq_dec (lo x) (lo y)) as [E1|E1];
    [|right; intro E; apply E1; now rewrite E].
  destruct (ninf_dec (hi x) (hi y)) as [E2|E2];
    [left; now apply I_ext | right; intro E; apply E2; now rewrite E].
Defined.

(** Every law on intervals splits into one on lower ends (natural numbers with min) and
    one on upper ends (ℕ ∪ {∞} with max); each is closed by case analysis and [nia]. *)
Ltac lo_solve :=
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  | H : context [if ?b then _ else _] |- _ => destruct b
  end; nsplit; nia.
Ltac ilaw :=
  intros;
  repeat match goal with x : I |- _ => destruct x as [?l ?h ?w] end;
  repeat match goal with
  | H : @eq I _ _ |- _ =>
      let H1 := fresh in let H2 := fresh in
      pose proof (f_equal lo H) as H1; pose proof (f_equal hi H) as H2; clear H; simpl in H1, H2
  end;
  repeat match goal with H : oleb _ _ = true |- _ => clear H end;
  apply I_ext; simpl; unfold lnr, hnr in *;
  [ repeat match goal with H : @eq ninf _ _ |- _ => clear H end; lo_solve
  | repeat match goal with H : @eq nat _ _ |- _ => clear H end; osolve ].

Lemma i_add_assoc p q r : iadd (iadd p q) r = iadd p (iadd q r). Proof. ilaw. Qed.
Lemma i_add_comm p q : iadd p q = iadd q p. Proof. ilaw. Qed.
Lemma i_add_0_l p : iadd izero p = p. Proof. ilaw. Qed.
Lemma i_mul_assoc p q r : imul (imul p q) r = imul p (imul q r). Proof. ilaw. Qed.
Lemma i_mul_1_l p : imul ione p = p. Proof. ilaw. Qed.
Lemma i_mul_1_r p : imul p ione = p. Proof. ilaw. Qed.
Lemma i_mul_0_l p : imul izero p = izero. Proof. ilaw. Qed.
Lemma i_mul_0_r p : imul p izero = izero. Proof. ilaw. Qed.
Lemma i_mul_add_l p q r : imul p (iadd q r) = iadd (imul p q) (imul p r). Proof. ilaw. Qed.
Lemma i_mul_add_r p q r : imul (iadd q r) p = iadd (imul q p) (imul r p). Proof. ilaw. Qed.
Lemma i_meet_assoc p q r : imeet (imeet p q) r = imeet p (imeet q r). Proof. ilaw. Qed.
Lemma i_meet_comm p q : imeet p q = imeet q p. Proof. ilaw. Qed.
Lemma i_meet_idem p : imeet p p = p. Proof. ilaw. Qed.
Lemma i_add_meet p q r : iadd p (imeet q r) = imeet (iadd p q) (iadd p r). Proof. ilaw. Qed.
Lemma i_mul_meet_l p q r : imul p (imeet q r) = imeet (imul p q) (imul p r). Proof. ilaw. Qed.
Lemma i_mul_meet_r p q r : imul (imeet q r) p = imeet (imul q p) (imul r p). Proof. ilaw. Qed.

Lemma i_nr_base p r z s n : n = imeet n izero -> inr p r z s n = imeet (inr p r z s n) z.
Proof. ilaw. Qed.
Lemma i_nr_step p r z s n :
  inr p r z s n = imeet (inr p r z s n) (iadd (iadd s (imul p n)) (imul r (inr p r z s n))).
Proof. ilaw. Qed.
Lemma i_nr_mono p r z s n z' s' n' :
  z = imeet z z' -> s = imeet s s' -> n = imeet n n' ->
  inr p r z s n = imeet (inr p r z s n) (inr p r z' s' n').
Proof. ilaw. Qed.
Lemma i_nr_subdistr p r z s n q :
  imul (inr p r z s n) q = imeet (imul (inr p r z s n) q) (inr p r (imul z q) (imul s q) (imul n q)).
Proof. ilaw. Qed.
Lemma i_nr_interchange p r z s n z' s' n' :
  iadd (inr p r z s n) (inr p r z' s' n')
  = imeet (iadd (inr p r z s n) (inr p r z' s' n')) (inr p r (iadd z z') (iadd s s') (iadd n n')).
Proof. ilaw. Qed.

(** What [natrec] needs from nr in [Count.v] (on one interval). *)
Lemma i_NZ p r : inr p r izero izero izero = izero. Proof. ilaw. Qed.
Lemma i_N0 p r z s n : inr p r z s n = imeet (inr p r z s n) (iadd n z). Proof. ilaw. Qed.
Lemma i_N1 p r z s a m :
  inr p r z s (iadd a m)
  = imeet (inr p r z s (iadd a m)) (iadd a (iadd s (iadd (imul p m) (imul r (inr p r z s m))))).
Proof. ilaw. Qed.

(** * Pairs (runtime interval, total interval) *)
Definition GRT := (I * I)%type.
Definition padd (p q : GRT) : GRT := (iadd (fst p) (fst q), iadd (snd p) (snd q)).
Definition pmul (p q : GRT) : GRT := (imul (fst p) (fst q), imul (snd p) (snd q)).
Definition pmeet (p q : GRT) : GRT := (imeet (fst p) (fst q), imeet (snd p) (snd q)).
Definition pnr (p r z s n : GRT) : GRT :=
  (inr (fst p) (fst r) (fst z) (fst s) (fst n), inr (snd p) (snd r) (snd z) (snd s) (snd n)).
Definition pinE (p : GRT) : bool := ois0 (hi (fst p)).
Definition pzero : GRT := (izero, izero).
Definition pone : GRT := (ione, ione).
Definition GRT_dec (p q : GRT) : {p = q} + {p <> q}.
Proof. decide equality; apply I_dec. Defined.

Ltac pdestr :=
  intros; repeat match goal with x : GRT |- _ => destruct x | x : (I * I)%type |- _ => destruct x end;
  unfold padd, pmul, pmeet, pnr, pzero, pone, pinE in *; simpl in *;
  repeat match goal with H : (_, _) = (_, _) |- _ => injection H; clear H; intros end.
Ltac plaw L := pdestr; f_equal; apply L; assumption.
Ltac pinE_tac :=
  pdestr;
  repeat match goal with
  | H : @eq I _ _ |- _ => pose proof (f_equal hi H); clear H
  | x : I |- _ => destruct x as [?l ?h ?w]
  end;
  unfold iadd, imul, imeet, inr, lnr, hnr, oleb in *; simpl in *; osplit;
  repeat match goal with H : (_ <=? _) = true |- _ => apply Nat.leb_le in H end;
  try reflexivity; try discriminate; try (split; reflexivity);
  try (exfalso; nsplit; nia); try (nsplit; nia).

Definition RT : Modality.
Proof.
  refine {| M := GRT; zero := pzero; one := pone; add := padd; mul := pmul; meet := pmeet;
            nr := pnr; inE := pinE; eq_dec := GRT_dec |}.
  - abstract (plaw i_add_assoc).
  - abstract (plaw i_add_comm).
  - abstract (plaw i_add_0_l).
  - abstract (plaw i_mul_assoc).
  - abstract (plaw i_mul_1_l).
  - abstract (plaw i_mul_1_r).
  - abstract (plaw i_mul_0_l).
  - abstract (plaw i_mul_0_r).
  - abstract (plaw i_mul_add_l).
  - abstract (plaw i_mul_add_r).
  - abstract (plaw i_meet_assoc).
  - abstract (plaw i_meet_comm).
  - abstract (plaw i_meet_idem).
  - abstract (plaw i_add_meet).
  - abstract (plaw i_mul_meet_l).
  - abstract (plaw i_mul_meet_r).
  - abstract (plaw i_nr_base).
  - abstract (plaw i_nr_step).
  - abstract (plaw i_nr_mono).
  - abstract (plaw i_nr_subdistr).
  - abstract (plaw i_nr_interchange).
  - reflexivity.
  - reflexivity.
  - abstract pinE_tac.
  - abstract pinE_tac.
  - abstract pinE_tac.
  - abstract pinE_tac.
  - abstract pinE_tac.
  - abstract pinE_tac.
  - abstract pinE_tac.
Defined.
