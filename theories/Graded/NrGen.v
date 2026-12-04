(** * LogRel.Graded.NrGen: copied from grade-rocq/theories/NrGen.v (only the import changed). *)
(** * Eliminator grades for finitary inductive types (work-order item 3, stage I1).

    A finitary inductive type is given by its constructors; constructor [i] has [k_i]
    recursive arguments.  Its eliminator [elim^r n (s_1 … s_m)] uses the scrutinee [n]
    and the branches [s_i]; [r] is the grade of each induction hypothesis.  Following
    Eriksson, Abel and Danielsson ("On Recursion in Graded Modal Type Theory", ICFP 2026),
    who treat ℕ only, the usage of the eliminator is split as [x · n + χ]:

    - [χ] is the usage contributed by the branches: a greatest solution of
      [χ ≤ z_i + k_i · (r · χ)] for every constructor [i], where [z_i] is the usage of
      branch [i] (its free variables).  A branch with [k_i] induction hypotheses
      runs once for this node and [r] times for each of the [k_i] subtrees.
    - [x] is the grade of the scrutinee: a greatest solution of [x ≤ 1],
      [x ≤ p] for every non-recursive argument grade [p] of a branch, and
      [x ≤ p' + r · x] for every recursive argument (grade [p'] as a value, [r] times
      through its induction hypothesis).

    This file is generic over the modality: it states what an operator for [χ] (and for
    [x]) must satisfy — the fixpoint inequality and greatestness — and derives from these
    two alone the laws the usage judgment needs under substitution: monotonicity, and the
    sub-distributivity over [+] and right multiplication (the generalisations of
    [nr_interchange] and [nr_subdistr]).  The instances are in [NrGenInst.v]. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From LogRel.Graded Require Import Modality.

Section Gen.
Variable R : Modality.
Notation M := (M R).
Notation "p + q" := (add R p q).
Notation "p * q" := (mul R p q).
Notation "p ∧ q" := (meet R p q) (at level 40).
Notation "p ≤ q" := (le R p q) (at level 70).

(** [k · y] as a [k]-fold sum. *)
Fixpoint kmul (k : nat) (y : M) : M := match k with 0 => zero R | S k => y + kmul k y end.

Lemma kmul_add k y y' : kmul k (y + y') = kmul k y + kmul k y'.
Proof.
  induction k as [|k IH]; simpl; [now rewrite add_0_l|]. rewrite IH.
  rewrite !add_assoc. f_equal. rewrite <- !add_assoc. f_equal. apply add_comm.
Qed.

Lemma kmul_mulr k y q : kmul k y * q = kmul k (y * q).
Proof. induction k as [|k IH]; simpl; [apply mul_0_l|]. now rewrite mul_add_r, IH. Qed.

Lemma kmul_mono k y y' : y ≤ y' -> kmul k y ≤ kmul k y'.
Proof. intros H. induction k; simpl; [apply le_refl|]. now apply add_mono. Qed.

(** A signature is the list of recursive arities [k :: ks] of its constructors (at least
    one: the empty type has its own eliminator); constructor [i] has arity
    [ar k ks i].  The branch usages are a function [z] from constructor numbers. *)
Definition ar (k : nat) (ks : list nat) (i : nat) : nat := nth i (k :: ks) 0.

Definition step (r : M) (k : nat) (z c : M) : M := z + kmul k (r * c).

(** [F r k ks z c]: the meet of the constructor steps. *)
Fixpoint F (r : M) (k : nat) (ks : list nat) (z : nat -> M) (c : M) : M :=
  match ks with
  | [] => step r k (z 0) c
  | k' :: ks => step r k (z 0) c ∧ F r k' ks (fun i => z (S i)) c
  end.

Lemma F_glb r k ks z c d :
  (forall i, i <= length ks -> d ≤ step r (ar k ks i) (z i) c) -> d ≤ F r k ks z c.
Proof.
  revert k z. induction ks as [|k' ks IH]; intros k z H; simpl.
  - apply (H 0). simpl. lia.
  - apply meet_glb; [apply (H 0); simpl; lia|]. apply IH. intros i Hi. apply (H (S i)). simpl. lia.
Qed.

Lemma F_le r k ks z c i : i <= length ks -> F r k ks z c ≤ step r (ar k ks i) (z i) c.
Proof.
  revert k z i. induction ks as [|k' ks IH]; intros k z i Hi; simpl.
  - assert (i = 0) as -> by (simpl in Hi; lia). apply le_refl.
  - destruct i as [|i]; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|].
    apply (IH k' (fun i => z (S i)) i). simpl in Hi. lia.
Qed.

Lemma step_mono r k z z' c c' : z ≤ z' -> c ≤ c' -> step r k z c ≤ step r k z' c'.
Proof. intros Hz Hc. unfold step. apply add_mono; [exact Hz|]. apply kmul_mono, mul_mono_l, Hc. Qed.

(** ** What an operator for [χ] must satisfy *)
Record ChiOp := {
  chi : M -> nat -> list nat -> (nat -> M) -> M;
  chi_fix : forall r k ks z, chi r k ks z ≤ F r k ks z (chi r k ks z);
  chi_great : forall r k ks z c, c ≤ F r k ks z c -> c ≤ chi r k ks z
}.

Variable C : ChiOp.
Notation χ := (chi C).

Lemma chi_step r k ks z i : i <= length ks -> χ r k ks z ≤ step r (ar k ks i) (z i) (χ r k ks z).
Proof. intros H. eapply le_trans; [apply chi_fix|]. now apply F_le. Qed.

(** Monotone in the branch usages. *)
Lemma chi_mono r k ks z z' : (forall i, z i ≤ z' i) -> χ r k ks z ≤ χ r k ks z'.
Proof.
  intros H. apply chi_great, F_glb. intros i Hi.
  eapply le_trans; [exact (chi_step r k ks z i Hi)|]. apply step_mono; [apply H|apply le_refl].
Qed.

(** Sub-distributivity over [+] (generalises [nr_interchange]). *)
Lemma chi_add r k ks z z' :
  χ r k ks z + χ r k ks z' ≤ χ r k ks (fun i => z i + z' i).
Proof.
  apply chi_great, F_glb. intros i Hi.
  eapply le_trans; [apply add_mono; [exact (chi_step r k ks z i Hi)|exact (chi_step r k ks z' i Hi)]|].
  unfold step. rewrite mul_add_l, kmul_add.
  rewrite !add_assoc. apply add_mono_l. rewrite <- !add_assoc. rewrite (add_comm R (kmul _ _) (z' i)).
  apply le_refl.
Qed.

(** Sub-distributivity over right multiplication (generalises [nr_subdistr]). *)
Lemma chi_mulr r k ks z q : χ r k ks z * q ≤ χ r k ks (fun i => z i * q).
Proof.
  apply chi_great, F_glb. intros i Hi.
  eapply le_trans; [apply mul_mono_r; exact (chi_step r k ks z i Hi)|].
  unfold step. rewrite mul_add_r, kmul_mulr, mul_assoc. apply le_refl.
Qed.

(** ** The laws the usage judgment uses

    A greatest solution gives them all ([chi_laws_of_op]); a structure of infinite height
    may give a closed form that is not greatest but satisfies them. *)
Record ChiLaws := {
  lchi : M -> nat -> list nat -> (nat -> M) -> M;
  lchi_fix : forall r k ks z, lchi r k ks z ≤ F r k ks z (lchi r k ks z);
  lchi_mono : forall r k ks z z', (forall i, z i ≤ z' i) -> lchi r k ks z ≤ lchi r k ks z';
  lchi_add : forall r k ks z z', lchi r k ks z + lchi r k ks z' ≤ lchi r k ks (fun i => z i + z' i);
  lchi_mulr : forall r k ks z q, lchi r k ks z * q ≤ lchi r k ks (fun i => z i * q);
  lchi_zero : forall r k ks, zero R ≤ lchi r k ks (fun _ => zero R)
}.

Lemma kmul_zero' k : kmul k (zero R) = zero R.
Proof. induction k as [|k IH]; simpl; [reflexivity|]. now rewrite IH, add_0_l. Qed.

Lemma chi_zero r k ks : zero R ≤ χ r k ks (fun _ => zero R).
Proof.
  apply chi_great, F_glb. intros i Hi. unfold step. rewrite mul_0_r, kmul_zero', add_0_l. apply le_refl.
Qed.

Definition chi_laws_of_op : ChiLaws :=
  {| lchi := χ; lchi_fix := chi_fix C; lchi_mono := chi_mono; lchi_add := chi_add;
     lchi_mulr := chi_mulr; lchi_zero := chi_zero |}.

End Gen.

(** ** What an operator for [x] (the grade of the scrutinee) must satisfy

    [ps]: grades of the non-recursive arguments in the branches; [pcs]: grades of the
    recursive arguments as values. *)
Section GenX.
Variable R : Modality.
Notation M := (M R).
Notation "p + q" := (add R p q).
Notation "p * q" := (mul R p q).
Notation "p ∧ q" := (meet R p q) (at level 40).
Notation "p ≤ q" := (le R p q) (at level 70).

Definition Gx (r : M) (ps pcs : list M) (x : M) : M :=
  fold_right (fun p acc => p ∧ acc) (fold_right (fun pc acc => (pc + r * x) ∧ acc) (one R) pcs) ps.

Record XOp := {
  xg : M -> list M -> list M -> M;
  x_fix : forall r ps pcs, xg r ps pcs ≤ Gx r ps pcs (xg r ps pcs);
  x_great : forall r ps pcs c, c ≤ Gx r ps pcs c -> c ≤ xg r ps pcs
}.

Lemma Gx_le_one r ps pcs x : Gx r ps pcs x ≤ one R.
Proof.
  unfold Gx. induction ps as [|p ps IH]; simpl.
  - induction pcs as [|pc pcs IH]; simpl; [apply le_refl|]. eapply le_trans; [apply meet_le_r|exact IH].
  - eapply le_trans; [apply meet_le_r|exact IH].
Qed.

Lemma Gx_le_p r ps pcs x p : In p ps -> Gx r ps pcs x ≤ p.
Proof.
  unfold Gx. induction ps as [|p' ps IH]; simpl; [intros []|].
  intros [<-|H]; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|]. now apply IH.
Qed.

Lemma Gx_le_pc r ps pcs x pc : In pc pcs -> Gx r ps pcs x ≤ pc + r * x.
Proof.
  unfold Gx. induction ps as [|p' ps IH]; simpl.
  - induction pcs as [|pc' pcs IH]; simpl; [intros []|].
    intros [<-|H]; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|]. now apply IH.
  - intros H. eapply le_trans; [apply meet_le_r|]. now apply IH.
Qed.

Lemma Gx_glb r ps pcs x c :
  c ≤ one R -> (forall p, In p ps -> c ≤ p) -> (forall pc, In pc pcs -> c ≤ pc + r * x) ->
  c ≤ Gx r ps pcs x.
Proof.
  intros H1 Hp Hpc. unfold Gx. induction ps as [|p ps IH]; simpl.
  - clear Hp. induction pcs as [|pc pcs IH]; simpl; [exact H1|].
    apply meet_glb; [apply Hpc; now left|]. apply IH. intros pc' H. apply Hpc. now right.
  - apply meet_glb; [apply Hp; now left|]. apply IH. intros p' H. apply Hp. now right.
Qed.

Variable X : XOp.

Lemma x_le_one r ps pcs : xg X r ps pcs ≤ one R.
Proof. eapply le_trans; [apply x_fix|apply Gx_le_one]. Qed.
Lemma x_le_p r ps pcs p : In p ps -> xg X r ps pcs ≤ p.
Proof. intros H. eapply le_trans; [apply x_fix|now apply Gx_le_p]. Qed.
Lemma x_le_pc r ps pcs pc : In pc pcs -> xg X r ps pcs ≤ pc + r * xg X r ps pcs.
Proof. intros H. eapply le_trans; [apply x_fix|now apply Gx_le_pc]. Qed.
End GenX.

(** ** Operators by iteration in a structure of finite height

    If the order has a top element and a rank that strictly increases along the order
    and is bounded by [h], iterating a monotone function [h + 1] times from the top
    reaches its greatest fixpoint. *)
Section Finite.
Variable R : Modality.
Notation M := (M R).
Notation "p ≤ q" := (le R p q) (at level 70).
Variable top : M.
Hypothesis le_top : forall p, p ≤ top.
Variable rank : M -> nat.
Variable h : nat.
Hypothesis rank_strict : forall p q, p ≤ q -> p <> q -> rank p < rank q.
Hypothesis rank_bound : forall p, rank p <= h.

Section Iter.
Variable f : M -> M.
Hypothesis f_mono : forall c c', c ≤ c' -> f c ≤ f c'.

Fixpoint iter (n : nat) : M := match n with 0 => top | S n => f (iter n) end.

Lemma iter_desc n : iter (S n) ≤ iter n.
Proof. induction n as [|n IH]; [apply le_top|]. simpl. apply f_mono, IH. Qed.

Lemma iter_stable m : iter (S m) = iter m -> forall n, m <= n -> iter n = iter m.
Proof.
  intros E n Hn. induction Hn as [|n Hn IH]; [reflexivity|]. simpl. rewrite IH.
  exact E.
Qed.

Lemma iter_progress n : (exists m, m <= n /\ iter (S m) = iter m) \/ rank (iter n) + n <= h.
Proof.
  induction n as [|n IH].
  - right. rewrite Nat.add_0_r. apply rank_bound.
  - destruct IH as [(m & Hm & E)|IH]; [left; exists m; split; [lia|exact E]|].
    destruct (eq_dec R (iter (S n)) (iter n)) as [E|NE]; [left; exists n; split; [lia|exact E]|].
    right. pose proof (rank_strict _ _ (iter_desc n) NE). lia.
Qed.

Definition gfp : M := iter (S h).

Lemma gfp_fix : gfp ≤ f gfp.
Proof.
  destruct (iter_progress (S h)) as [(m & Hm & E)|H]; [|lia].
  unfold gfp. change (f (iter (S h))) with (iter (S (S h))).
  rewrite (iter_stable m E (S (S h))) by lia. rewrite (iter_stable m E (S h)) by lia. apply le_refl.
Qed.

Lemma gfp_great c : c ≤ f c -> c ≤ gfp.
Proof.
  intros H. unfold gfp. generalize (S h). intros n. induction n as [|n IH]; [apply le_top|].
  simpl. eapply le_trans; [exact H|]. apply f_mono, IH.
Qed.
End Iter.

Lemma F_mono r k ks z c c' : c ≤ c' -> F R r k ks z c ≤ F R r k ks z c'.
Proof.
  intros H. apply F_glb. intros i Hi. eapply le_trans; [exact (F_le R r k ks z c i Hi)|].
  apply step_mono; [apply le_refl|exact H].
Qed.

Lemma Gx_mono r ps pcs c c' : c ≤ c' -> Gx R r ps pcs c ≤ Gx R r ps pcs c'.
Proof.
  intros H. unfold Gx. induction ps as [|p ps IH]; simpl.
  - induction pcs as [|pc pcs IH]; simpl; [apply le_refl|].
    apply meet_glb; [eapply le_trans; [apply meet_le_l|]|eapply le_trans; [apply meet_le_r|exact IH]].
    apply add_mono; [apply le_refl|]. apply mul_mono_l, H.
  - apply meet_glb; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|exact IH].
Qed.

Definition chi_fin : ChiOp R.
Proof.
  refine {| chi := fun r k ks z => gfp (F R r k ks z) |}.
  - intros r k ks z. apply gfp_fix. intros c c'. apply F_mono.
  - intros r k ks z c. apply gfp_great. intros c1 c2. apply F_mono.
Defined.

Definition x_fin : XOp R.
Proof.
  refine {| xg := fun r ps pcs => gfp (Gx R r ps pcs) |}.
  - intros r ps pcs. apply gfp_fix. intros c c'. apply Gx_mono.
  - intros r ps pcs c. apply gfp_great. intros c1 c2. apply Gx_mono.
Defined.
End Finite.

(** ** A closed form for structures of infinite height

    [mz]: the meet of the branch usages.  If [r = 0] or no constructor is recursive, each
    branch runs at most once and [χ := mz].  Otherwise [χ := w · mz] for an element [w]
    ("any number of times") supplied by the structure, which must satisfy the fixpoint
    inequality ([HW0], [HW1]). *)
Section Closed.
Variable R : Modality.
Notation M := (M R).
Notation "p + q" := (add R p q).
Notation "p * q" := (mul R p q).
Notation "p ∧ q" := (meet R p q) (at level 40).
Notation "p ≤ q" := (le R p q) (at level 70).

Fixpoint mz (k : nat) (ks : list nat) (z : nat -> M) : M :=
  match ks with [] => z 0 | k' :: ks => z 0 ∧ mz k' ks (fun i => z (S i)) end.

Lemma mz_le k ks z i : i <= length ks -> mz k ks z ≤ z i.
Proof.
  revert k z i. induction ks as [|k' ks IH]; intros k z i Hi; simpl.
  - assert (i = 0) as -> by (simpl in Hi; lia). apply le_refl.
  - destruct i as [|i]; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|].
    apply (IH k' (fun i => z (S i)) i). simpl in Hi. lia.
Qed.

Lemma mz_glb k ks z d : (forall i, i <= length ks -> d ≤ z i) -> d ≤ mz k ks z.
Proof.
  revert k z. induction ks as [|k' ks IH]; intros k z H; simpl.
  - apply (H 0). simpl. lia.
  - apply meet_glb; [apply (H 0); simpl; lia|]. apply IH. intros i Hi. apply (H (S i)). simpl. lia.
Qed.

Lemma mz_mono k ks z z' : (forall i, z i ≤ z' i) -> mz k ks z ≤ mz k ks z'.
Proof. intros H. apply mz_glb. intros i Hi. eapply le_trans; [exact (mz_le k ks z i Hi)|apply H]. Qed.

Lemma mz_add k ks z z' : mz k ks z + mz k ks z' ≤ mz k ks (fun i => z i + z' i).
Proof. apply mz_glb. intros i Hi. apply add_mono; apply mz_le, Hi. Qed.

Lemma mz_mulr k ks z q : mz k ks z * q ≤ mz k ks (fun i => z i * q).
Proof. apply mz_glb. intros i Hi. apply mul_mono_r, mz_le, Hi. Qed.

Definition anyrec (k : nat) (ks : list nat) : bool := existsb (fun k => 1 <=? k) (k :: ks).

Lemma anyrec_false k ks i : anyrec k ks = false -> ar k ks i = 0.
Proof.
  unfold anyrec, ar. intros H. destruct (Nat.lt_ge_cases i (length (k :: ks))) as [Hi|Hi].
  - destruct (nth i (k :: ks) 0) as [|n] eqn:E; [reflexivity|]. exfalso.
    assert (In (S n) (k :: ks)) by (rewrite <- E; apply nth_In, Hi).
    assert (existsb (fun k => 1 <=? k) (k :: ks) = true) as C.
    { apply existsb_exists. exists (S n). split; [assumption|]. apply Nat.leb_le. lia. }
    congruence.
  - apply nth_overflow, Hi.
Qed.

Variable w : M.
Definition chi_w (r : M) (k : nat) (ks : list nat) (z : nat -> M) : M :=
  if eq_dec R r (zero R) then mz k ks z else if anyrec k ks then w * mz k ks z else mz k ks z.

Hypothesis HW0 : forall k ks z i, i <= length ks -> ar k ks i = 0 -> w * mz k ks z ≤ z i.
Hypothesis HW1 : forall r k ks z i, r <> zero R -> i <= length ks -> 1 <= ar k ks i ->
  w * mz k ks z ≤ z i + kmul R (ar k ks i) (r * (w * mz k ks z)).

Lemma kmul_zero k : kmul R k (zero R) = zero R.
Proof. induction k as [|k IH]; simpl; [reflexivity|]. now rewrite IH, add_0_l. Qed.

Lemma add_0_r' p : p + zero R = p.
Proof. now rewrite add_comm, add_0_l. Qed.

Lemma chi_w_fix r k ks z : chi_w r k ks z ≤ F R r k ks z (chi_w r k ks z).
Proof.
  apply F_glb. intros i Hi. unfold step. unfold chi_w.
  destruct (eq_dec R r (zero R)) as [->|Hr].
  - rewrite mul_0_l, kmul_zero, add_0_r'. apply mz_le, Hi.
  - destruct (anyrec k ks) eqn:Ea.
    + destruct (ar k ks i) as [|n] eqn:Ek.
      * simpl. rewrite add_0_r'. now apply HW0.
      * rewrite <- Ek. apply HW1; [exact Hr|exact Hi|lia].
    + rewrite (anyrec_false _ _ i Ea). simpl. rewrite add_0_r'. apply mz_le, Hi.
Qed.

Definition chi_w_laws : ChiLaws R.
Proof.
  refine {| lchi := chi_w; lchi_fix := chi_w_fix |}.
  - intros r k ks z z' H. unfold chi_w. destruct (eq_dec R r (zero R)); [now apply mz_mono|].
    destruct (anyrec k ks); [apply mul_mono_l|]; now apply mz_mono.
  - intros r k ks z z'. unfold chi_w. destruct (eq_dec R r (zero R)); [apply mz_add|].
    destruct (anyrec k ks); [|apply mz_add]. rewrite <- mul_add_l. apply mul_mono_l, mz_add.
  - intros r k ks z q. unfold chi_w. destruct (eq_dec R r (zero R)); [apply mz_mulr|].
    destruct (anyrec k ks); [|apply mz_mulr]. rewrite mul_assoc. apply mul_mono_l, mz_mulr.
  - intros r k ks. assert (Hz : mz k ks (fun _ => zero R) = zero R).
    { clear. revert k. induction ks as [|k' ks IH]; intros k; simpl; [reflexivity|]. now rewrite IH, meet_idem. }
    unfold chi_w. rewrite Hz. destruct (eq_dec R r (zero R)); [apply le_refl|].
    destruct (anyrec k ks); [rewrite mul_0_r|]; apply le_refl.
Defined.
End Closed.

(** ** Laws only, for [x] *)
Section XL.
Variable R : Modality.
Record XLaws := {
  lxg : M R -> list (M R) -> list (M R) -> M R;
  lx_fix : forall r ps pcs, le R (lxg r ps pcs) (Gx R r ps pcs (lxg r ps pcs))
}.
Definition x_laws_of_op (X : XOp R) : XLaws := {| lxg := xg R X; lx_fix := x_fix R X |}.

Variable X : XLaws.
Lemma lx_le_one r ps pcs : le R (lxg X r ps pcs) (one R).
Proof. eapply le_trans; [apply lx_fix|apply Gx_le_one]. Qed.
Lemma lx_le_p r ps pcs p : In p ps -> le R (lxg X r ps pcs) p.
Proof. intros H. eapply le_trans; [apply lx_fix|now apply Gx_le_p]. Qed.
Lemma lx_le_pc r ps pcs pc : In pc pcs ->
  le R (lxg X r ps pcs) (add R pc (mul R r (lxg X r ps pcs))).
Proof. intros H. eapply le_trans; [apply lx_fix|now apply Gx_le_pc]. Qed.
End XL.

(** ** A closed form for [x]: [m := 1 ∧ ⋀ps ∧ ⋀pcs] when [r = 0], else [w · m]

    The same device as [chi_w]: [w] widens [m] so that [w·m ≤ pc + r·(w·m)].  It is a
    solution, not the greatest one: with [r = 1] and a recursive argument of grade [0]
    the greatest solution keeps the upper bound [1], [w·m] does not. *)
Section ClosedX.
Variable R : Modality.
Notation M := (M R).
Notation "p + q" := (add R p q).
Notation "p * q" := (mul R p q).
Notation "p ∧ q" := (meet R p q) (at level 40).
Notation "p ≤ q" := (le R p q) (at level 70).

Definition Gm (ps pcs : list M) : M :=
  fold_right (fun p acc => p ∧ acc) (fold_right (fun pc acc => pc ∧ acc) (one R) pcs) ps.

Lemma Gm_le_one ps pcs : Gm ps pcs ≤ one R.
Proof.
  unfold Gm. induction ps as [|p ps IH]; simpl.
  - induction pcs as [|pc pcs IH]; simpl; [apply le_refl|]. eapply le_trans; [apply meet_le_r|exact IH].
  - eapply le_trans; [apply meet_le_r|exact IH].
Qed.
Lemma Gm_le_p ps pcs p : In p ps -> Gm ps pcs ≤ p.
Proof.
  unfold Gm. induction ps as [|p' ps IH]; simpl; [intros []|].
  intros [<-|H]; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|]. now apply IH.
Qed.
Lemma Gm_le_pc ps pcs pc : In pc pcs -> Gm ps pcs ≤ pc.
Proof.
  unfold Gm. induction ps as [|p' ps IH]; simpl.
  - induction pcs as [|pc' pcs IH]; simpl; [intros []|].
    intros [<-|H]; [apply meet_le_l|]. eapply le_trans; [apply meet_le_r|]. now apply IH.
  - intros H. eapply le_trans; [apply meet_le_r|]. now apply IH.
Qed.

Variable w : M.
Hypothesis HX0 : forall m, w * m ≤ m.
Hypothesis HX1 : forall r m pc, r <> zero R -> m ≤ pc -> w * m ≤ pc + r * (w * m).

Definition x_w (r : M) (ps pcs : list M) : M :=
  if eq_dec R r (zero R) then Gm ps pcs else w * Gm ps pcs.

Lemma x_w_fix r ps pcs : x_w r ps pcs ≤ Gx R r ps pcs (x_w r ps pcs).
Proof.
  apply Gx_glb; unfold x_w; destruct (eq_dec R r (zero R)) as [->|Hr].
  - apply Gm_le_one.
  - eapply le_trans; [apply HX0|apply Gm_le_one].
  - intros p H. now apply Gm_le_p.
  - intros p H. eapply le_trans; [apply HX0|now apply Gm_le_p].
  - intros pc H. rewrite mul_0_l, add_comm, add_0_l. now apply Gm_le_pc.
  - intros pc H. apply HX1; [exact Hr|now apply Gm_le_pc].
Qed.

Definition x_w_laws : XLaws R := {| lxg := x_w; lx_fix := x_w_fix |}.
End ClosedX.
