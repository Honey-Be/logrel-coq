(** * LogRel.Graded.NrGenRT: copied from grade-rocq/theories/NrGenRT.v (only the import changed). *)
(** * Eliminator grades for finitary inductive types: phase-split intervals ([IntRT.v])
    (stage I1).

    The closed form of [NrGen.v] with [w := ω = ([0,∞], [0,∞])].  [0 · ∞ = 0] in this
    structure, so [ω · a] keeps the components of [a] that are [[0,0]] and widens the
    others to [[0,∞]]. *)
From Stdlib Require Import Bool List Arith Lia PeanoNat.
Import ListNotations.
From LogRel.Graded Require Import Modality IntRT NrGen.

Module RTNr.

Definition iw : I := mkI 0 None eq_refl.
Definition w : GRT := (iw, iw).

Lemma i_w_le x y : (hi x = Some 0 -> hi y = Some 0) -> imeet (imul iw x) y = imul iw x.
Proof.
  intros H. apply I_ext; simpl.
  - rewrite Nat.min_0_l. reflexivity.
  - destruct (hi x) as [[|a]|] eqn:E; simpl.
    + rewrite (H eq_refl). reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

Lemma hi0_meet x y : hi x = Some 0 -> x = imeet x y -> hi y = Some 0.
Proof.
  intros H E. apply (f_equal hi) in E. simpl in E. rewrite H in E.
  destruct (hi y) as [b|]; [|discriminate]. injection E. intros Hb. f_equal.
  assert (b <= Nat.max 0 b) by apply Nat.le_max_r. lia.
Qed.

Lemma hi0_le_fst a b : le RT a b -> hi (fst a) = Some 0 -> hi (fst b) = Some 0.
Proof. intros H H0. apply (hi0_meet _ _ H0). exact (f_equal fst H). Qed.
Lemma hi0_le_snd a b : le RT a b -> hi (snd a) = Some 0 -> hi (snd b) = Some 0.
Proof. intros H H0. apply (hi0_meet _ _ H0). exact (f_equal snd H). Qed.

Lemma omul_0_r x : omul x (Some 0) = Some 0.
Proof. destruct x as [a|]; simpl; [now rewrite Nat.mul_0_r|reflexivity]. Qed.

Lemma kmul_hi0_fst k y : hi (fst y) = Some 0 -> hi (fst (kmul RT k y)) = Some 0.
Proof. intros H. induction k as [|k IH]; simpl; [reflexivity|]. rewrite H, IH. reflexivity. Qed.
Lemma kmul_hi0_snd k y : hi (snd y) = Some 0 -> hi (snd (kmul RT k y)) = Some 0.
Proof. intros H. induction k as [|k IH]; simpl; [reflexivity|]. rewrite H, IH. reflexivity. Qed.

Lemma w_le a b : (hi (fst a) = Some 0 -> hi (fst b) = Some 0) ->
  (hi (snd a) = Some 0 -> hi (snd b) = Some 0) -> le RT (pmul w a) b.
Proof.
  intros H1 H2. unfold le. destruct a as [a1 a2], b as [b1 b2]. simpl in *.
  unfold pmeet, pmul; simpl. f_equal; symmetry; apply i_w_le; assumption.
Qed.

Lemma HW0 k ks z i : i <= length ks -> ar k ks i = 0 -> le RT (pmul w (mz RT k ks z)) (z i).
Proof.
  intros Hi _. pose proof (mz_le RT k ks z i Hi) as H.
  apply w_le; [apply hi0_le_fst|apply hi0_le_snd]; exact H.
Qed.

Lemma HW1 r k ks z i : r <> pzero -> i <= length ks -> 1 <= ar k ks i ->
  le RT (pmul w (mz RT k ks z)) (padd (z i) (kmul RT (ar k ks i) (pmul r (pmul w (mz RT k ks z))))).
Proof.
  intros _ Hi _. pose proof (mz_le RT k ks z i Hi) as H.
  apply w_le; intros H0; simpl.
  - rewrite (hi0_le_fst _ _ H H0). rewrite kmul_hi0_fst; [reflexivity|].
    simpl. rewrite H0. simpl. apply omul_0_r.
  - rewrite (hi0_le_snd _ _ H H0). rewrite kmul_hi0_snd; [reflexivity|].
    simpl. rewrite H0. simpl. apply omul_0_r.
Qed.

Definition chi_rt : ChiLaws RT := chi_w_laws RT w HW0 HW1.

(** [x]: the closed form [x_w] with the same [w]. *)
Lemma HX0 m : le RT (pmul w m) m.
Proof. apply w_le; auto. Qed.

Lemma HX1 r m pc : r <> pzero -> le RT m pc -> le RT (pmul w m) (padd pc (pmul r (pmul w m))).
Proof.
  intros _ H. apply w_le; intros H0; simpl.
  - rewrite (hi0_le_fst _ _ H H0). simpl. rewrite H0. simpl. rewrite !omul_0_r. reflexivity.
  - rewrite (hi0_le_snd _ _ H H0). simpl. rewrite H0. simpl. rewrite !omul_0_r. reflexivity.
Qed.

Definition x_rt : XLaws RT := x_w_laws RT w HX0 HX1.

End RTNr.

Print Assumptions RTNr.chi_rt.
Print Assumptions RTNr.x_rt.
