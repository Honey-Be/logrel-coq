(** * LogRel.Graded.NrGenInst: copied from grade-rocq/theories/NrGenInst.v (only the import changed). *)
(** * Eliminator grades for finitary inductive types: the five-element structure
    (stage I1).

    The five-element order has a top ([0]) and finite height, so [chi_fin] and [x_fin]
    of [NrGen.v] give the greatest solutions for every signature.  For the signature of
    ℕ ([zero] with no recursive argument, [suc] with one), [x · n + χ] is exactly the
    existing [nr5] (checked on all 3125 inputs), so the ℕ results are the special case
    of the general eliminator. *)
From Stdlib Require Import Bool List Arith Lia.
Import ListNotations.
From LogRel.Graded Require Import Modality Five IntExt Frac NrGen.

Module FiveNr.

Lemma le_top p : le Five p O.
Proof. destruct p; reflexivity. Qed.

(** The rank of [p]: how many elements lie below it. *)
Definition rank (p : G5) : nat := length (filter (fun q => le5b q p) all5).

Lemma le5b_complete p q : le Five p q -> le5b p q = true.
Proof. unfold le5b. intros H. apply eqb5_spec. exact H. Qed.

Lemma rank_strict p q : le Five p q -> p <> q -> rank p < rank q.
Proof.
  intros H NE. apply le5b_complete in H.
  destruct p, q; try (exfalso; apply NE; reflexivity); try discriminate H; vm_compute; lia.
Qed.

Lemma rank_bound p : rank p <= 5.
Proof. destruct p; vm_compute; lia. Qed.

Definition chi5 : ChiOp Five := chi_fin Five O le_top rank 5 rank_strict rank_bound.
Definition x5 : XOp Five := x_fin Five O le_top rank 5 rank_strict rank_bound.

(** ℕ: [zero] has no recursive argument, [suc] one; [z] is the usage of the zero
    branch, [s] of the successor branch, [p] the grade of the predecessor. *)
Definition nat_usage (p r z s n : G5) : G5 :=
  add5 (mul5 (xg _ x5 r [] [p]) n)
       (chi _ chi5 r 0 [1] (fun i => match i with 0 => z | _ => s end)).

Definition nat_b := fa (fun p => fa (fun r => fa (fun z => fa (fun s => fa (fun n =>
  eqb5 (nat_usage p r z s n) (nr5 p r z s n)))))).
Lemma nat_b_ok : nat_b = true. Proof. vm_compute. reflexivity. Qed.

Theorem nat_usage_nr5 p r z s n : nat_usage p r z s n = nr5 p r z s n.
Proof.
  apply eqb5_spec.
  exact (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ nat_b_ok p) r) z) s) n).
Qed.

End FiveNr.

(** ** Intervals with a phase ([IntExt.v]): the closed form with [w := ω = [0,∞]] *)
Module IntNr.

Definition gph (g : G) : bool := match g with GZ => false | GN r _ => ph r end.

Lemma gph_add a b : gph (gadd a b) = gph a || gph b.
Proof. destruct a, b; simpl; auto using orb_false_r. Qed.
Lemma gph_mul a b : gph (gmul a b) = true -> gph a = true /\ gph b = true.
Proof. destruct a, b; simpl; try discriminate. intros E. now apply andb_prop in E. Qed.
Lemma gph_meet a b : gph (gmeet a b) = gph a || gph b.
Proof. destruct a, b; simpl; auto using orb_false_r. Qed.

Lemma omega_le a b : (a = GZ -> b = GZ) -> (gph b = true -> gph a = true) -> le IntMod (gmul gOmega a) b.
Proof.
  intros Hz Hp. unfold le; simpl. destruct a as [|ra Ha].
  - rewrite (Hz eq_refl). reflexivity.
  - destruct ra as [pa la ha]. simpl in Hp.
    destruct b as [|[pb lb hb] Hb]; simpl; apply GN_ext; unfold rmul, rmeet, rhull0; simpl.
    + rewrite Nat.mul_0_l. reflexivity.
    + rewrite Nat.mul_0_l, Nat.min_0_l. f_equal. destruct pb; simpl in Hp; [rewrite (Hp eq_refl)|]; now destruct pa.
Qed.

Lemma mz_GZ k ks z i : i <= length ks -> mz IntMod k ks z = GZ -> z i = GZ.
Proof.
  revert k z i. induction ks as [|k' ks IH]; intros k z i Hi; simpl.
  - intros E. assert (i = 0) as -> by (simpl in Hi; lia). exact E.
  - intros E. change (gmeet (z 0) (mz IntMod k' ks (fun i => z (S i))) = GZ) in E.
    destruct (z 0) eqn:E0, (mz IntMod k' ks (fun i => z (S i))) eqn:E1; try discriminate.
    destruct i as [|i]; [exact E0|]. apply (IH k' (fun i => z (S i)) i); [simpl in Hi; lia|exact E1].
Qed.

Lemma mz_ph k ks z i : i <= length ks -> gph (z i) = true -> gph (mz IntMod k ks z) = true.
Proof.
  revert k z i. induction ks as [|k' ks IH]; intros k z i Hi; simpl.
  - intros E. assert (i = 0) as -> by (simpl in Hi; lia). exact E.
  - intros E. change (gph (gmeet (z 0) (mz IntMod k' ks (fun i => z (S i)))) = true). rewrite gph_meet.
    destruct i as [|i]; [now rewrite E|]. apply orb_true_intro. right.
    apply (IH k' (fun i => z (S i)) i); [simpl in Hi; lia|exact E].
Qed.

Lemma kmul_GZ k : kmul IntMod k GZ = GZ.
Proof. induction k; simpl; [reflexivity|]. now rewrite IHk. Qed.

Lemma kmul_ph k y : gph (kmul IntMod k y) = true -> gph y = true.
Proof.
  induction k as [|k IH]; simpl; [discriminate|]. change (gph (gadd y (kmul IntMod k y)) = true -> gph y = true).
  rewrite gph_add. intros H. apply orb_prop in H as [H|H]; [exact H|now apply IH].
Qed.

Lemma HW0 k ks z i : i <= length ks -> ar k ks i = 0 -> le IntMod (gmul gOmega (mz IntMod k ks z)) (z i).
Proof.
  intros Hi _. apply omega_le; [now apply mz_GZ|]. now apply mz_ph.
Qed.

Lemma HW1 r k ks z i : r <> GZ -> i <= length ks -> 1 <= ar k ks i ->
  le IntMod (gmul gOmega (mz IntMod k ks z))
    (gadd (z i) (kmul IntMod (ar k ks i) (gmul r (gmul gOmega (mz IntMod k ks z))))).
Proof.
  intros Hr Hi _. apply omega_le.
  - intros E. rewrite E. change (gmul r (gmul gOmega GZ)) with (gmul r GZ).
    replace (gmul r GZ) with GZ by (destruct r; reflexivity). rewrite kmul_GZ.
    rewrite (mz_GZ _ _ _ _ Hi E). reflexivity.
  - rewrite gph_add. intros H. apply orb_prop in H as [H|H]; [now apply mz_ph with (i := i)|].
    apply kmul_ph, gph_mul in H as [_ H]. apply gph_mul in H as [_ H]. exact H.
Qed.

Definition chi_int : ChiLaws IntMod := chi_w_laws IntMod gOmega HW0 HW1.

(** [x]: the closed form [x_w] with the same [w]. *)
Lemma HX0 m : le IntMod (gmul gOmega m) m.
Proof. apply omega_le; auto. Qed.

Lemma HX1 r m pc : r <> GZ -> le IntMod m pc -> le IntMod (gmul gOmega m) (gadd pc (gmul r (gmul gOmega m))).
Proof.
  intros _ H. unfold le in H; simpl in H. apply omega_le.
  - intros ->. assert (pc = GZ) as ->.
    { destruct pc; [reflexivity|]. simpl in H. discriminate. }
    replace (gmul r (gmul gOmega GZ)) with GZ by (destruct r; reflexivity). reflexivity.
  - rewrite gph_add. intros Hb. apply orb_prop in Hb as [Hb|Hb].
    + rewrite H, gph_meet, Hb. apply orb_true_r.
    + apply gph_mul in Hb as [_ Hb]. apply gph_mul in Hb as [_ Hb]. exact Hb.
Qed.

Definition x_int : XLaws IntMod := x_w_laws IntMod gOmega HX0 HX1.

End IntNr.

(** ** Fractions ([Frac.v]): the closed form with [w := ∞] *)
Module FracNr.

Definition gph (g : Frac.F) : bool := match g with FZ => false | FN a _ _ => a end.

Lemma gph_add a b : gph (fgadd a b) = gph a || gph b.
Proof. destruct a, b; simpl; auto using orb_false_r. Qed.
Lemma gph_mul a b : gph (fgmul a b) = true -> gph a = true /\ gph b = true.
Proof. destruct a, b; simpl; try discriminate. intros E. now apply andb_prop in E. Qed.
Lemma gph_meet a b : gph (fgmeet a b) = gph a || gph b.
Proof. destruct a, b; simpl; auto using orb_false_r. Qed.

Lemma omega_le a b : (a = FZ -> b = FZ) -> (gph b = true -> gph a = true) -> le FracMod (fgmul fgOmega a) b.
Proof.
  intros Hz Hp. unfold le; simpl. destruct a as [|pa fa Ha].
  - rewrite (Hz eq_refl). reflexivity.
  - simpl in Hp. destruct b as [|pb fb Hb]; simpl; [reflexivity|]. apply FN_ext; [|reflexivity].
    destruct pb; simpl in Hp; [rewrite (Hp eq_refl)|]; now destruct pa.
Qed.

Lemma mz_FZ k ks z i : i <= length ks -> mz FracMod k ks z = FZ -> z i = FZ.
Proof.
  revert k z i. induction ks as [|k' ks IH]; intros k z i Hi; simpl.
  - intros E. assert (i = 0) as -> by (simpl in Hi; lia). exact E.
  - intros E. change (fgmeet (z 0) (mz FracMod k' ks (fun i => z (S i))) = FZ) in E.
    destruct (z 0) eqn:E0, (mz FracMod k' ks (fun i => z (S i))) eqn:E1; try discriminate.
    destruct i as [|i]; [exact E0|]. apply (IH k' (fun i => z (S i)) i); [simpl in Hi; lia|exact E1].
Qed.

Lemma mz_ph k ks z i : i <= length ks -> gph (z i) = true -> gph (mz FracMod k ks z) = true.
Proof.
  revert k z i. induction ks as [|k' ks IH]; intros k z i Hi; simpl.
  - intros E. assert (i = 0) as -> by (simpl in Hi; lia). exact E.
  - intros E. change (gph (fgmeet (z 0) (mz FracMod k' ks (fun i => z (S i)))) = true). rewrite gph_meet.
    destruct i as [|i]; [now rewrite E|]. apply orb_true_intro. right.
    apply (IH k' (fun i => z (S i)) i); [simpl in Hi; lia|exact E].
Qed.

Lemma kmul_FZ k : kmul FracMod k FZ = FZ.
Proof. induction k; simpl; [reflexivity|]. now rewrite IHk. Qed.

Lemma kmul_ph k y : gph (kmul FracMod k y) = true -> gph y = true.
Proof.
  induction k as [|k IH]; simpl; [discriminate|]. change (gph (fgadd y (kmul FracMod k y)) = true -> gph y = true).
  rewrite gph_add. intros H. apply orb_prop in H as [H|H]; [exact H|now apply IH].
Qed.

Lemma HW0 k ks z i : i <= length ks -> ar k ks i = 0 -> le FracMod (fgmul fgOmega (mz FracMod k ks z)) (z i).
Proof.
  intros Hi _. apply omega_le; [now apply mz_FZ|]. now apply mz_ph.
Qed.

Lemma HW1 r k ks z i : r <> FZ -> i <= length ks -> 1 <= ar k ks i ->
  le FracMod (fgmul fgOmega (mz FracMod k ks z))
    (fgadd (z i) (kmul FracMod (ar k ks i) (fgmul r (fgmul fgOmega (mz FracMod k ks z))))).
Proof.
  intros Hr Hi _. apply omega_le.
  - intros E. rewrite E. change (fgmul r (fgmul fgOmega FZ)) with (fgmul r FZ).
    replace (fgmul r FZ) with FZ by (destruct r; reflexivity). rewrite kmul_FZ.
    rewrite (mz_FZ _ _ _ _ Hi E). reflexivity.
  - rewrite gph_add. intros H. apply orb_prop in H as [H|H]; [now apply mz_ph with (i := i)|].
    apply kmul_ph, gph_mul in H as [_ H]. apply gph_mul in H as [_ H]. exact H.
Qed.

Definition chi_frac : ChiLaws FracMod := chi_w_laws FracMod fgOmega HW0 HW1.

(** [x]: the closed form [x_w] with the same [w]. *)
Lemma HX0 m : le FracMod (fgmul fgOmega m) m.
Proof. apply omega_le; auto. Qed.

Lemma HX1 r m pc : r <> FZ -> le FracMod m pc -> le FracMod (fgmul fgOmega m) (fgadd pc (fgmul r (fgmul fgOmega m))).
Proof.
  intros _ H. unfold le in H; simpl in H. apply omega_le.
  - intros ->. assert (pc = FZ) as ->.
    { destruct pc; [reflexivity|]. simpl in H. discriminate. }
    replace (fgmul r (fgmul fgOmega FZ)) with FZ by (destruct r; reflexivity). reflexivity.
  - rewrite gph_add. intros Hb. apply orb_prop in Hb as [Hb|Hb].
    + rewrite H, gph_meet, Hb. apply orb_true_r.
    + apply gph_mul in Hb as [_ Hb]. apply gph_mul in Hb as [_ Hb]. exact Hb.
Qed.

Definition x_frac : XLaws FracMod := x_w_laws FracMod fgOmega HX0 HX1.

End FracNr.

Print Assumptions FiveNr.nat_usage_nr5.
Print Assumptions IntNr.chi_int.
Print Assumptions FracNr.chi_frac.
Print Assumptions IntNr.x_int.
Print Assumptions FracNr.x_frac.
