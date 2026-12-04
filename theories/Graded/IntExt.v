(** * LogRel.Graded.IntExt: copied from grade-rocq/theories/IntExt.v (only the import changed). *)
(** The interval extension  {0} ∪ {erased, runtime} × {[a,b] : b ≥ 1}  (b may be ∞).
    Order: runtime ≤ erased; a wider interval is more permissive; p ≤ 0 iff a = 0.
    E = {0} ∪ erased. *)
From Stdlib Require Import Bool Arith Lia PeanoNat Eqdep_dec Setoid Btauto.
From LogRel.Graded Require Import Modality.

Arguments Nat.leb : simpl never.
Arguments Nat.min : simpl never.
Arguments Nat.max : simpl never.
Arguments Nat.add : simpl never.
Arguments Nat.mul : simpl never.

Definition ninf := option nat.  (* None = ∞ *)
Definition oadd (x y : ninf) : ninf := match x, y with Some a, Some b => Some (a + b) | _, _ => None end.
Definition omul (x y : ninf) : ninf := match x, y with Some a, Some b => Some (a * b) | _, _ => None end.
Definition omax (x y : ninf) : ninf := match x, y with Some a, Some b => Some (Nat.max a b) | _, _ => None end.

Record R := mkR { ph : bool; lo : nat; hi : ninf }.
Definition wfR (r : R) : bool :=
  match hi r with None => true | Some b => (1 <=? b) && (lo r <=? b) end.

Inductive G := GZ | GN (r : R) (H : wfR r = true).

Lemma GN_ext r r' H H' : r = r' -> GN r H = GN r' H'.
Proof. intros ->. f_equal. apply UIP_dec, bool_dec. Qed.

Definition raw (g : G) : option R := match g with GZ => None | GN r _ => Some r end.

Definition radd (p q : R) := mkR (ph p || ph q) (lo p + lo q) (oadd (hi p) (hi q)).
Definition rmul (p q : R) := mkR (ph p && ph q) (lo p * lo q) (omul (hi p) (hi q)).
Definition rmeet (p q : R) := mkR (ph p || ph q) (Nat.min (lo p) (lo q)) (omax (hi p) (hi q)).
Definition rhull0 (p : R) := mkR (ph p) 0 (hi p).

Ltac wf_tac := unfold wfR in *; destruct_all R; simpl in *;
  repeat match goal with
         | o : ninf |- _ => destruct o
         | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
         | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
         end; simpl in *; try reflexivity;
  repeat (apply andb_true_intro; split); try apply Nat.leb_le; try nia.

Lemma wf_radd p q : wfR p = true -> wfR q = true -> wfR (radd p q) = true. Proof. intros; wf_tac. Qed.
Lemma wf_rmul p q : wfR p = true -> wfR q = true -> wfR (rmul p q) = true. Proof. intros; wf_tac. Qed.
Lemma wf_rmeet p q : wfR p = true -> wfR q = true -> wfR (rmeet p q) = true. Proof. intros; wf_tac. Qed.
Lemma wf_rhull0 p : wfR p = true -> wfR (rhull0 p) = true. Proof. intros; wf_tac. Qed.

Definition gadd (p q : G) : G :=
  match p, q with
  | GZ, _ => q | _, GZ => p
  | GN r H, GN r' H' => GN (radd r r') (wf_radd r r' H H') end.
Definition gmul (p q : G) : G :=
  match p, q with
  | GZ, _ => GZ | _, GZ => GZ
  | GN r H, GN r' H' => GN (rmul r r') (wf_rmul r r' H H') end.
Definition gmeet (p q : G) : G :=
  match p, q with
  | GZ, GZ => GZ
  | GZ, GN r H => GN (rhull0 r) (wf_rhull0 r H)
  | GN r H, GZ => GN (rhull0 r) (wf_rhull0 r H)
  | GN r H, GN r' H' => GN (rmeet r r') (wf_rmeet r r' H H') end.
Definition gone : G := GN (mkR true 1 (Some 1)) eq_refl.
Definition gOmega : G := GN (mkR true 0 None) eq_refl.     (* runtime, [0,∞] *)
Definition ginE (p : G) : bool := match p with GZ => true | GN r _ => negb (ph r) end.
Definition gnr (p r z s n : G) : G :=
  match r with
  | GZ => gmeet (gadd (gmul (gmeet gone p) n) s) (gadd n z)
  | GN _ _ => gmul gOmega (gadd (gadd n s) z)
  end.

Definition ninf_dec (x y : ninf) : {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition G_dec (p q : G) : {p = q} + {p <> q}.
Proof.
  destruct p as [|[a b c] H], q as [|[a' b' c'] H']; try (right; discriminate); [left; reflexivity|].
  destruct (bool_dec a a'), (Nat.eq_dec b b'), (ninf_dec c c'); subst;
    try (left; apply GN_ext; reflexivity);
    right; intro E; apply (f_equal raw) in E; simpl in E; injection E; intros; contradiction.
Defined.


(** Case analysis tactic: split each grade into zero / non-zero, reduce operations,
    turn equalities of grades into equalities of components, then split ∞ and phases
    on demand and close arithmetic with lia / nia. *)
Ltac gsplit :=
  repeat match goal with
         | x : G |- _ => destruct x as [|[? ? ?] ?]
         end.
Ltac hyp_comp :=
  repeat match goal with
         | E : GN _ _ = GN _ _ |- _ => apply (f_equal raw) in E; simpl in E; injection E; clear E; intros
         | E : GZ = GN _ _ |- _ => discriminate E
         | E : GN _ _ = GZ |- _ => discriminate E
         end.
Ltac comp :=
  simpl in *; hyp_comp;
  try (apply GN_ext; f_equal);
  unfold wfR in *; simpl in *;
  repeat match goal with
         | o : ninf |- _ => destruct o
         | b : bool |- _ => destruct b
         end; simpl in *;
  repeat match goal with
         | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
         | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
         | H : Some _ = Some _ |- _ => injection H; clear H; intros
         | H : Some _ = None |- _ => discriminate H
         | H : None = Some _ |- _ => discriminate H
         end;
  try reflexivity; try discriminate; try (f_equal; nia); try nia;
  try (split; reflexivity); try tauto.
Ltac gsolve := intros; gsplit; comp.

Ltac clear_wf := repeat match goal with H : wfR _ = true |- _ => clear H end.
Ltac lsplit := repeat (match goal with
  | |- context [match ?x with _ => _ end] => is_var x; destruct x
  | H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x
  end; simpl in *).
Ltac fin := simpl in *; unfold radd, rmul, rmeet, rhull0 in *; simpl in *; hyp_comp; simpl in *;
  unfold oadd, omul, omax in *; lsplit;
  repeat match goal with
         | H : Some _ = Some _ |- _ => injection H; clear H; intros
         | H : Some _ = None |- _ => discriminate H
         | H : None = Some _ |- _ => discriminate H
         end;
  try reflexivity; try discriminate; try congruence.
Ltac comps := apply GN_ext; unfold radd, rmul, rmeet, rhull0; simpl; f_equal;
  unfold oadd, omul, omax; lsplit; try reflexivity; try congruence;
  try (f_equal; nia); try nia; try btauto.
Ltac ptac := repeat match goal with b : bool |- _ => destruct b end; simpl in *;
  try reflexivity; try discriminate; try congruence;
  try (split; reflexivity); try (left; reflexivity); try (right; reflexivity);
  intuition (try discriminate; try congruence).
Ltac law := intros; gsplit; clear_wf; fin; try comps; try ptac.

Definition IntMod : Modality.
Proof.
  refine {| M := G; zero := GZ; one := gone; add := gadd; mul := gmul; meet := gmeet;
            nr := gnr; inE := ginE; eq_dec := G_dec |}.
  all: abstract law.
Defined.

