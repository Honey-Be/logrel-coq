(** * LogRel.Graded.RhoMod: the interval grades {0} ∪ {ρ_{a,b}} as a modality (stage O0)

    Ported from grade-rocq/theories/RelRho.v (carrier, operations, modality, counting
    laws, readings; the [DTT]/[DTTProp]/[CountInd] corollaries of that file are not
    ported, the fork's corollary is [RhoCount.count_sound_rho]).

    The grades: [0] and [ρ_{a,b}] for [a ∈ ℕ], [b ∈ ℕ ∪ {∞}], [a ≤ b].  [ρ_{a,b}] reads
    "used at least [a] and at most [b] times at runtime"; [0] is not used at all, not even
    in a type.  Names: [ε = ρ_{0,0}], [α = ρ_{0,1}], [1 = ρ_{1,1}], [π = ρ_{1,∞}],
    [ω = ρ_{0,∞}], and [n = ρ_{n,n}].

    The grades sit inside the phase-split intervals of [IntRT.v]: [ρ_{a,b}] is the pair
    (runtime [[a,b]], total [[a,∞]]) and [0] the pair ([[0,0]], [[0,0]]) ([remb]).  The
    operations are those of [IntRT.v] on the runtime interval ([0·∞ = 0]); [0 + p = p],
    [0·p = 0] and [0 ∧ ρ_{a,b} = ρ_{0,b}].  [remb] is injective and commutes with [+],
    [·], [∧] and [0], so every law of the semiring and of the meet carries over from
    [IntRT.RT].  E = {0, ε} ([rinE_iff]).  The ℕ-recursion grade follows decision 7 of
    the plan, widened at stage L: for [r ∈ E] (the recursive call is used [0] times at
    runtime) [((1 ∧ p)·n + s) ∧ (n + z)], otherwise [ω·(n + s + z)] ([rnr]).

    Order: [p ≤ q] ("[p] may be used where [q] is demanded") iff the interval of [p]
    contains the one of [q]; [ρ_{a,b} ≤ 0] iff [a = 0], and [0 ≤ ρ_{a,b}] never.

    Codes.  Terms carry grade codes ([grade := nat]); [rdecode] reads them: code [0] is the
    grade [0], code [S m] is [ρ_{a,b}] for the pair [(a, k)] of Cantor's enumeration of
    [m] ([k = 0]: [b = a]; [k = 1]: [b = ∞]; [k = j + 2]: [b = a + j + 1]).  So
    [0 ↦ 0], [1 ↦ ε], [2 ↦ 1], [3 ↦ ω], [4 ↦ 2], [5 ↦ π], [6 ↦ α] ([rdecode_table]),
    [rdecode g = 0] iff [g = 0] ([rdecode_zero_iff]), and every grade has a code
    ([rdecode_rcode]).  The logic layer's [pg := 1] is the [ε] code.

    Results.
    - [Rho_mod : Modality], [rho_laws : Count.CountLaws Rho_mod], [PRgood_rho]
      ([r ≤ 1] suffices at a [prodrec]); [chi_rho], [x_rho]: the [listrec] closed forms of
      [NrGen.v] at [w := ω].
    - Readings: [rho_reading]: a counting bound [g ≤ emb c + e] ([e ∈ E]) gives
      [a ≤ c ≤ b] for [g = ρ_{a,b}] and [c = 0] for [g = 0]; [read_names] spells it out.
    - The zero is well behaved ([rho_one_nz] .. [rho_nr_zero]), and [ε] is a nonzero grade
      whose multiples lie below [0] ([reps_nz], [reps_mul_le_zero]): the laws of
      [UsageL.v]. *)
From Stdlib Require Import Bool List Arith Lia PeanoNat Eqdep_dec Cantor.
From LogRel.Syntax Require Import BasicAst.
From LogRel.Graded Require Import Modality IntRT NrGen NrGenRT Usage Count.
Import ListNotations.

(** * The carrier *)
Definition Rho := option I.        (* [None] is 0, [Some x] is ρ with runtime interval [x] *)

Definition itop (a : nat) : I := mkI a None eq_refl.       (* [a, ∞] *)
Definition iomega : I := itop 0.

(** The pair of [IntRT.v]: runtime interval and total interval. *)
Definition remb (p : Rho) : GRT :=
  match p with None => pzero | Some x => (x, itop (lo x)) end.

Definition radd (p q : Rho) : Rho :=
  match p, q with
  | None, _ => q
  | Some _, None => p
  | Some x, Some y => Some (iadd x y)
  end.
Definition rmul (p q : Rho) : Rho :=
  match p, q with Some x, Some y => Some (imul x y) | _, _ => None end.
Definition rmeet (p q : Rho) : Rho :=
  match p, q with
  | None, None => None
  | None, Some y => Some (imeet izero y)
  | Some x, None => Some (imeet x izero)
  | Some x, Some y => Some (imeet x y)
  end.
Definition rone : Rho := Some ione.
Definition romega : Rho := Some iomega.
Definition rinE (p : Rho) : bool := match p with None => true | Some x => ois0 (hi x) end.
(** The first branch is taken for [r ∈ E = {0, ε}]: a recursive call used [0] times at
    runtime (decision 7 as widened at stage L). *)
Definition rnr (p r z s n : Rho) : Rho :=
  if rinE r then rmeet (radd (rmul (rmeet rone p) n) s) (radd n z)
  else rmul romega (radd (radd n s) z).

Definition Rho_dec (p q : Rho) : {p = q} + {p <> q}.
Proof. decide equality; apply I_dec. Defined.

(** What [r] selects in the [nr] of [IntRT.RT]: [0] for the first branch, [ω] for the
    second. *)
Definition rsel (r : Rho) : GRT := if rinE r then pzero else (iomega, iomega).

(** * The embedding into the phase-split intervals *)
Lemma remb_inj p q : remb p = remb q -> p = q.
Proof.
  destruct p as [x|], q as [y|]; simpl; intro H; try reflexivity.
  - f_equal. exact (f_equal fst H).
  - apply (f_equal (fun z => hi (snd z))) in H. discriminate H.
  - apply (f_equal (fun z => hi (snd z))) in H. discriminate H.
Qed.

Lemma remb_zero : remb None = zero RT.
Proof. reflexivity. Qed.

Lemma remb_add p q : remb (radd p q) = add RT (remb p) (remb q).
Proof.
  destruct p as [x|], q as [y|]; simpl.
  - unfold padd; simpl. f_equal. apply I_ext; reflexivity.
  - symmetry. rewrite (add_comm RT). exact (add_0_l RT (x, itop (lo x))).
  - symmetry. exact (add_0_l RT (y, itop (lo y))).
  - symmetry. exact (add_0_l RT pzero).
Qed.

Lemma remb_mul p q : remb (rmul p q) = mul RT (remb p) (remb q).
Proof.
  destruct p as [x|], q as [y|]; simpl.
  - unfold pmul; simpl. f_equal. apply I_ext; reflexivity.
  - symmetry. exact (mul_0_r RT (x, itop (lo x))).
  - symmetry. exact (mul_0_l RT (y, itop (lo y))).
  - symmetry. exact (mul_0_l RT pzero).
Qed.

Lemma remb_meet p q : remb (rmeet p q) = meet RT (remb p) (remb q).
Proof.
  destruct p as [x|], q as [y|]; simpl; unfold pmeet, pzero; simpl.
  - f_equal. apply I_ext; reflexivity.
  - f_equal. apply I_ext; reflexivity.
  - f_equal. apply I_ext; reflexivity.
  - symmetry. exact (meet_idem RT pzero).
Qed.

Lemma remb_nr p r z s n :
  remb (rnr p r z s n) = nr RT (remb p) (rsel r) (remb z) (remb s) (remb n).
Proof.
  unfold rnr, rsel. destruct (rinE r);
    destruct p as [p|], z as [z|], s as [s|], n as [n|];
    unfold remb, radd, rmul, rmeet, rone, romega; simpl;
    unfold pnr, pzero; simpl; f_equal; ilaw.
Qed.

Lemma rinE_remb p : rinE p = pinE (remb p).
Proof. destruct p; reflexivity. Qed.

Lemma rsel_le r : rinE r = false -> le RT (rsel r) (remb r).
Proof.
  unfold rsel. intros E. rewrite E. destruct r as [x|]; [|discriminate E].
  unfold le; simpl. unfold pmeet; simpl. f_equal; apply I_ext; reflexivity.
Qed.

Definition rle (p q : Rho) : Prop := p = rmeet p q.

Lemma rle_remb p q : rle p q <-> le RT (remb p) (remb q).
Proof.
  unfold rle, le. split; intro H.
  - rewrite <- remb_meet. now f_equal.
  - apply remb_inj. rewrite remb_meet. exact H.
Qed.

Ltac remb_push := repeat (rewrite remb_add || rewrite remb_mul || rewrite remb_meet || rewrite remb_nr).
Ltac to_rt := apply remb_inj; remb_push.
Ltac le_rt := apply (proj2 (rle_remb _ _)); remb_push.

(** Where [r] is used outside [nr], [ω ≤ remb r] bridges the gap. *)
Lemma rsel_mul_le r x : rinE r = false -> le RT (mul RT (rsel r) x) (mul RT (remb r) x).
Proof. intros E. apply mul_mono_r, rsel_le, E. Qed.

(** For [r ∈ E], [rsel r] is [0] and [r · b] adds at most [ε]: absorbed by a present [X],
    and by an absent [X] because [ρ_{a,b} ≤ 0] and [ρ_{a,b} ≤ ε] are the same condition. *)
Lemma rE_eps r : rinE r = true -> r = None \/ r = Some izero.
Proof.
  destruct r as [[l [h|] w]|]; simpl; [|discriminate|auto]. intros E.
  right. f_equal. apply I_ext; simpl; [|destruct h; [reflexivity|discriminate E]].
  destruct h; [|discriminate E]. simpl in w. apply Nat.leb_le in w. lia.
Qed.

Lemma rle_add_E r x X b : rinE r = true -> rle x X -> (b <> None -> x <> None) -> rle x (radd X (rmul r b)).
Proof.
  intros Er H Hb. destruct (rE_eps r Er) as [->| ->].
  - destruct X; exact H.
  - destruct b as [y|]; [|destruct X; exact H].
    simpl. rewrite i_mul_0_l. destruct X as [w|].
    + simpl. rewrite i_add_comm, i_add_0_l. exact H.
    + destruct x as [v|]; [|exfalso; apply (Hb ltac:(discriminate)); reflexivity].
      unfold rle in *. simpl in *. exact H.
Qed.

(** [nr] is absent iff its last three arguments are. *)
Lemma rnr_none p r z s n : rnr p r z s n = None <-> z = None /\ s = None /\ n = None.
Proof.
  unfold rnr. destruct (rinE r);
    destruct p as [p|], z as [z|], s as [s|], n as [n|]; simpl; split; intuition discriminate.
Qed.

Lemma r_mul_1_l p : rmul rone p = p.
Proof. destruct p as [x|]; [simpl; f_equal; apply i_mul_1_l | reflexivity]. Qed.
Lemma r_mul_1_r p : rmul p rone = p.
Proof. destruct p as [x|]; [simpl; f_equal; apply i_mul_1_r | reflexivity]. Qed.

(** * The modality *)
Definition Rho_mod : Modality.
Proof.
  refine {| M := Rho; zero := None; one := rone; add := radd; mul := rmul; meet := rmeet;
            nr := rnr; inE := rinE; eq_dec := Rho_dec |}.
  - abstract (intros; to_rt; apply (add_assoc RT)).
  - abstract (intros; to_rt; apply (add_comm RT)).
  - abstract (intros; reflexivity).
  - abstract (intros; to_rt; apply (mul_assoc RT)).
  - exact r_mul_1_l.
  - exact r_mul_1_r.
  - abstract (intros; reflexivity).
  - abstract (intros [x|]; reflexivity).
  - abstract (intros; to_rt; apply (mul_add_l RT)).
  - abstract (intros; to_rt; apply (mul_add_r RT)).
  - abstract (intros; to_rt; apply (meet_assoc RT)).
  - abstract (intros; to_rt; apply (meet_comm RT)).
  - abstract (intros; to_rt; apply (meet_idem RT)).
  - abstract (intros; to_rt; apply (add_meet RT)).
  - abstract (intros; to_rt; apply (mul_meet_l RT)).
  - abstract (intros; to_rt; apply (mul_meet_r RT)).
  - abstract (intros p r z s n Hn; change (rle (rnr p r z s n) z); le_rt;
      apply (nr_base RT); exact (proj1 (rle_remb n None) Hn)).
  - abstract (intros p r z s n; change (rle (rnr p r z s n) (radd (radd s (rmul p n)) (rmul r (rnr p r z s n))));
      destruct (rinE r) eqn:Er;
      [ apply rle_add_E; [exact Er | | auto];
        apply (proj2 (rle_remb _ _)); remb_push;
        eapply le_trans; [exact (nr_step RT _ _ _ _ _)|];
        unfold rsel; rewrite Er; rewrite (mul_0_l RT), (add_comm RT _ (zero RT)), (add_0_l RT); apply le_refl
      | le_rt; eapply le_trans; [exact (nr_step RT _ _ _ _ _)|];
        apply add_mono_l, rsel_mul_le, Er ]).
  - abstract (intros p r z s n z' s' n' Hz Hs Hn;
      change (rle (rnr p r z s n) (rnr p r z' s' n')); le_rt;
      apply (nr_mono RT); apply rle_remb; assumption).
  - abstract (intros p r z s n q; change (rle (rmul (rnr p r z s n) q) (rnr p r (rmul z q) (rmul s q) (rmul n q)));
      le_rt; apply (nr_subdistr RT)).
  - abstract (intros p r z s n z' s' n';
      change (rle (radd (rnr p r z s n) (rnr p r z' s' n')) (rnr p r (radd z z') (radd s s') (radd n n')));
      le_rt; apply (nr_interchange RT)).
  - reflexivity.
  - reflexivity.
  - abstract (intros p q; rewrite !rinE_remb, remb_mul; apply (inE_mul_l RT)).
  - abstract (intros p q; rewrite !rinE_remb, remb_mul; apply (inE_mul_r RT)).
  - abstract (intros p q; rewrite !rinE_remb, remb_add; apply (inE_add RT)).
  - abstract (intros p q; rewrite !rinE_remb, remb_mul; apply (inE_prime RT)).
  - abstract (intros p q; rewrite !rinE_remb, remb_meet; apply (inE_meet RT)).
  - abstract (intros p q H1 H2; rewrite rinE_remb in *; eapply (inE_up RT); [exact H1|];
      exact (proj1 (rle_remb p q) H2)).
  - abstract (intros p r z s n; rewrite !rinE_remb, remb_nr; apply (inE_nr RT)).
Defined.

Lemma le_rle p q : le Rho_mod p q <-> rle p q.
Proof. reflexivity. Qed.
Lemma le_rho p q : le Rho_mod p q <-> le RT (remb p) (remb q).
Proof. apply rle_remb. Qed.

(** * The names *)
(** A proof of [b = true] that computes to [eq_refl] on a closed [b], so that closed
    names and codes are canonical ([rdecode 2 = rone] by conversion). *)
Definition true_canon (b : bool) : b = true -> b = true :=
  match b as b' return b' = true -> b' = true with true => fun _ => eq_refl | false => fun H => H end.

Definition exact_wf n : oleb n (Some n) = true := true_canon _ (Nat.leb_refl n).

Definition rrho (a : nat) (b : ninf) (H : oleb a b = true) : Rho := Some (mkI a b H).
Definition rexact (n : nat) : Rho := Some (mkI n (Some n) (exact_wf n)).   (* n = ρ_{n,n} *)
Definition reps : Rho := Some izero.                                       (* ε = ρ_{0,0} *)
Definition ralpha : Rho := Some (mkI 0 (Some 1) eq_refl).                  (* α = ρ_{0,1} *)
Definition rpi : Rho := Some (itop 1).                                     (* π = ρ_{1,∞} *)
(* [rone] is 1 = ρ_{1,1}, [romega] is ω = ρ_{0,∞}, [None] is 0. *)

Ltac rnames := cbv [rrho rexact reps ralpha rpi romega rone iomega itop radd rmeet rmul];
  f_equal; apply I_ext; reflexivity.

Lemma names_are_rho :
  reps = rexact 0 /\ rone = rexact 1 /\ ralpha = rrho 0 (Some 1) eq_refl /\
  rpi = rrho 1 None eq_refl /\ romega = rrho 0 None eq_refl.
Proof. repeat split; rnames. Qed.

(** E = {0, ε}. *)
Lemma rinE_iff p : inE Rho_mod p = true <-> p = None \/ p = reps.
Proof.
  split; [apply rE_eps|]. intros [->| ->]; reflexivity.
Qed.

(** * Codes *)
Definition icode_hi (a k : nat) : ninf :=
  match k with 0 => Some a | 1 => None | S (S j) => Some (a + S j) end.

Lemma icode_wf a k : oleb a (icode_hi a k) = true.
Proof.
  destruct k as [|[|j]]; simpl; [apply Nat.leb_refl|reflexivity|apply Nat.leb_le; lia].
Qed.

Definition icode (m : nat) : I :=
  match Cantor.of_nat m with (a, k) => mkI a (icode_hi a k) (true_canon _ (icode_wf a k)) end.

(** The code table of the interval grades: code [0] is the grade [0]. *)
Definition rdecode (g : grade) : Rho := match g with 0 => None | S m => Some (icode m) end.

(** The code of a grade. *)
Definition ikey (x : I) : nat * nat :=
  (lo x, match hi x with None => 1 | Some b => if b =? lo x then 0 else S (b - lo x) end).
Definition rcode (p : Rho) : grade := match p with None => 0 | Some x => S (Cantor.to_nat (ikey x)) end.

Lemma rdecode_rcode p : rdecode (rcode p) = p.
Proof.
  destruct p as [x|]; [|reflexivity]. cbn [rdecode rcode]. unfold icode.
  rewrite Cantor.cancel_of_to. f_equal. destruct x as [l h w]. apply I_ext; cbn; [reflexivity|].
  destruct h as [b|]; cbn; [|reflexivity].
  destruct (Nat.eqb_spec b l) as [->|Hne]; [reflexivity|].
  cbn in w. apply Nat.leb_le in w. destruct (b - l) as [|d] eqn:E; [lia|].
  cbn. f_equal. lia.
Qed.

Lemma rdecode_surj p : exists g, rdecode g = p.
Proof. exists (rcode p). apply rdecode_rcode. Qed.

Lemma rdecode_0 : rdecode 0 = zero Rho_mod.
Proof. reflexivity. Qed.

Lemma rdecode_zero_iff g : rdecode g = zero Rho_mod <-> g = 0.
Proof. destruct g; cbn; split; congruence. Qed.

Lemma rdecode_nz g : g <> 0 -> rdecode g <> zero Rho_mod.
Proof. intros Hg H. apply Hg, rdecode_zero_iff, H. Qed.

Lemma rdecode_table :
  rdecode 1 = reps /\ rdecode 2 = rone /\ rdecode 3 = romega /\ rdecode 4 = rexact 2 /\
  rdecode 5 = rpi /\ rdecode 6 = ralpha.
Proof. repeat split; exact eq_refl. Qed.

(** * Counting laws *)
Lemma rt_laws : CountLaws RT.
Proof.
  constructor; intros; simpl in *; change (M RT) with GRT in *.
  - pinE_tac.
  - pdestr. f_equal; apply i_NZ.
  - unfold le. simpl. plaw i_N0.
  - unfold le. simpl. plaw i_N1.
Qed.

Lemma rho_laws : CountLaws Rho_mod.
Proof.
  constructor.
  - intros p q; simpl. rewrite !rinE_remb, remb_add. apply (cl_Eadd _ rt_laws).
  - intros p r; simpl. apply rnr_none. auto.
  - intros p r z s n. apply le_rho. simpl. remb_push.
    apply (cl_N0 _ rt_laws).
  - intros p r z s a m. destruct (rinE r) eqn:Er.
    + change (rle (rnr p r z s (radd a m)) (radd a (radd s (radd (rmul p m) (rmul r (rnr p r z s m)))))).
      rewrite <- (add_assoc Rho_mod s), <- (add_assoc Rho_mod a). change (radd ?x ?y) with (add Rho_mod x y).
      change (rle (rnr p r z s (radd a m)) (radd (add Rho_mod a (add Rho_mod s (rmul p m))) (rmul r (rnr p r z s m)))).
      apply rle_add_E; [exact Er | |].
      * apply (proj2 (rle_remb _ _)). simpl. remb_push.
        eapply le_trans; [exact (cl_N1 _ rt_laws _ _ _ _ _ _)|].
        unfold rsel; rewrite Er. simpl. rewrite (mul_0_l RT), (add_comm RT _ (zero RT)), (add_0_l RT).
        apply le_refl.
      * intros Hm Hn. apply rnr_none in Hn as (Hz & Hs & Ham). apply Hm, rnr_none.
        repeat split; try assumption. destruct a, m; simpl in Ham; congruence.
    + apply le_rho. simpl. remb_push.
      eapply le_trans; [exact (cl_N1 _ rt_laws _ _ _ _ _ _)|].
      apply add_mono_l, add_mono_l, add_mono_l, rsel_mul_le, Er.
Qed.

(** [r ≤ 1] (both ends of [r] around 1) suffices at a [prodrec]. *)
Lemma PRgood_rho r : le Rho_mod r rone -> @PRgood Rho_mod r.
Proof. apply PRgood_le_one. Qed.

(** * Readings *)
Definition rlo (p : Rho) : nat := match p with None => 0 | Some x => lo x end.
Definition rhi (p : Rho) : ninf := match p with None => Some 0 | Some x => hi x end.

Lemma emb1_rho c : rlo (@emb1 Rho_mod c) = c /\ rhi (@emb1 Rho_mod c) = Some c.
Proof.
  induction c as [|c [IH1 IH2]]; [split; reflexivity|]. simpl.
  destruct (@emb1 Rho_mod c) as [x|]; simpl in *.
  - rewrite IH1, IH2. split; reflexivity.
  - injection IH2 as <-. split; reflexivity.
Qed.

Lemma rinE_lohi e : rinE e = true -> rlo e = 0 /\ rhi e = Some 0.
Proof.
  destruct e as [[l h w]|]; simpl; [|auto]. unfold ois0. intros He.
  destruct h as [[|h]|]; try discriminate. simpl in w. apply Nat.leb_le in w. split; [lia|reflexivity].
Qed.

(** What a counting bound means: the count lies in the runtime interval of the grade. *)
Definition read (g : Rho) (c : nat) : Prop := rlo g <= c /\ forall b, rhi g = Some b -> c <= b.

(** The counting bound [g ≤ emb c + e], [e ∈ E], read on the interval of [g]. *)
Lemma rho_reading g c e : inE Rho_mod e = true -> le Rho_mod g (add Rho_mod (@emb1 Rho_mod c) e) ->
  read g c.
Proof.
  intros He Hle. apply le_rho in Hle. rewrite remb_add in Hle.
  apply (f_equal fst) in Hle. simpl in Hle.
  destruct (emb1_rho c) as [E1 E2]. destruct (rinE_lohi e He) as [F1 F2].
  assert (K : forall p, fst (remb p) = match p with None => izero | Some x => x end) by (intros [?|]; reflexivity).
  rewrite !K in Hle.
  assert (Kl : forall p, lo (match p with None => izero | Some x => x end) = rlo p) by (intros [?|]; reflexivity).
  assert (Kh : forall p, hi (match p with None => izero | Some x => x end) = rhi p) by (intros [?|]; reflexivity).
  pose proof (f_equal lo Hle) as Hl. pose proof (f_equal hi Hle) as Hh. simpl in Hl, Hh.
  rewrite !Kl, E1, F1 in Hl. rewrite !Kh, E2, F2 in Hh.
  split.
  - rewrite Nat.add_0_r in Hl. lia.
  - intros b Hb. rewrite Hb in Hh. unfold omax in Hh. injection Hh. lia.
Qed.

Lemma reading' g c : (exists e, inE Rho_mod e = true /\ le Rho_mod g (add Rho_mod (@emb1 Rho_mod c) e)) ->
  read g c.
Proof. intros (e & He & Hle). exact (rho_reading g c e He Hle). Qed.

(** The sum of two exact counts is exact: [1 + 1 = 2]. *)
Theorem one_plus_one : radd rone rone = rexact 2.
Proof. rnames. Qed.

Lemma exact_add m n : radd (rexact m) (rexact n) = rexact (m + n).
Proof. rnames. Qed.

Lemma table_facts :
  radd ralpha ralpha = rrho 0 (Some 2) eq_refl /\
  radd rone ralpha = rrho 1 (Some 2) eq_refl /\
  radd rone rpi = rrho 2 None eq_refl /\ radd rpi rpi = rrho 2 None eq_refl /\
  rmeet rone None = ralpha /\ rmeet rone reps = ralpha /\
  rmeet (rexact 2) reps = rrho 0 (Some 2) eq_refl /\
  rmul rpi rpi = rpi /\ rmul ralpha ralpha = ralpha /\ rmul romega rpi = romega.
Proof. repeat split; rnames. Qed.

(** The order: a wider interval is smaller. *)
Definition ole (u v : ninf) : Prop :=
  match u, v with _, None => True | None, Some _ => False | Some a, Some b => a <= b end.

Lemma rle_iff x y : le Rho_mod (Some x) (Some y) <-> lo x <= lo y /\ ole (hi y) (hi x).
Proof.
  destruct x as [lx hx wx], y as [ly hy wy]. unfold le; simpl. split.
  - intros H. injection H as Hl Hh. split; [nsplit; lia|].
    destruct hx as [b|], hy as [c|]; simpl in *; try discriminate; auto.
    injection Hh. nsplit; lia.
  - intros [H1 H2]. f_equal. apply I_ext; simpl; [nsplit; lia|].
    destruct hx as [b|], hy as [c|]; simpl in *; try reflexivity; try contradiction.
    f_equal. nsplit; lia.
Qed.

Lemma rle_zero x : le Rho_mod (Some x) None <-> lo x = 0.
Proof.
  unfold le; simpl. split.
  - intros H. injection H as H. apply (f_equal lo) in H. simpl in H. nsplit; lia.
  - intros H. f_equal. destruct x as [l h w]; simpl in *. subst l. apply I_ext; simpl; [reflexivity|].
    destruct h as [h|]; simpl; [|reflexivity]. f_equal. nsplit; lia.
Qed.

Lemma zero_not_le x : ~ le Rho_mod None (Some x).
Proof. unfold le; simpl. discriminate. Qed.

Lemma one_two_incomparable : ~ le Rho_mod rone (rexact 2) /\ ~ le Rho_mod (rexact 2) rone.
Proof.
  split; intros H; apply rle_iff in H; destruct H as [H1 H2]; simpl in *; lia.
Qed.

Lemma omega_bottom x : le Rho_mod romega (Some x).
Proof. apply rle_iff. simpl. split; [lia|]. destruct (hi x); simpl; trivial. Qed.

(** * Readings, name by name *)
Theorem read_names c :
  (read None c -> c = 0) /\ (read reps c -> c = 0) /\ (read ralpha c -> c <= 1) /\
  (read rone c -> c = 1) /\ (forall n, read (rexact n) c -> c = n) /\ (read rpi c -> 1 <= c) /\
  (forall a b H, read (rrho a b H) c <-> a <= c /\ forall b', b = Some b' -> c <= b').
Proof.
  unfold read. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros [_ H]. specialize (H 0 eq_refl). lia.
  - intros [_ H]. specialize (H 0 eq_refl). lia.
  - intros [_ H]. exact (H 1 eq_refl).
  - intros [H1 H2]. specialize (H2 1 eq_refl). simpl in H1. lia.
  - intros n [H1 H2]. specialize (H2 n eq_refl). simpl in H1. lia.
  - intros [H _]. exact H.
  - intros a b H. simpl. tauto.
Qed.

(** The reading of [ρ_{a,b}] is exactly the interval: every count in it is allowed. *)
Lemma read_complete x c : lo x <= c -> (forall b, hi x = Some b -> c <= b) -> read (Some x) c.
Proof. intros H1 H2. split; assumption. Qed.

(** * The [listrec] grades: the closed forms of [NrGen.v] at [w := ω] *)
Lemma romega_le a b : le Rho_mod a b -> le Rho_mod (rmul romega a) b.
Proof.
  intros H. apply le_rho in H. apply le_rho. rewrite remb_mul. change (remb romega) with RTNr.w.
  apply RTNr.w_le; [apply (RTNr.hi0_le_fst _ _ H) | apply (RTNr.hi0_le_snd _ _ H)].
Qed.

Lemma remb_kmul n x : remb (kmul Rho_mod n x) = kmul RT n (remb x).
Proof. induction n as [|n IH]; [reflexivity|]. simpl. rewrite remb_add, IH. reflexivity. Qed.

Lemma romega_le_add r n m z : le Rho_mod m z ->
  le Rho_mod (rmul romega m) (radd z (kmul Rho_mod n (rmul r (rmul romega m)))).
Proof.
  intros H. apply le_rho in H. apply le_rho. rewrite remb_add, remb_kmul, !remb_mul.
  change (remb romega) with RTNr.w.
  apply RTNr.w_le; intros H0; simpl.
  - rewrite (RTNr.hi0_le_fst _ _ H H0). rewrite RTNr.kmul_hi0_fst; [reflexivity|].
    simpl. rewrite H0. simpl. apply RTNr.omul_0_r.
  - rewrite (RTNr.hi0_le_snd _ _ H H0). rewrite RTNr.kmul_hi0_snd; [reflexivity|].
    simpl. rewrite H0. simpl. apply RTNr.omul_0_r.
Qed.

Lemma HW0 k ks z i : i <= length ks -> ar k ks i = 0 ->
  le Rho_mod (mul Rho_mod romega (mz Rho_mod k ks z)) (z i).
Proof. intros Hi _. apply romega_le, mz_le, Hi. Qed.

Lemma HW1 r k ks z i : r <> zero Rho_mod -> i <= length ks -> 1 <= ar k ks i ->
  le Rho_mod (mul Rho_mod romega (mz Rho_mod k ks z))
    (add Rho_mod (z i) (kmul Rho_mod (ar k ks i) (mul Rho_mod r (mul Rho_mod romega (mz Rho_mod k ks z))))).
Proof. intros _ Hi _. apply romega_le_add, mz_le, Hi. Qed.

Definition chi_rho : ChiLaws Rho_mod := chi_w_laws Rho_mod romega HW0 HW1.

Lemma HX0 m : le Rho_mod (mul Rho_mod romega m) m.
Proof. apply romega_le, le_refl. Qed.

Lemma HX1 r m pc : r <> zero Rho_mod -> le Rho_mod m pc ->
  le Rho_mod (mul Rho_mod romega m) (add Rho_mod pc (mul Rho_mod r (mul Rho_mod romega m))).
Proof.
  intros _ H. pose proof (romega_le_add r 1 m pc H) as K. cbn [kmul] in K.
  rewrite (add_0_r Rho_mod) in K. exact K.
Qed.

Definition x_rho : XLaws Rho_mod := x_w_laws Rho_mod romega HX0 HX1.

(** * The zero is well behaved; [ε] is present and erased

    These are the laws [UsageL.v] asks of a modality for presence ([WellBehavedZero]) and
    of the grade [bz] charged at type positions. *)
Lemma rho_one_nz : one Rho_mod <> zero Rho_mod.
Proof. discriminate. Qed.

Lemma rho_add_zero p q : add Rho_mod p q = zero Rho_mod -> p = zero Rho_mod /\ q = zero Rho_mod.
Proof. destruct p, q; cbn; intros H; try discriminate H; auto. Qed.

Lemma rho_mul_zero p q : mul Rho_mod p q = zero Rho_mod -> p = zero Rho_mod \/ q = zero Rho_mod.
Proof. destruct p, q; cbn; intros H; try discriminate H; auto. Qed.

Lemma rho_meet_zero p q : meet Rho_mod p q = zero Rho_mod -> p = zero Rho_mod /\ q = zero Rho_mod.
Proof. destruct p, q; cbn; intros H; try discriminate H; auto. Qed.

Lemma rho_zero_le p : le Rho_mod (zero Rho_mod) p -> p = zero Rho_mod.
Proof. destruct p as [x|]; [intros H; exfalso; exact (zero_not_le x H)|reflexivity]. Qed.

Lemma rho_nr_zero p r z s n : nr Rho_mod p r z s n = zero Rho_mod ->
  z = zero Rho_mod /\ s = zero Rho_mod /\ n = zero Rho_mod.
Proof. apply rnr_none. Qed.

Lemma reps_nz : reps <> zero Rho_mod.
Proof. discriminate. Qed.

Lemma reps_inE : inE Rho_mod reps = true.
Proof. reflexivity. Qed.

(** [ε · q ∈ {0, ε}] and [ε ≤ 0]: a charge at [ε] is below the charge [0]. *)
Lemma reps_mul_le_zero q : le Rho_mod (mul Rho_mod reps q) (zero Rho_mod).
Proof.
  destruct q as [y|]; [|reflexivity]. cbn. rewrite i_mul_0_l. apply rle_zero. reflexivity.
Qed.
