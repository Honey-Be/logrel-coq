(** * LogRel.Graded.CountRT: quantitative soundness for the phase-split intervals of
    [IntRT.v] (stage R5c):
    the runtime count of every label lies in the runtime interval of its grade, both
    ends.  So "unused" [0,0], "at most n" [0,n], "at least n" [n,∞], "any" [0,∞],
    "between a and b" [a,b] and "exactly n" [n,n] are all runtime guarantees.

    Why the lower end holds here and not in [IntExt.v]: the counting theorem bounds
    [g x ≤ emb (cnt) + e] with a slack [e ∈ E].  In [IntExt.v] a ghost slack joined the
    phase and moved the runtime lower end; here [e ∈ E] means runtime interval [0,0],
    so the slack only touches the total interval.

    As in the earlier development, every [prodrec r] needs [r ≤ 1] (which gives
    [PRgood r]): exact counts leave no slack for a grade that charges its scrutinee more
    than once per forcing. *)
From Stdlib Require Import Bool List Arith Lia.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.Graded Require Import Modality IntRT Usage Target Erasure ErasureFund Count CountFund CountInst.
Import DeclarativeTypingData.

Ltac rt := intros; simpl in *; change (M RT) with GRT in *.

Lemma laws : CountLaws RT.
Proof.
  constructor.
  - rt. pinE_tac.
  - rt. pdestr. f_equal; apply i_NZ.
  - unfold le. rt. plaw i_N0.
  - unfold le. rt. plaw i_N1.
Qed.

Lemma emb1_rt c : lo (Datatypes.fst (@emb1 RT c)) = c /\ hi (Datatypes.fst (@emb1 RT c)) = Some c.
Proof.
  induction c as [|c [IH1 IH2]]; [split; reflexivity|]. simpl.
  rewrite IH1, IH2. split; reflexivity.
Qed.

(** What the bound means for one label. *)
Lemma reading g c e : inE RT e = true -> le RT g (add RT (@emb1 RT c) e) ->
  lo (Datatypes.fst g) <= c /\ forall b, hi (Datatypes.fst g) = Some b -> c <= b.
Proof.
  intros He Hle. destruct (emb1_rt c) as [E1 E2].
  apply (f_equal Datatypes.fst) in Hle. simpl in Hle.
  pose proof (f_equal lo Hle) as Hl. pose proof (f_equal hi Hle) as Hh. simpl in Hl, Hh.
  rewrite E1 in Hl. rewrite E2 in Hh.
  destruct e as [[el eh ew] e2]. unfold inE in He; simpl in He. unfold pinE in He; simpl in He.
  destruct eh as [[|eh]|]; try discriminate. destruct el; [|discriminate ew]. simpl in Hl, Hh.
  split.
  - rewrite Nat.add_0_r in Hl. lia.
  - intros b Hb. rewrite Hb in Hh. unfold omax in Hh. injection Hh. lia.
Qed.

(** Every interval contract is a runtime guarantee: the count of each variable lies in
    the runtime interval of its grade, both ends. *)
Theorem count_sound_rt decode Γ γ t σ :
  Consistent ε \/ (absurd_free t /\ forall x, x < length Γ -> absurd_free (σ x)) ->
  [Γ |-[de] t : tNat] -> usage RT decode (fun r => le RT (decode r) (one RT)) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage RT decode (fun r => le RT (decode r) (one RT)) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext RT decode (σ x)) (ext RT decode t) k tr /\
    forall x, x < length Γ ->
      lo (Datatypes.fst (γ x)) <= cnt tr x /\ forall b, hi (Datatypes.fst (γ x)) = Some b -> cnt tr x <= b.
Proof.
  apply (count_sound_read RT laws decode (fun r => le RT (decode r) (one RT))
    (fun r H _ => PRgood_le_one RT (decode r) H) (fun g c => lo (Datatypes.fst g) <= c /\ forall b, hi (Datatypes.fst g) = Some b -> c <= b)).
  intros g c e. apply reading.
Qed.

Print Assumptions count_sound_rt.
