(** * LogRel.Graded.CountExamples: rejections and an exact count (stage R5d).

    The rejection examples of the earlier [DTTMeta.v], ported to the usage judgment of
    [Usage.v].  A rejection here says that a term has no usage at all, for any usage
    vector, so it does not depend on typing.  The grades of a term are codes ([grade :=
    nat]); [decode] interprets them, and each example only asks what [decode] gives on
    the codes it uses.

    The earlier examples that used a variable twice did so with a pair [(x, x)]; pairs
    now follow G4's meet rule ([p·γ ∧ δ]), under which [(x, x)^1] uses [x] once, so the
    examples use [f x x] with [f] free instead.

    [exact_count]: the program [succ x] with [x] of grade "exactly 1" ([1,1] at runtime),
    closed by [x := 0], forces [x] exactly once, as [count_sound_rt] says. *)
From Stdlib Require Import Arith Lia.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.Graded Require Import Modality Five IntExt IntRT Usage Target Erasure ErasureFund
  Count CountFund CountRT.
Import DeclarativeTypingData.

(** ** Five-element structure *)
Module RejectFive.
Section S.
  Variable decode : grade -> M Five.
  Variable prA : grade -> Prop.

  (** A linear variable used twice: [λ^1 x. f ·^1 x ·^1 x]. *)
  Theorem reject_dup g h A γ : decode g = Five.I -> decode h = Five.I ->
    ~ usage Five decode prA γ (tLambda g A (tApp h (tApp h (tRel 1) (tRel 0)) (tRel 0))).
  Proof.
    intros Hg Hh Hu.
    apply gen_lam in Hu as (g0 & _ & Hb).
    apply gen_app in Hb as (g1 & d1 & Hle1 & Hf & Hx2).
    apply gen_app in Hf as (g2 & d2 & Hle2 & Hv & Hx1).
    apply gen_var in Hv, Hx1, Hx2.
    assert (K : le Five (decode g)
      (add Five (add Five (zero Five) (mul Five (decode h) (one Five))) (mul Five (decode h) (one Five)))).
    { eapply le_trans; [exact (Hle1 0)|]. apply add_mono.
      - eapply le_trans; [exact (Hle2 0)|]. apply add_mono; [exact (Hv 0)|].
        apply mul_mono_l, (Hx1 0).
      - apply mul_mono_l, (Hx2 0). }
    rewrite Hg, Hh in K. vm_compute in K. discriminate K.
  Qed.

  (** A ghost variable used at runtime: [λ^π x. succ x] ([π] is erased). *)
  Theorem reject_ghost g A γ : decode g = Five.Pi -> ~ usage Five decode prA γ (tLambda g A (tSucc (tRel 0))).
  Proof.
    intros Hg Hu.
    apply gen_lam in Hu as (g0 & _ & Hb).
    apply gen_succ, gen_var in Hb.
    pose proof (Hb 0) as K. cbn in K. rewrite Hg in K. vm_compute in K. discriminate K.
  Qed.
End S.
End RejectFive.

(** ** Intervals with a phase: a lower bound *)
Module RejectInt.
Section S.
  Variable decode : grade -> M IntMod.
  Variable prA : grade -> Prop.

  (** [λ^[1,1] x. 0]: the runtime interval [1,1] demands one use. *)
  Theorem reject_unused g A γ : decode g = gone -> ~ usage IntMod decode prA γ (tLambda g A tZero).
  Proof.
    intros Hg Hu.
    apply gen_lam in Hu as (g0 & _ & Hb).
    apply gen_zero in Hb. pose proof (Hb 0) as K. cbn in K. rewrite Hg in K.
    unfold le in K. simpl in K. apply (f_equal IntExt.raw) in K. simpl in K. discriminate K.
  Qed.
End S.
End RejectInt.

(** ** Phase-split intervals: every kind of contract *)
Module RejectRT.
Import IntRT.

Definition run (a : nat) (b : ninf) (H : oleb a b = true) : M RT := Datatypes.pair (mkI a b H) (mkI a b H).
Definition unused := run 0 (Some 0) eq_refl.
Definition at_most_1 := run 0 (Some 1) eq_refl.
Definition at_least_2 := run 2 None eq_refl.
Definition between_1_3 := run 1 (Some 3) eq_refl.
Definition exactly_1 := run 1 (Some 1) eq_refl.

Lemma not_le_lo p q : lo (Datatypes.fst q) < lo (Datatypes.fst p) -> ~ le RT p q.
Proof. intros H K. apply (f_equal (fun x => lo (Datatypes.fst x))) in K. simpl in K. lia. Qed.

Lemma not_le_hi p q b c : hi (Datatypes.fst p) = Some b -> hi (Datatypes.fst q) = Some c -> b < c -> ~ le RT p q.
Proof.
  intros Hp Hq H K. apply (f_equal (fun x => hi (Datatypes.fst x))) in K. simpl in K.
  rewrite Hp, Hq in K. unfold omax in K. injection K. lia.
Qed.

Section S.
  Variable decode : grade -> M RT.
  Variable prA : grade -> Prop.

  Lemma succ_var_usage g A γ : usage RT decode prA γ (tLambda g A (tSucc (tRel 0))) -> le RT (decode g) (one RT).
  Proof.
    intros Hu. apply gen_lam in Hu as (g0 & _ & Hb).
    apply gen_succ, gen_var in Hb. exact (Hb 0).
  Qed.

  Lemma dup_var_usage g h A γ : decode h = one RT ->
    usage RT decode prA γ (tLambda g A (tApp h (tApp h (tRel 1) (tRel 0)) (tRel 0))) ->
    le RT (decode g) (add RT (one RT) (one RT)).
  Proof.
    intros Hh Hu.
    apply gen_lam in Hu as (g0 & _ & Hb).
    apply gen_app in Hb as (g1 & d1 & Hle1 & Hf & Hx2).
    apply gen_app in Hf as (g2 & d2 & Hle2 & Hv & Hx1).
    apply gen_var in Hv, Hx1, Hx2.
    assert (K : le RT (decode g)
      (add RT (add RT (zero RT) (mul RT (decode h) (one RT))) (mul RT (decode h) (one RT)))).
    { eapply le_trans; [exact (Hle1 0)|]. apply add_mono.
      - eapply le_trans; [exact (Hle2 0)|]. apply add_mono; [exact (Hv 0)|].
        apply mul_mono_l, (Hx1 0).
      - apply mul_mono_l, (Hx2 0). }
    rewrite Hh, (add_0_l RT), (mul_1_l RT) in K. exact K.
  Qed.

  (** Unused, but used once. *)
  Theorem reject_unused g A γ : decode g = unused -> ~ usage RT decode prA γ (tLambda g A (tSucc (tRel 0))).
  Proof. intros Hg H. apply succ_var_usage in H. rewrite Hg in H. revert H. eapply not_le_hi; reflexivity || lia. Qed.

  (** At least 2, but used once. *)
  Theorem reject_at_least g A γ : decode g = at_least_2 -> ~ usage RT decode prA γ (tLambda g A (tSucc (tRel 0))).
  Proof. intros Hg H. apply succ_var_usage in H. rewrite Hg in H. revert H. apply not_le_lo. simpl. lia. Qed.

  (** At most 1, but used twice. *)
  Theorem reject_at_most g h A γ : decode g = at_most_1 -> decode h = one RT ->
    ~ usage RT decode prA γ (tLambda g A (tApp h (tApp h (tRel 1) (tRel 0)) (tRel 0))).
  Proof. intros Hg Hh H. apply dup_var_usage in H; [|exact Hh]. rewrite Hg in H. revert H. eapply not_le_hi; reflexivity || lia. Qed.

  (** Exactly 1, but used twice. *)
  Theorem reject_exactly g h A γ : decode g = exactly_1 -> decode h = one RT ->
    ~ usage RT decode prA γ (tLambda g A (tApp h (tApp h (tRel 1) (tRel 0)) (tRel 0))).
  Proof. intros Hg Hh H. apply dup_var_usage in H; [|exact Hh]. rewrite Hg in H. revert H. eapply not_le_hi; reflexivity || lia. Qed.

  (** Between 1 and 3, used once: accepted. *)
  Lemma accept_between g A : decode g = between_1_3 ->
    usage RT decode prA (@vzero RT) (tLambda g A (tSucc (tRel 0))).
  Proof.
    intros Hg. apply u_lam. eapply u_sub; [apply u_succ, u_var|].
    intros [|x]; cbn; [rewrite Hg|]; unfold le; cbn;
      unfold between_1_3, run, pmeet, pzero, pone; cbn; f_equal; apply I_ext; reflexivity.
  Qed.
End S.

(** ** An exact count *)
Section Exact.
  Variable decode : grade -> M RT.

  (** [x : ℕ ⊢ succ x : ℕ] with [x] of grade "exactly 1", closed by [x := 0]: the
      program evaluates to 1 and forces [x] exactly once.  The program and the closing term
      have no [absurd], so no consistency premise is needed (stage J). *)
  Theorem exact_count :
    exists k tr, sevaln (tSucc (tRel 0))[tZero..] k /\
      cevaln (fun x => ext RT decode ((tZero..) x)) (ext RT decode (tSucc (tRel 0))) k tr /\
      cnt tr 0 = 1.
  Proof.
    assert (Hwf : [|-[de] ε,, tNat]) by (constructor; [constructor|constructor; constructor]).
    destruct (count_sound_rt decode (ε,, tNat) (@unitv RT 0) (tSucc (tRel 0)) (tZero..))
      as (k & tr & Hs & Hc & Hb).
    - right. split; [exact Logic.I|]. intros [|x] _; exact Logic.I.
    - constructor. constructor; [exact Hwf|constructor].
    - apply u_succ, u_var.
    - constructor; [constructor|]. cbn. constructor. constructor.
    - intros x. destruct x; cbn; [exists (@vzero RT); apply u_zero|exists (@unitv RT x); apply u_var].
    - exists k, tr. split; [exact Hs|split; [exact Hc|]].
      destruct (Hb 0 ltac:(cbn; lia)) as [Hlo Hhi]. cbn in Hlo.
      specialize (Hhi 1 eq_refl). lia.
  Qed.
End Exact.
End RejectRT.

Print Assumptions RejectFive.reject_dup.
Print Assumptions RejectRT.exact_count.
