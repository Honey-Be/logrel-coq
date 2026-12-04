(** * LogRel.Graded.CountInst: what [count_sound] says for three grade structures
    (stage R5c).

    [count_sound_read]: if every bound [γ x ≤ cnt + e] ([e ∈ E]) implies [Q (γ x) cnt],
    then [Q] holds for every variable of the program and its count.  The instances: the
    five-element structure of [Five.v], the intervals with a phase of [IntExt.v] and the
    fractions of [Frac.v] (the phase-split intervals of [IntRT.v] are in [CountRT.v]).
    The laws ([CountLaws]) and the readings are those of the earlier [CountInst.v].

    The earlier development needed a side condition on [prodrec] grades ([PRgood]) and
    showed with fractions that it is needed.  This calculus has strong Σ only (stage R2
    adds weak Σ and [prodrec]), with G4's meet rule for pairs, so no side condition
    appears yet. *)
From Stdlib Require Import Bool List Arith Lia QArith Qcanon Psatz Lqa ZArith.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.Graded Require Import Modality Five IntExt Frac Usage Target Erasure ErasureFund
  Count CountFund.
Import DeclarativeTypingData.
Local Open Scope nat_scope.

Section Read.
  Variable R : Modality.
  Hypothesis CL : CountLaws R.
  Variable decode : grade -> M R.

  Theorem count_sound_read (Q : M R -> nat -> Prop)
    (HQ : forall g c e, inE R e = true -> le R g (add R (emb1 c) e) -> Q g c)
    Γ γ t σ :
    [Γ |-[de] t : tNat] -> usage R decode γ t -> [ε |-[de]s σ : Γ] ->
    (forall x, exists δ, usage R decode δ (σ x)) ->
    exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext R decode (σ x)) (ext R decode t) k tr /\
      forall x, x < length Γ -> Q (γ x) (cnt tr x).
  Proof.
    intros Ht Hu Hσ Hus.
    destruct (count_sound R CL decode Γ γ t σ Ht Hu Hσ Hus) as (k & tr & Hs & Hc & Hb).
    exists k, tr. split; [exact Hs|split; [exact Hc|]].
    intros x Hx. destruct (Hb x Hx) as (e & He & Hle). eapply HQ; eassumption.
  Qed.
End Read.

Module FiveCount.

Lemma le5_spec p q : le5b p q = true -> le Five p q.
Proof. unfold le5b. intros H. apply eqb5_spec in H. exact H. Qed.

Definition N0_b := fa (fun p => fa (fun r => fa (fun z => fa (fun s => fa (fun n =>
  le5b (nr5 p r z s n) (add5 n z)))))).
Lemma N0_b_ok : N0_b = true. Proof. vm_compute. reflexivity. Qed.
Definition N1_b := fa (fun p => fa (fun r => fa (fun z => fa (fun s => fa (fun a => fa (fun m =>
  le5b (nr5 p r z s (add5 a m)) (add5 a (add5 s (add5 (mul5 p m) (mul5 r (nr5 p r z s m))))))))))).
Lemma N1_b_ok : N1_b = true. Proof. vm_compute. reflexivity. Qed.

Lemma laws : CountLaws Five.
Proof.
  constructor.
  - intros p q; destruct p, q; simpl; congruence.
  - intros p r; destruct p, r; reflexivity.
  - intros p r z s n. apply le5_spec.
    exact (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ N0_b_ok p) r) z) s) n).
  - intros p r z s a m. apply le5_spec.
    exact (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ (fa_ok _ N1_b_ok p) r) z) s) a) m).
Qed.

Lemma emb1_five_W k : @emb1 Five (S (S k)) = W.
Proof.
  induction k; [reflexivity|].
  change (@emb1 Five (S (S (S k)))) with (add5 I (@emb1 Five (S (S k)))). now rewrite IHk.
Qed.

Lemma emb1_five k : @emb1 Five k = match k with 0 => O | 1 => I | _ => W end.
Proof. destruct k as [|[|k]]; [reflexivity | reflexivity | apply emb1_five_W]. Qed.

(** What the bound means: a grade in E (0, ε, π) allows no runtime forcing at all,
    1 allows at most one, ω any number. *)
Lemma reading g c e : inE Five e = true -> le Five g (add Five (@emb1 Five c) e) ->
  (inE Five g = true -> c = 0) /\ (g = I -> c <= 1).
Proof.
  rewrite emb1_five. intros He H.
  destruct c as [|[|c]], g, e; try discriminate; simpl in H; try discriminate;
    split; intros; try discriminate; lia.
Qed.

(** In a program of type ℕ, a variable whose grade is in E (0, ε, π) is never forced, and
    a variable of grade 1 at most once. *)
Theorem count_sound_five decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage Five decode γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage Five decode δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext Five decode (σ x)) (ext Five decode t) k tr /\
    forall x, x < length Γ ->
      (inE Five (γ x) = true -> cnt tr x = 0) /\ (γ x = I -> cnt tr x <= 1).
Proof.
  apply (count_sound_read Five laws decode (fun g c => (inE Five g = true -> c = 0) /\ (g = I -> c <= 1))).
  intros g c e. apply reading.
Qed.

End FiveCount.

Module IntCount.

Lemma laws : CountLaws IntMod.
Proof.
  constructor.
  - intros p q; destruct p as [|[[] ? ?] ?], q as [|[[] ? ?] ?]; simpl; congruence.
  - intros p r. destruct r, p; reflexivity.
  - unfold le; simpl. law.
  - unfold le; simpl. law.
Qed.

Lemma emb1_int k : exists H, @emb1 IntMod (S k) = GN (mkR true (S k) (Some (S k))) H.
Proof.
  induction k as [|k (H & IH)]; [exists eq_refl; reflexivity|].
  change (@emb1 IntMod (S (S k))) with (gadd gone (@emb1 IntMod (S k))). rewrite IH.
  assert (W : wfR (mkR true (S (S k)) (Some (S (S k)))) = true)
    by (unfold wfR; simpl; try (apply andb_true_intro; split); apply Nat.leb_le; lia).
  exists W. apply GN_ext. unfold radd; simpl. f_equal; lia.
Qed.

(** What the bound means: the runtime count of a label is at most the upper end of its
    interval, and a label whose grade is in E (0 or a ghost interval) is never forced.
    Lower ends bound nothing at runtime: [+] joins the phases, so [[2,2]] at runtime
    may be one runtime use plus one ghost use. *)
Definition hi_of (g : G) : ninf := match g with GZ => Some 0 | GN r _ => hi r end.

Lemma reading g c e : inE IntMod e = true -> le IntMod g (add IntMod (@emb1 IntMod c) e) ->
  (inE IntMod g = true -> c = 0) /\ (forall b, hi_of g = Some b -> c <= b).
Proof.
  intros He Hle. destruct c as [|k]; [split; [reflexivity | intros; lia]|].
  destruct (emb1_int k) as (Hk & Hemb). rewrite Hemb in Hle.
  (* the right-hand side is a runtime interval whose upper end is at least k+1 *)
  assert (Hx : exists rx Hx, add IntMod (GN (mkR true (S k) (Some (S k))) Hk) e = GN rx Hx /\ ph rx = true /\
                 forall h, hi rx = Some h -> S k <= h).
  { destruct e as [|re He']; simpl.
    - eexists _, Hk. split; [reflexivity|]. split; [reflexivity|]. simpl; intros h E; injection E; lia.
    - eexists _, _. split; [reflexivity|]. split; [reflexivity|]. simpl. unfold oadd.
      destruct (hi re); intros h E; [injection E; lia | discriminate]. }
  destruct Hx as (rx & Hrx & Ex & Hpx & Hhx). rewrite Ex in Hle. unfold le in Hle; simpl in Hle.
  destruct g as [|[pg lg hg] Hg]; simpl in Hle; [discriminate|].
  apply (f_equal IntExt.raw) in Hle. simpl in Hle. injection Hle. intros Hh _ Hp.
  destruct rx as [px lx hx]; simpl in *. subst px.
  split; simpl.
  - intros E. destruct pg; discriminate.
  - intros b ->. unfold omax in Hh. destruct hx as [h|]; [|discriminate].
    injection Hh. intros Hb. specialize (Hhx h eq_refl). lia.
Qed.

(** The decomposition behind it: one runtime use plus one ghost use is the grade
    [[2,2]] at runtime. *)
Lemma runtime_2_is_1_plus_ghost_1 :
  add IntMod gone (GN (mkR false 1 (Some 1)) eq_refl) = GN (mkR true 2 (Some 2)) eq_refl.
Proof. apply GN_ext. reflexivity. Qed.

Theorem count_sound_int decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage IntMod decode γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage IntMod decode δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext IntMod decode (σ x)) (ext IntMod decode t) k tr /\
    forall x, x < length Γ ->
      (inE IntMod (γ x) = true -> cnt tr x = 0) /\ (forall b, hi_of (γ x) = Some b -> cnt tr x <= b).
Proof.
  apply (count_sound_read IntMod laws decode (fun g c => (inE IntMod g = true -> c = 0) /\ (forall b, hi_of g = Some b -> c <= b))).
  intros g c e. apply reading.
Qed.

End IntCount.

Module FracCount.
Local Open Scope Q_scope.

Section L.
Notation "p + q" := (fgadd p q). Notation "p * q" := (fgmul p q). Notation "p ∧ q" := (fgmeet p q) (at level 40).
Lemma N0 p r z s n : fle (fgnr p r z s n) (n + z).
Proof. unfold fle. flaw. Qed.
Lemma N1 p r z s a m : fle (fgnr p r z s (a + m)) (a + (s + (p * m + r * fgnr p r z s m))).
Proof. unfold fle. flaw. Qed.
End L.

Lemma laws : CountLaws FracMod.
Proof.
  constructor.
  - intros p q; destruct p as [|[] ? ?], q as [|[] ? ?]; simpl; congruence.
  - intros p r. destruct r, p; reflexivity.
  - exact N0.
  - exact N1.
Qed.

Lemma emb1_frac k : exists q H, @emb1 FracMod (S k) = FN true (Some q) H /\ this q == inject_Z (Z.of_nat (S k)).
Proof.
  induction k as [|k (q & H & IH & Hq)].
  - eexists _, _. split; [reflexivity|]. reflexivity.
  - change (@emb1 FracMod (S (S k))) with (fgadd fgone (@emb1 FracMod (S k))). rewrite IH.
    eexists _, _. split; [reflexivity|]. unfold Qcplus, Q2Qc. cbn [this]. rewrite Qred_correct.
    rewrite Hq, (Nat2Z.inj_succ (S k)), <- Z.add_1_l, inject_Z_plus. reflexivity.
Qed.

(** What the bound means: the runtime count of a label is at most its fraction, and a
    label whose grade is in E (0 or a ghost fraction) is never forced.  So a runtime
    grade below 1 also forbids every forcing. *)
Definition frac_of (g : F) : option Q :=
  match g with FZ => Some 0 | FN _ (Some f) _ => Some (this f) | FN _ None _ => None end.

Lemma wf_pos q : wfq (Some q) = true -> 0 < this q.
Proof. unfold wfq, qpos. destruct (Qclt_le_dec 0 q) as [H|]; [|discriminate]. intros _. exact H. Qed.

Lemma reading g c e : inE FracMod e = true -> le FracMod g (add FracMod (@emb1 FracMod c) e) ->
  (inE FracMod g = true -> c = 0%nat) /\ (forall f, frac_of g = Some f -> inject_Z (Z.of_nat c) <= f).
Proof.
  intros He Hle. destruct c as [|k].
  - split; [reflexivity|]. intros f Hf. destruct g as [|pg [fg|] Hg]; simpl in Hf; try discriminate;
      injection Hf as <-; [apply Qle_refl|].
    apply Qlt_le_weak, wf_pos, Hg.
  - destruct (emb1_frac k) as (q & Hq & Hemb & Hqv). rewrite Hemb in Hle.
    assert (Hx : exists px fx Hx, add FracMod (FN true (Some q) Hq) e = FN px fx Hx /\ px = true /\
                   forall y, fx = Some y -> this q <= this y).
    { destruct e as [|pe fe He']; simpl.
      - eexists _, _, _. split; [reflexivity|]. split; [reflexivity|]. intros y E; injection E as <-.
        apply Qle_refl.
      - eexists _, _, _. split; [reflexivity|]. split; [reflexivity|]. unfold fadd.
        destruct fe as [f0|]; intros y E; [|discriminate]. injection E as <-.
        pose proof (wf_pos _ He') as Hp0. unfold Qcplus, Q2Qc. cbn [this]. rewrite Qred_correct. lra. }
    destruct Hx as (px & fx & Hx & Ex & -> & Hfx). rewrite Ex in Hle. unfold le in Hle; simpl in Hle.
    destruct g as [|pg fg Hg]; simpl in Hle; [discriminate|].
    apply (f_equal Frac.raw) in Hle. simpl in Hle. injection Hle. intros Hf Hp.
    split; simpl.
    + intros E. destruct pg; discriminate.
    + intros f Hfo. destruct fg as [f'|]; [|discriminate]. injection Hfo as <-.
      unfold fmax in Hf. destruct fx as [y|]; [|discriminate]. injection Hf. unfold qmax.
      destruct (Qclt_le_dec f' y) as [Hlt|Hle']; intros E.
      * exfalso. rewrite <- E in Hlt. unfold Qclt in Hlt. apply (Qlt_irrefl _ Hlt).
      * specialize (Hfx y eq_refl). rewrite <- Hqv. eapply Qle_trans; [exact Hfx|]. exact Hle'.
Qed.

Theorem count_sound_frac decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage FracMod decode γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage FracMod decode δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext FracMod decode (σ x)) (ext FracMod decode t) k tr /\
    forall x, (x < length Γ)%nat ->
      (inE FracMod (γ x) = true -> cnt tr x = 0%nat) /\
      (forall f, frac_of (γ x) = Some f -> inject_Z (Z.of_nat (cnt tr x)) <= f).
Proof.
  apply (count_sound_read FracMod laws decode (fun g c => (inE FracMod g = true -> c = 0%nat) /\ (forall f, frac_of g = Some f -> inject_Z (Z.of_nat c) <= f))).
  intros g c e. apply reading.
Qed.

End FracCount.

Print Assumptions FiveCount.count_sound_five.
Print Assumptions IntCount.count_sound_int.
Print Assumptions FracCount.count_sound_frac.
