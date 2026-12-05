(** * LogRel.Graded.CountInst: what [count_sound] says for three grade structures
    (stage R5c).

    [count_sound_read]: if every bound [γ x ≤ cnt + e] ([e ∈ E]) implies [Q (γ x) cnt],
    then [Q] holds for every variable of the program and its count.  The instances: the
    five-element structure of [Five.v], the intervals with a phase of [IntExt.v] and the
    fractions of [Frac.v] (the phase-split intervals of [IntRT.v] are in [CountRT.v]).
    The laws ([CountLaws]) and the readings are those of the earlier [CountInst.v].

    Weak Σ and [prodrec] (stage R2) bring back the side condition of the earlier
    development: a [prodrec] grade [r] outside E must charge its scrutinee enough,
    [PRgood r] ([r · k ≤ k + e] with [e ∈ E]).  The usage judgment takes the allowed
    [prodrec] grades as a parameter [prA]; [count_sound] needs [PRgood] of every allowed
    runtime grade.  In the five-element structure and the intervals every grade outside
    E is good, so [prA] can allow every grade.  With fractions [½] is not good:
    [count_sound_frac] allows only good grades, and [prodrec_condition_needed] shows with
    [prodrec ½ x 0] that the conclusion of [count_sound] fails once [½] is allowed. *)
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
  Variable prA : grade -> Prop.
  Hypothesis HPR : forall r, prA r -> inE R (decode r) = false -> PRgood (decode r).

  Theorem count_sound_read (Q : M R -> nat -> Prop)
    (HQ : forall g c e, inE R e = true -> le R g (add R (emb1 c) e) -> Q g c)
    Γ γ t σ :
    Consistent ε \/ (absurd_free t /\ forall x, x < length Γ -> absurd_free (σ x)) ->
    [Γ |-[de] t : tNat] -> usage R decode prA γ t -> [ε |-[de]s σ : Γ] ->
    (forall x, exists δ, usage R decode prA δ (σ x)) ->
    exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext R decode (σ x)) (ext R decode t) k tr /\
      forall x, x < length Γ -> Q (γ x) (cnt tr x).
  Proof.
    intros Hε Ht Hu Hσ Hus.
    destruct (count_sound R CL decode prA HPR Γ γ t σ Hε Ht Hu Hσ Hus) as (k & tr & Hs & Hc & Hb).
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

(** Every grade outside E charges the scrutinee of [prodrec] enough. *)
Lemma PRgood_all r : inE Five r = false -> @PRgood Five r.
Proof.
  intros Hr k. exists O. split; [reflexivity|]. rewrite emb1_five.
  destruct r; try discriminate; destruct k as [|[|k]]; reflexivity.
Qed.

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
  Consistent ε \/ (absurd_free t /\ forall x, x < length Γ -> absurd_free (σ x)) ->
  [Γ |-[de] t : tNat] -> usage Five decode (fun _ => True) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage Five decode (fun _ => True) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext Five decode (σ x)) (ext Five decode t) k tr /\
    forall x, x < length Γ ->
      (inE Five (γ x) = true -> cnt tr x = 0) /\ (γ x = I -> cnt tr x <= 1).
Proof.
  apply (count_sound_read Five laws decode (fun _ => True) (fun r _ => PRgood_all (decode r)) (fun g c => (inE Five g = true -> c = 0) /\ (g = I -> c <= 1))).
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

Lemma wf_pt n : 1 <= n -> wfR (mkR false n (Some n)) = true.
Proof. intros H. unfold wfR; simpl. try (apply andb_true_intro; split); apply Nat.leb_le; lia. Qed.

(** Every runtime grade charges the scrutinee of [prodrec] enough (up to ghost slack):
    [r = [a,b]] with [a ≥ 2] overcharges [k] forcings by [(a-1)·k], which the slack
    absorbs as ghost uses. *)
Lemma PRgood_all r : inE IntMod r = false -> @PRgood IntMod r.
Proof.
  intros Hr [|k]; [exists GZ; split; [reflexivity|]; destruct r; reflexivity|].
  destruct (emb1_int k) as (Hk & ->).
  destruct r as [|[ph a b] H]; [discriminate|]. simpl in Hr. destruct ph; [|discriminate].
  destruct (Nat.le_gt_cases a 1) as [Ha|Ha].
  - exists GZ. split; [reflexivity|]. unfold le; simpl. apply GN_ext.
    unfold rmul, rmeet, radd; simpl. unfold wfR in H; simpl in H.
    f_equal; [symmetry; apply Nat.min_l; nia|]. unfold omul, omax. destruct b as [b|]; [|reflexivity].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. f_equal; symmetry; apply Nat.max_l; nia.
  - assert (Hpos : 1 <= (a - 1) * S k) by (destruct a as [|[|a]]; simpl; lia).
    exists (GN (mkR false ((a - 1) * S k) (Some ((a - 1) * S k))) (wf_pt _ Hpos)).
    split; [reflexivity|]. unfold le; simpl. apply GN_ext.
    unfold rmul, rmeet, radd; simpl. unfold wfR in H; simpl in H.
    f_equal; [symmetry; apply Nat.min_l; nia|]. unfold omul, omax, oadd. destruct b as [b|]; [|reflexivity].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. f_equal; symmetry; apply Nat.max_l; nia.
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
  Consistent ε \/ (absurd_free t /\ forall x, x < length Γ -> absurd_free (σ x)) ->
  [Γ |-[de] t : tNat] -> usage IntMod decode (fun _ => True) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage IntMod decode (fun _ => True) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext IntMod decode (σ x)) (ext IntMod decode t) k tr /\
    forall x, x < length Γ ->
      (inE IntMod (γ x) = true -> cnt tr x = 0) /\ (forall b, hi_of (γ x) = Some b -> cnt tr x <= b).
Proof.
  apply (count_sound_read IntMod laws decode (fun _ => True) (fun r _ => PRgood_all (decode r)) (fun g c => (inE IntMod g = true -> c = 0) /\ (forall b, hi_of g = Some b -> c <= b))).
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
  Consistent ε \/ (absurd_free t /\ forall x, (x < length Γ)%nat -> absurd_free (σ x)) ->
  [Γ |-[de] t : tNat] -> usage FracMod decode (fun r => PRgood (decode r)) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage FracMod decode (fun r => PRgood (decode r)) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext FracMod decode (σ x)) (ext FracMod decode t) k tr /\
    forall x, (x < length Γ)%nat ->
      (inE FracMod (γ x) = true -> cnt tr x = 0%nat) /\
      (forall f, frac_of (γ x) = Some f -> inject_Z (Z.of_nat (cnt tr x)) <= f).
Proof.
  apply (count_sound_read FracMod laws decode (fun r => PRgood (decode r)) (fun r H _ => H) (fun g c => (inE FracMod g = true -> c = 0%nat) /\ (forall f, frac_of g = Some f -> inject_Z (Z.of_nat c) <= f))).
  intros g c e. apply reading.
Qed.

(** ** The [prodrec] condition is needed

    [x : Σʷ ℕ ℕ ⊢ prodrec½ x 0 : ℕ] has usage [½] for [x] when [½] is an allowed
    [prodrec] grade, but call by name forces [x] once.  In the fraction structure the
    grade [½] allows no forcing at all, so the conclusion of [count_sound] fails for this
    program closed by [x := (0, 0)], while every other hypothesis holds.  The codes:
    [0] decodes to [½], every other code to [1]. *)
Definition half : F := FN true (Some (Q2Qc (1 # 2))) eq_refl.
Definition cx_decode (n : grade) : M FracMod := match n with 0%nat => half | _ => fgone end.

Definition cx_A : term := tSigW 1%nat tNat tNat.
Definition cx_Γ : context := ε,, cx_A.
Definition cx_t : term := tProdRec 0%nat 1%nat tNat (tRel 0%nat) tZero.
Definition cx_σ : nat -> term := ((tPairW 1%nat tNat tNat tZero tZero)..) .
Definition cx_γ : @uvec FracMod := vadd (@vmul FracMod half (@unitv FracMod 0%nat)) (@vzero FracMod).

Lemma cx_wf_nat Γ : [|-[de] Γ] -> [Γ |-[de] tNat].
Proof. intros H. now constructor. Qed.

Lemma cx_wfA Γ : [|-[de] Γ] -> [Γ |-[de] cx_A].
Proof. intros H. constructor; [now constructor|]. constructor. now constructor; [|apply cx_wf_nat]. Qed.

Lemma cx_wfΓ : [|-[de] cx_Γ].
Proof. constructor; [constructor|]. apply cx_wfA. constructor. Qed.

Lemma cx_typed : [cx_Γ |-[de] cx_t : tNat].
Proof.
  pose proof cx_wfΓ as H0.
  assert (H1 : [|-[de] cx_Γ,, tNat]) by (constructor; [exact H0|now apply cx_wf_nat]).
  assert (H2 : [|-[de] cx_Γ,, tNat,, tNat]) by (constructor; [exact H1|now apply cx_wf_nat]).
  unfold cx_t. refine (@wfTermProdRec cx_Γ 0%nat 1%nat tNat tNat tNat (tRel 0%nat) tZero _ _ _ _ _).
  - now apply cx_wf_nat.
  - now apply cx_wf_nat.
  - apply cx_wf_nat. constructor; [exact H0|]. now apply cx_wfA.
  - exact (wfVar H0 (in_here ε cx_A)).
  - change (prodRecMotive 1%nat tNat tNat tNat) with tNat. now constructor.
Qed.

Lemma cx_usage : usage FracMod cx_decode (fun _ => True) cx_γ cx_t.
Proof.
  unfold cx_γ, cx_t. apply (u_prodrec FracMod cx_decode (fun _ => True) 0%nat 1%nat
    (@unitv FracMod 0%nat) (@vzero FracMod)); [exact Logic.I|reflexivity|apply u_var|].
  eapply u_sub; [apply u_zero|]. intros [|[|x]]; reflexivity.
Qed.

Lemma cx_subst : [ε |-[de]s cx_σ : cx_Γ].
Proof.
  constructor; [constructor|]. cbn.
  assert (Hn : [ε |-[de] tNat]) by (constructor; constructor).
  assert (Hz : [ε |-[de] tZero : tNat]) by (constructor; constructor).
  constructor; [exact Hn| |exact Hz|exact Hz].
  constructor; [constructor; [constructor|exact Hn]].
Qed.

Lemma cx_subst_usage x : exists δ, usage FracMod cx_decode (fun _ => True) δ (cx_σ x).
Proof.
  destruct x as [|x]; cbn.
  - eexists. apply u_pairW; apply u_zero.
  - eexists. apply u_var.
Qed.

Lemma cx_eval : cevaln (fun x => ext FracMod cx_decode (cx_σ x)) (ext FracMod cx_decode cx_t) 0 (cons 0%nat nil).
Proof.
  constructor. change (cons 0%nat nil) with (cons 0%nat nil ++ (nil ++ nil)).
  eapply cs_step; [apply c_pr, c_var|]. eapply cs_step; [apply c_prP|]. apply cs_refl.
Qed.

(** A runtime grade below 1 allows no forcing: [½ ≤ 1 + e] fails for every [e ∈ E]. *)
Lemma cx_violates : ~ ub (cx_γ 0%nat) (@emb1 FracMod 1).
Proof.
  intros (e & He & Hle). destruct (reading _ _ _ He Hle) as [_ H].
  specialize (H (1 # 2) eq_refl). unfold Qle in H. simpl in H. lia.
Qed.

Lemma half_not_PRgood : ~ @PRgood FracMod half.
Proof. intros H. apply cx_violates. exact (H 1%nat). Qed.

(** Without the condition on [prodrec] grades, the conclusion of [count_sound] fails. *)
Theorem prodrec_condition_needed :
  ~ (forall Γ γ t σ,
       [Γ |-[de] t : tNat] -> usage FracMod cx_decode (fun _ => True) γ t -> [ε |-[de]s σ : Γ] ->
       (forall x, exists δ, usage FracMod cx_decode (fun _ => True) δ (σ x)) ->
       exists k tr, cevaln (fun x => ext FracMod cx_decode (σ x)) (ext FracMod cx_decode t) k tr /\
         forall x, (x < length Γ)%nat -> ub (γ x) (emb1 (cnt tr x))).
Proof.
  intros H.
  destruct (H cx_Γ cx_γ cx_t cx_σ cx_typed cx_usage cx_subst cx_subst_usage) as (k & tr & Hk & Hb).
  destruct (cevaln_det _ _ _ _ Hk _ _ cx_eval) as [_ ->].
  apply cx_violates. exact (Hb 0%nat ltac:(cbn; lia)).
Qed.

End FracCount.

Print Assumptions FiveCount.count_sound_five.
Print Assumptions IntCount.count_sound_int.
Print Assumptions FracCount.count_sound_frac.
Print Assumptions FracCount.prodrec_condition_needed.
