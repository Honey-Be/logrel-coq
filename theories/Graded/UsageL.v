(** * LogRel.Graded.UsageL: usage that charges type positions (stage O0, the L part of O)

    [Usage.v] does not count type annotations: a variable may occur in the domain of a
    [λ], the types of a pair, a motive, or in a proof at grade [0].  Its [0] is therefore
    the [ε] of the interval grades ([RhoMod.v]).  [usageL] separates the two: it is the
    judgment of [Usage.v] with every type annotation, and every proof, charged at a
    parameter grade [bz] (for the interval grades [ε], [RhoMod.reps]):
    - the domain of [λ] ([ul_lam]), the two types of [pair] and [pairʷ], the motives of
      [natrec], [emptyrec], [prodrec], [J] and [listrec], the annotations [A], [x], [y] of
      [J], [A] and [x] of [refl], and [A] of [nil], [cons] and [listrec]; a binding
      annotation contributes its tail ([vtl]), as a type former does;
    - the proofs [plam], [papp] and [absurd] are charged [bz] times the usages of their
      parts (in [Usage.v] they have usage [0] and their parts no usage at all);
    - every other rule is the one of [Usage.v].
    Annotations and proofs need [usageL] derivations of their own, so [usageL] is not
    [usage] at [bz := 0]; it implies [usage] when [bz·q ≤ 0] for every [q]
    ([usageL_usage]; for the interval grades [ε·q ∈ {0, ε}] and [ε ≤ 0]), so every erasure
    and counting theorem applies to it unchanged.

    Presence.  [rfv x t]: the variable [x] occurs in [t] outside the positions that typing
    at grade [0] makes irrelevant, the argument of [tApp 0] and the first component of
    [tPair 0] and [tPairW 0] ("relevant free variables").  [subject_presence]: if
    [usageL γ t] and [x ∈ rfv t] then [γ x ≠ 0], under
    - the well-behaved-zero laws ([WellBehavedZero]: [p + q = 0 → p = q = 0],
      [p·q = 0 → p = 0 ∨ q = 0], [0 ≤ p → p = 0], [nr p r z s n = 0 → z = s = n = 0];
      [1 ≠ 0] and [p ∧ q = 0 → p = q = 0] follow, [wbz_one], [wbz_meet]),
    - [bz ≠ 0], and
    - [decode g = 0 → g = 0] (only the code [0] denotes the grade [0]).
    The last two are needed ([presence_needs_bz], [presence_needs_decode]), and so is the
    restriction to relevant occurrences ([presence_needs_rfv]); no lemma here shows the
    need for each well-behaved-zero law.  The map's PRESENCE blocker (stage-O mapping,
    graded-prop area) lists four counterexamples to presence as stated in grade-rocq's L; (c), a code
    [g ≠ 0] with [decode g = 0], and (d), an argument at grade [0], concern the subject and
    are [presence_needs_decode] and [presence_needs_rfv]; (a) (no context closure) and (b)
    (a type known only up to conversion) concern the type of a typed term and need typing,
    so they belong to type presence (stage O12), not here.

    For the interval grades ([rho_wbz], [rho_presence]): with the code table [rdecode]
    and [bz := ε], a variable of grade [0] has no relevant occurrence.

    Also: renaming and substitution ([usageL_ren], [usageL_subst], [usageL_subst1],
    [usageL_subst2]), as in [Usage.v]. *)
From Stdlib Require Import Arith Lia.
From LogRel.AutoSubst Require Import core unscoped Ast.
From LogRel.Syntax Require Import BasicAst.
From LogRel.Graded Require Import Modality Usage RhoMod.
From LogRel.Graded Require IntRT.

(** * Relevant free variables *)
Fixpoint rfv (k : nat) (t : term) : Prop :=
  match t with
  | tRel x => x = k
  | tSort _ | tNat | tZero | tEmpty | tProp => False
  | tProd _ A B | tSig _ A B | tSigW _ A B | tPall A B => rfv k A \/ rfv (S k) B
  | tLambda _ A u | tPlam A u => rfv k A \/ rfv (S k) u
  | tApp g u v => rfv k u \/ (g <> 0 /\ rfv k v)
  | tSucc u | tFst _ u | tSnd _ u | tList u | tNil u | tPrf u => rfv k u
  | tNatElim _ _ P hz hs n => rfv (S k) P \/ rfv k hz \/ rfv k hs \/ rfv k n
  | tEmptyElim P e => rfv (S k) P \/ rfv k e
  | tPair g A B a b | tPairW g A B a b =>
      rfv k A \/ rfv (S k) B \/ (g <> 0 /\ rfv k a) \/ rfv k b
  | tId A x y => rfv k A \/ rfv k x \/ rfv k y
  | tRefl A x => rfv k A \/ rfv k x
  | tIdElim A x P hr y e =>
      rfv k A \/ rfv k x \/ rfv (S (S k)) P \/ rfv k hr \/ rfv k y \/ rfv k e
  | tProdRec _ _ C n u => rfv (S k) C \/ rfv k n \/ rfv (S (S k)) u
  | tCons A hd tl => rfv k A \/ rfv k hd \/ rfv k tl
  | tListElim _ _ _ A P hn hc l => rfv k A \/ rfv (S k) P \/ rfv k hn \/ rfv k hc \/ rfv k l
  | tPapp f a => rfv k f \/ rfv k a
  | tPAbsurd A e => rfv k A \/ rfv k e
  end.

(** * The well-behaved zero *)
Record WellBehavedZero (R : Modality) : Prop := {
  wbz_add : forall p q, add R p q = zero R -> p = zero R /\ q = zero R;
  wbz_mul : forall p q, mul R p q = zero R -> p = zero R \/ q = zero R;
  wbz_le : forall p, le R (zero R) p -> p = zero R;
  wbz_nr : forall p r z s n, nr R p r z s n = zero R ->
    z = zero R /\ s = zero R /\ n = zero R
}.

Lemma wbz_one R : one R <> zero R.
Proof. intros E. pose proof (inE_one R) as H. rewrite E, inE_zero in H. discriminate H. Qed.

Lemma wbz_meet R : WellBehavedZero R -> forall p q, meet R p q = zero R -> p = zero R /\ q = zero R.
Proof.
  intros W p q E. split; apply (wbz_le _ W); rewrite <- E; [apply meet_le_l|apply meet_le_r].
Qed.

(** * The judgment *)
Section UsageL.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.
  (** The grade charged at type positions and in proofs. *)
  Variable bz : M R.

  Local Notation M := (M R).
  Local Notation uvec := (uvec R).
  Local Notation "p ⊕ q" := (add R p q) (at level 50, left associativity).
  Local Notation "p ⊙ q" := (mul R p q) (at level 40, left associativity).
  Local Notation "p ⊓ q" := (meet R p q) (at level 40, left associativity).
  Local Notation "p ≼ q" := (Modality.le R p q) (at level 70).

  Inductive usageL : uvec -> term -> Prop :=
  | ul_var x : usageL (unitv x) (tRel x)
  | ul_sub g d t : usageL g t -> vle d g -> usageL d t
  | ul_sort s : usageL vzero (tSort s)
  | ul_prod gr d e A B : usageL d A -> usageL e B -> usageL (vadd d (vtl e)) (tProd gr A B)
  | ul_lam gr c g A t : usageL c A -> usageL (scons (decode gr) g) t ->
      usageL (vadd g (vmul bz c)) (tLambda gr A t)
  | ul_app gr g d t u : usageL g t -> usageL d u ->
      usageL (vadd g (vmul (decode gr) d)) (tApp gr t u)
  | ul_nat : usageL vzero tNat
  | ul_zero : usageL vzero tZero
  | ul_succ g t : usageL g t -> usageL g (tSucc t)
  | ul_natelim gp gq c g d e P hz hs n : usageL c P -> usageL g hz -> usageL d hs -> usageL e n ->
      usageL (vadd (vnr (decode gp) (decode gq) g d e) (vmul bz (vtl c))) (tNatElim gp gq P hz hs n)
  | ul_empty : usageL vzero tEmpty
  | ul_emptyelim c g P e : usageL c P -> usageL g e ->
      usageL (vadd g (vmul bz (vtl c))) (tEmptyElim P e)
  | ul_sig gr d e A B : usageL d A -> usageL e B -> usageL (vadd d (vtl e)) (tSig gr A B)
  | ul_pair gr c c' g d A B a b : usageL c A -> usageL c' B -> usageL g a -> usageL d b ->
      usageL (vadd (vmeet (vmul (decode gr) g) d) (vmul bz (vadd c (vtl c')))) (tPair gr A B a b)
  | ul_fst gr g t : decode gr ≼ one R -> usageL g t -> usageL g (tFst gr t)
  | ul_snd gr g t : usageL g t -> usageL g (tSnd gr t)
  | ul_id c d e A x y : usageL c A -> usageL d x -> usageL e y ->
      usageL (vadd c (vadd d e)) (tId A x y)
  | ul_refl c d A x : usageL c A -> usageL d x -> usageL (vmul bz (vadd c d)) (tRefl A x)
  | ul_idelim cA cx cP cy g d A x P hr y e :
      usageL cA A -> usageL cx x -> usageL cP P -> usageL cy y -> usageL g hr -> usageL d e ->
      usageL (vadd (vadd d g) (vmul bz (vadd cA (vadd cx (vadd (vtl (vtl cP)) cy)))))
        (tIdElim A x P hr y e)
  | ul_sigW gr d e A B : usageL d A -> usageL e B -> usageL (vadd d (vtl e)) (tSigW gr A B)
  | ul_pairW gr c c' g d A B a b : usageL c A -> usageL c' B -> usageL g a -> usageL d b ->
      usageL (vadd (vadd (vmul (decode gr) g) d) (vmul bz (vadd c (vtl c')))) (tPairW gr A B a b)
  | ul_prodrec r gr c g d C n u : prA r -> inE R (decode r) = false -> usageL c C -> usageL g n ->
      usageL (scons (decode r) (scons (decode r ⊙ decode gr) d)) u ->
      usageL (vadd (vadd (vmul (decode r) g) d) (vmul bz (vtl c))) (tProdRec r gr C n u)
  | ul_list c A : usageL c A -> usageL c (tList A)
  | ul_nil c A : usageL c A -> usageL (vmul bz c) (tNil A)
  | ul_cons c g d A hd tl : usageL c A -> usageL g hd -> usageL d tl ->
      usageL (vadd (vadd g d) (vmul bz c)) (tCons A hd tl)
  | ul_listelim gp gq gr cA cP g d e c x A P hn hc l :
      usageL cA A -> usageL cP P -> usageL g hn -> usageL d hc -> usageL e l ->
      LXSol R decode gp gq gr x -> LChiSol R decode gr g d c ->
      usageL (vadd (vadd (vmul x e) c) (vmul bz (vadd cA (vtl cP)))) (tListElim gp gq gr A P hn hc l)
  | ul_prop : usageL vzero tProp
  | ul_prf c P : usageL c P -> usageL c (tPrf P)
  | ul_pall d e A B : usageL d A -> usageL e B -> usageL (vadd d (vtl e)) (tPall A B)
  | ul_plam d e A t : usageL d A -> usageL e t -> usageL (vmul bz (vadd d (vtl e))) (tPlam A t)
  | ul_papp d e f a : usageL d f -> usageL e a -> usageL (vmul bz (vadd d e)) (tPapp f a)
  | ul_pabsurd d e A t : usageL d A -> usageL e t -> usageL (vmul bz (vadd d e)) (tPAbsurd A t).

  Lemma usageL_eq g d t : usageL g t -> (forall x, d x = g x) -> usageL d t.
  Proof. intros H E. eapply ul_sub; [exact H|]. intros x; rewrite E; apply le_refl. Qed.

  (** ** Generation lemmas *)

  (** The derivation ends in the rule of the head constructor, after one subsumption. *)
  Ltac genL :=
    let H := fresh "H" in let E := fresh "E" in
    intros H; match type of H with usageL _ ?T => remember T as TT eqn:E end;
    induction H; inversion E; subst;
    [ match goal with IH : _ = _ -> _ |- _ => specialize (IH eq_refl) end;
      repeat match goal with Hx : exists _, _ |- _ => destruct Hx end;
      repeat match goal with Hx : _ /\ _ |- _ => destruct Hx end;
      repeat eexists; (eapply vle_trans; eassumption) || eassumption
    | repeat eexists; first [apply vle_refl|eassumption] ].

  Ltac genL1 :=
    let H := fresh "H" in let E := fresh "E" in
    intros H; match type of H with usageL _ ?T => remember T as TT eqn:E end;
    induction H; inversion E; subst;
    [ match goal with IH : _ = _ -> _ |- _ => eapply ul_sub; [apply IH; reflexivity|assumption] end
    | assumption ].

  Lemma genL_var γ x : usageL γ (tRel x) -> vle γ (unitv x).
  Proof.
    intros H; remember (tRel x) as T eqn:E; induction H; inversion E; subst.
    - apply vle_refl.
    - eapply vle_trans; eauto.
  Qed.

  Lemma genL_const γ t : usageL γ t ->
    (t = tNat \/ t = tZero \/ t = tEmpty \/ t = tProp \/ exists s, t = tSort s) -> vle γ vzero.
  Proof.
    induction 1; intros Ht; try (apply vle_refl);
      try (destruct Ht as [E|[E|[E|[E|[s0 E]]]]]; discriminate E).
    eapply vle_trans; eauto.
  Qed.

  Lemma genL_prod γ gr A B : usageL γ (tProd gr A B) ->
    exists d e, vle γ (vadd d (vtl e)) /\ usageL d A /\ usageL e B.
  Proof. genL. Qed.

  Lemma genL_lam γ gr A t : usageL γ (tLambda gr A t) ->
    exists g c, vle γ (vadd g (vmul bz c)) /\ usageL c A /\ usageL (scons (decode gr) g) t.
  Proof. genL. Qed.

  Lemma genL_app γ gr t u : usageL γ (tApp gr t u) ->
    exists g d, vle γ (vadd g (vmul (decode gr) d)) /\ usageL g t /\ usageL d u.
  Proof. genL. Qed.

  Lemma genL_succ γ t : usageL γ (tSucc t) -> usageL γ t.
  Proof. genL1. Qed.

  Lemma genL_natelim γ gp gq P hz hs n : usageL γ (tNatElim gp gq P hz hs n) ->
    exists c g d e, vle γ (vadd (vnr (decode gp) (decode gq) g d e) (vmul bz (vtl c))) /\
      usageL c P /\ usageL g hz /\ usageL d hs /\ usageL e n.
  Proof. genL. Qed.

  Lemma genL_emptyelim γ P e : usageL γ (tEmptyElim P e) ->
    exists c g, vle γ (vadd g (vmul bz (vtl c))) /\ usageL c P /\ usageL g e.
  Proof. genL. Qed.

  Lemma genL_sig γ gr A B : usageL γ (tSig gr A B) ->
    exists d e, vle γ (vadd d (vtl e)) /\ usageL d A /\ usageL e B.
  Proof. genL. Qed.

  Lemma genL_pair γ gr A B a b : usageL γ (tPair gr A B a b) ->
    exists c c' g d, vle γ (vadd (vmeet (vmul (decode gr) g) d) (vmul bz (vadd c (vtl c')))) /\
      usageL c A /\ usageL c' B /\ usageL g a /\ usageL d b.
  Proof. genL. Qed.

  Lemma genL_fst γ gr t : usageL γ (tFst gr t) -> decode gr ≼ one R /\ usageL γ t.
  Proof.
    intros H; remember (tFst gr t) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusageL eq_refl). split; [assumption|]. eapply ul_sub; eauto.
    - auto.
  Qed.

  Lemma genL_snd γ gr t : usageL γ (tSnd gr t) -> usageL γ t.
  Proof. genL1. Qed.

  Lemma genL_id γ A x y : usageL γ (tId A x y) ->
    exists c d e, vle γ (vadd c (vadd d e)) /\ usageL c A /\ usageL d x /\ usageL e y.
  Proof. genL. Qed.

  Lemma genL_refl γ A x : usageL γ (tRefl A x) ->
    exists c d, vle γ (vmul bz (vadd c d)) /\ usageL c A /\ usageL d x.
  Proof. genL. Qed.

  Lemma genL_idelim γ A x P hr y e : usageL γ (tIdElim A x P hr y e) ->
    exists cA cx cP cy g d,
      vle γ (vadd (vadd d g) (vmul bz (vadd cA (vadd cx (vadd (vtl (vtl cP)) cy))))) /\
      usageL cA A /\ usageL cx x /\ usageL cP P /\ usageL cy y /\ usageL g hr /\ usageL d e.
  Proof. genL. Qed.

  Lemma genL_sigW γ gr A B : usageL γ (tSigW gr A B) ->
    exists d e, vle γ (vadd d (vtl e)) /\ usageL d A /\ usageL e B.
  Proof. genL. Qed.

  Lemma genL_pairW γ gr A B a b : usageL γ (tPairW gr A B a b) ->
    exists c c' g d, vle γ (vadd (vadd (vmul (decode gr) g) d) (vmul bz (vadd c (vtl c')))) /\
      usageL c A /\ usageL c' B /\ usageL g a /\ usageL d b.
  Proof. genL. Qed.

  Lemma genL_prodrec γ r gr C n u : usageL γ (tProdRec r gr C n u) ->
    exists c g d, vle γ (vadd (vadd (vmul (decode r) g) d) (vmul bz (vtl c))) /\
      prA r /\ inE R (decode r) = false /\ usageL c C /\ usageL g n /\
      usageL (scons (decode r) (scons (decode r ⊙ decode gr) d)) u.
  Proof. genL. Qed.

  Lemma genL_list γ A : usageL γ (tList A) -> usageL γ A.
  Proof. genL1. Qed.

  Lemma genL_nil γ A : usageL γ (tNil A) -> exists c, vle γ (vmul bz c) /\ usageL c A.
  Proof. genL. Qed.

  Lemma genL_cons γ A hd tl : usageL γ (tCons A hd tl) ->
    exists c g d, vle γ (vadd (vadd g d) (vmul bz c)) /\ usageL c A /\ usageL g hd /\ usageL d tl.
  Proof. genL. Qed.

  Lemma genL_listelim γ gp gq gr A P hn hc l : usageL γ (tListElim gp gq gr A P hn hc l) ->
    exists cA cP g d e c x, vle γ (vadd (vadd (vmul x e) c) (vmul bz (vadd cA (vtl cP)))) /\
      LXSol R decode gp gq gr x /\ LChiSol R decode gr g d c /\
      usageL cA A /\ usageL cP P /\ usageL g hn /\ usageL d hc /\ usageL e l.
  Proof.
    intros H; remember (tListElim gp gq gr A P hn hc l) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusageL eq_refl) as (cA' & cP' & g' & d' & e' & c' & x' & Hle & Hrest).
      exists cA', cP', g', d', e', c', x'. split; [eapply vle_trans; eassumption|exact Hrest].
    - do 7 eexists. split; [apply vle_refl|].
      repeat match goal with |- _ /\ _ => split end; eassumption.
  Qed.

  Lemma genL_prf γ P : usageL γ (tPrf P) -> usageL γ P.
  Proof. genL1. Qed.

  Lemma genL_pall γ A B : usageL γ (tPall A B) ->
    exists d e, vle γ (vadd d (vtl e)) /\ usageL d A /\ usageL e B.
  Proof. genL. Qed.

  Lemma genL_plam γ A t : usageL γ (tPlam A t) ->
    exists d e, vle γ (vmul bz (vadd d (vtl e))) /\ usageL d A /\ usageL e t.
  Proof. genL. Qed.

  Lemma genL_papp γ f a : usageL γ (tPapp f a) ->
    exists d e, vle γ (vmul bz (vadd d e)) /\ usageL d f /\ usageL e a.
  Proof. genL. Qed.

  Lemma genL_pabsurd γ A t : usageL γ (tPAbsurd A t) ->
    exists d e, vle γ (vmul bz (vadd d e)) /\ usageL d A /\ usageL e t.
  Proof. genL. Qed.

  (** ** [usageL] implies [usage] when a charge at [bz] is below [0] *)
  Section Transfer.
    Hypothesis Hbz : forall q, bz ⊙ q ≼ zero R.

    Lemma charge_le g c : vle (vadd g (vmul bz c)) g.
    Proof.
      intros x. unfold vadd, vmul. rewrite <- (madd_0_r R (g x)) at 2. apply add_mono_l, Hbz.
    Qed.

    Lemma charge_zero c : vle (vmul bz c) vzero.
    Proof. intros x. apply Hbz. Qed.

    Theorem usageL_usage γ t : usageL γ t -> usage R decode prA γ t.
    Proof.
      induction 1.
      - apply u_var.
      - eapply u_sub; eassumption.
      - apply u_sort.
      - now apply u_prod.
      - eapply u_sub; [apply u_lam; eassumption|apply charge_le].
      - now apply u_app.
      - apply u_nat.
      - apply u_zero.
      - now apply u_succ.
      - eapply u_sub; [apply u_natelim; eassumption|apply charge_le].
      - apply u_empty.
      - eapply u_sub; [apply u_emptyelim; eassumption|apply charge_le].
      - now apply u_sig.
      - eapply u_sub; [apply u_pair; eassumption|apply charge_le].
      - now apply u_fst.
      - now apply u_snd.
      - now apply u_id.
      - eapply u_sub; [apply u_refl|apply charge_zero].
      - eapply u_sub; [apply u_idelim; eassumption|apply charge_le].
      - now apply u_sigW.
      - eapply u_sub; [apply u_pairW; eassumption|apply charge_le].
      - eapply u_sub; [apply u_prodrec; eassumption|apply charge_le].
      - now apply u_list.
      - eapply u_sub; [apply u_nil|apply charge_zero].
      - eapply u_sub; [apply u_cons; eassumption|apply charge_le].
      - eapply u_sub; [eapply u_listelim; eassumption|apply charge_le].
      - apply u_prop.
      - now apply u_prf.
      - now apply u_pall.
      - eapply u_sub; [apply u_plam|apply charge_zero].
      - eapply u_sub; [apply u_papp|apply charge_zero].
      - eapply u_sub; [apply u_pabsurd|apply charge_zero].
    Qed.
  End Transfer.

  (** ** Subject presence *)
  Section Presence.
    Hypothesis W : WellBehavedZero R.
    Hypothesis Hbz : bz <> zero R.
    Hypothesis Hdec : forall g, decode g = zero R -> g = 0.

    Lemma z_add p q : p ⊕ q = zero R -> p = zero R /\ q = zero R.
    Proof. apply (wbz_add _ W). Qed.

    Lemma z_mul p q : p ⊙ q = zero R -> p = zero R \/ q = zero R.
    Proof. apply (wbz_mul _ W). Qed.

    (** A charge at [bz] is [0] only on an unused variable. *)
    Lemma z_charge p q : p ⊕ bz ⊙ q = zero R -> p = zero R /\ q = zero R.
    Proof.
      intros E. apply z_add in E as [E1 E2]. split; [exact E1|].
      apply z_mul in E2 as [E2|E2]; [contradiction|exact E2].
    Qed.

    Lemma z_bz q : bz ⊙ q = zero R -> q = zero R.
    Proof. intros E. apply z_mul in E as [E|E]; [contradiction|exact E]. Qed.

    (** An argument at a nonzero code is charged a nonzero grade. *)
    Lemma z_arg g p : g <> 0 -> decode g ⊙ p = zero R -> p = zero R.
    Proof. intros Hg E. apply z_mul in E as [E|E]; [exfalso; exact (Hg (Hdec _ E))|exact E]. Qed.

    Lemma z_le p q : p ≼ q -> p = zero R -> q = zero R.
    Proof. intros H ->. apply (wbz_le _ W), H. Qed.

    Ltac zsplit :=
      repeat match goal with
      | H : add R _ _ = zero R |- _ =>
          let A := fresh "Z" in let B := fresh "Z" in apply z_add in H as [A B]
      | H : mul R bz _ = zero R |- _ => apply z_bz in H
      | H : meet R _ _ = zero R |- _ =>
          let A := fresh "Z" in let B := fresh "Z" in apply (wbz_meet _ W) in H as [A B]
      | H : nr R _ _ _ _ _ = zero R |- _ =>
          let A := fresh "Z" in let B := fresh "Z" in let C := fresh "Z" in
          apply (wbz_nr _ W) in H as (A & B & C)
      | H : mul R (decode ?g) _ = zero R, Hg : ?g <> 0 |- _ => apply (z_arg _ _ Hg) in H
      | H : mul R (decode ?r) _ = zero R, Hr : inE R (decode ?r) = false |- _ =>
          apply z_mul in H as [H|H]; [rewrite H, inE_zero in Hr; discriminate Hr|]
      end.

    (** Close a case with the induction hypothesis of the subterm that holds the
        occurrence. *)
    Ltac fin :=
      match goal with
      | Hy : False |- _ => contradiction
      | IH : forall x, rfv x ?t -> _, Hy : rfv ?k ?t |- False =>
          apply (IH k Hy); cbn [scons]; assumption
      end.

    Theorem subject_presence γ t : usageL γ t -> forall x, rfv x t -> γ x <> zero R.
    Proof.
      induction 1; intros k0 Hy Hz; cbn [rfv] in Hy;
        try solve [ try unfold vadd, vmul, vmeet, vnr, vtl in Hz; cbv beta in Hz; zsplit;
          repeat match goal with Hy : _ \/ _ |- _ => destruct Hy as [Hy|Hy] end;
          repeat match goal with Hy : _ <> 0 /\ _ |- _ => let Hg := fresh "Hg" in destruct Hy as [Hg Hy] end;
          zsplit; fin ].
      - (* var *) subst k0. unfold unitv in Hz. rewrite Nat.eqb_refl in Hz. exact (wbz_one R Hz).
      - (* sub *) exact (IHusageL k0 Hy (z_le _ _ (H0 k0) Hz)).
      - (* listelim *) unfold vadd, vmul, vtl in Hz. apply z_charge in Hz as [Z1 Z2].
        apply z_add in Z1 as [Z1 Z1']. apply z_add in Z2 as [Z2 Z2'].
        destruct H5 as [Hc1 Hc2]. destruct H4 as [Hx1 _].
        destruct Hy as [Hy|[Hy|[Hy|[Hy|Hy]]]].
        + exact (IHusageL1 _ Hy Z2).
        + exact (IHusageL2 _ Hy Z2').
        + exact (IHusageL3 _ Hy (z_le _ _ (Hc1 k0) Z1')).
        + apply (IHusageL4 _ Hy). pose proof (z_le _ _ (Hc2 k0) Z1') as K.
          unfold vadd, vmul in K. rewrite Z1', mul_0_r, madd_0_r in K. exact K.
        + apply z_mul in Z1 as [Z1|Z1]; [|exact (IHusageL5 _ Hy Z1)].
          apply (wbz_one R). exact (z_le _ _ Hx1 Z1).
    Qed.

    Corollary zero_not_rfv γ t x : usageL γ t -> γ x = zero R -> ~ rfv x t.
    Proof. intros H Hz Hx. exact (subject_presence γ t H x Hx Hz). Qed.
  End Presence.
End UsageL.

Arguments ul_var {R decode prA bz}.

(** * Renaming and substitution

    As for [usage] ([Usage.usage_ren], [Usage.usage_subst]); an annotation or a proof is
    charged [bz] times its usage, which renaming and substitution carry along. *)
Section Subst.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.
  Variable bz : M R.

  Local Notation usageL := (usageL R decode prA bz).
  Local Notation push := (push R).
  Local Notation tgt := (tgt R).
  Local Notation "p ⊕ q" := (add R p q) (at level 50, left associativity).
  Local Notation "p ⊙ q" := (mul R p q) (at level 40, left associativity).

  Ltac pc ι y :=
    unfold push, Usage.push, vadd, vmul, vmeet, vnr, vzero, vtl; cbn;
    destruct (ι y); cbn;
    rewrite ?add_0_l, ?mul_0_r, ?meet_idem, ?nr_zero, ?add_0_l, ?mul_0_r, ?add_0_l; try reflexivity.

  Lemma push_vtl2 ι e y : vtl (vtl (push (upInv (upInv ι)) e)) y = push ι (vtl (vtl e)) y.
  Proof. unfold vtl, Usage.push; cbn. now destruct (ι y). Qed.

  Lemma usageL_ren γ t : usageL γ t ->
    forall ρ ι, RenInv ρ ι -> usageL (push ι γ) (ren_term ρ t).
  Proof.
    induction 1; intros ρ ι Hρ; cbn [ren_term].
    - eapply usageL_eq; [apply ul_var|]. intros y. unfold Usage.push, unitv.
      destruct Hρ as [H1 H2].
      destruct (ι y) as [x'|] eqn:Ey.
      + rewrite <- (H2 _ _ Ey).
        destruct (Nat.eqb_spec x' x) as [->|Hne].
        * now rewrite Nat.eqb_refl.
        * destruct (Nat.eqb_spec (ρ x') (ρ x)) as [He|]; [|reflexivity].
          exfalso; apply Hne. pose proof (H1 x') as Hx'. rewrite He, H1 in Hx'.
          injection Hx' as ->; reflexivity.
      + destruct (Nat.eqb_spec y (ρ x)) as [->|]; [|reflexivity].
        rewrite H1 in Ey; discriminate.
    - eapply ul_sub; [apply (IHusageL ρ ι Hρ)|]. intros y; unfold Usage.push.
      destruct (ι y); [apply H0|apply le_refl].
    - eapply usageL_eq; [apply ul_sort|]. intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_prod; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_lam; [apply (IHusageL1 ρ ι Hρ)|]|].
      + eapply usageL_eq; [apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))|]. intros y; now rewrite push_up.
      + intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_app; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_nat|]. intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_zero|]. intros z0; pc ι z0.
    - now apply ul_succ, (IHusageL ρ ι Hρ).
    - eapply usageL_eq; [apply ul_natelim; [apply (IHusageL1 _ _ (RenInv_up _ _ Hρ))|apply (IHusageL2 ρ ι Hρ)
        |apply (IHusageL3 ρ ι Hρ)|apply (IHusageL4 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_empty|]. intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_emptyelim; [apply (IHusageL1 _ _ (RenInv_up _ _ Hρ))|apply (IHusageL2 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_sig; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_pair; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))
        |apply (IHusageL3 ρ ι Hρ)|apply (IHusageL4 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - apply ul_fst; [assumption|apply (IHusageL ρ ι Hρ)].
    - now apply ul_snd, (IHusageL ρ ι Hρ).
    - eapply usageL_eq; [apply ul_id; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)|apply (IHusageL3 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_refl; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_idelim; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)
        |apply (IHusageL3 _ _ (RenInv_up _ _ (RenInv_up _ _ Hρ)))|apply (IHusageL4 ρ ι Hρ)
        |apply (IHusageL5 ρ ι Hρ)|apply (IHusageL6 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_sigW; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_pairW; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))
        |apply (IHusageL3 ρ ι Hρ)|apply (IHusageL4 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [eapply (ul_prodrec _ _ _ _ _ _ _ _ (push ι d));
        [assumption|assumption|apply (IHusageL1 _ _ (RenInv_up _ _ Hρ))|apply (IHusageL2 ρ ι Hρ)|]|].
      + eapply usageL_eq; [apply (IHusageL3 _ _ (RenInv_up _ _ (RenInv_up _ _ Hρ)))|].
        intros [|[|y]]; unfold Usage.push; cbn; [reflexivity|reflexivity|]. now destruct (ι y).
      + intros z0; pc ι z0.
    - now apply ul_list, (IHusageL ρ ι Hρ).
    - eapply usageL_eq; [apply ul_nil, (IHusageL ρ ι Hρ)|]. intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_cons; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)|apply (IHusageL3 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [eapply (ul_listelim _ _ _ _ _ _ _ _ _ _ _ _ (push ι c));
        [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))|apply (IHusageL3 ρ ι Hρ)
        |apply (IHusageL4 ρ ι Hρ)|apply (IHusageL5 ρ ι Hρ)|exact H4|]|].
      + destruct H5 as [Hc1 Hc2]; split; intros z; unfold Usage.push, vadd, vmul.
        * destruct (ι z); [apply Hc1|apply le_refl].
        * destruct (ι z); [apply Hc2|]. rewrite mul_0_r, add_0_l. apply le_refl.
      + intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_prop|]. intros z0; pc ι z0.
    - now apply ul_prf, (IHusageL ρ ι Hρ).
    - eapply usageL_eq; [apply ul_pall; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_plam; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 _ _ (RenInv_up _ _ Hρ))]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_papp; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)]|].
      intros z0; pc ι z0.
    - eapply usageL_eq; [apply ul_pabsurd; [apply (IHusageL1 ρ ι Hρ)|apply (IHusageL2 ρ ι Hρ)]|].
      intros z0; pc ι z0.
  Qed.

  Lemma usageL_shift k δ a : usageL δ a -> usageL (shv R k δ) (ren_term (fun i => k + i) a).
  Proof.
    intros H.
    eapply usageL_eq; [eapply (usageL_ren _ _ H _ (fun y => if Nat.ltb y k then None else Some (y - k)))|].
    - split.
      + intros x; cbv beta. destruct (Nat.ltb_spec (k + x) k); [lia|]. f_equal; lia.
      + intros y x; cbv beta. destruct (Nat.ltb_spec y k); [discriminate|]. intros [= <-]; lia.
    - intros y; unfold shv, Usage.push; cbv beta. now destruct (Nat.ltb y k).
  Qed.

  Lemma usageL_wk1 δ a : usageL δ a -> usageL (scons (zero R) δ) (ren_term S a).
  Proof.
    intros H. eapply usageL_eq; [eapply (usageL_shift 1); exact H|].
    intros [|y]; unfold shv; cbn; [reflexivity|]. now rewrite Nat.sub_0_r.
  Qed.

  Lemma tgt_vtl2 k e d y : vtl (vtl (tgt (S (S k)) e d)) y = tgt k (vtl (vtl e)) d y.
  Proof. unfold vtl at 1. rewrite (tgt_vtl R (S k) e d (S y)). apply tgt_vtl. Qed.

  Lemma tgt_add' k g g' d y : tgt k (vadd g g') d y = tgt k g d y ⊕ tgt k g' d y.
  Proof. apply tgt_add. Qed.
  Lemma tgt_mul' k p g d y : tgt k (vmul p g) d y = p ⊙ tgt k g d y.
  Proof. apply tgt_mul. Qed.
  Lemma tgt_vtl' k e d y : tgt k (vtl e) d y = tgt (S k) e d (S y).
  Proof. symmetry. apply (tgt_vtl R k e d y). Qed.

  Ltac tc := intros ?y; repeat progress (rewrite ?tgt_add', ?tgt_mul', ?tgt_vtl');
    unfold vadd, vmul, vtl; try reflexivity.

  Lemma usageL_subst γ t : usageL γ t ->
    forall k a δ, usageL δ a -> usageL (tgt k γ δ) (subst_term (sk k a) t).
  Proof.
    induction 1; intros kk aa dd Ha; cbn [subst_term];
      rewrite ?(ext_term _ _ (up2_sk kk aa)), ?(ext_term _ _ (up_sk kk aa)).
    - (* variable *)
      unfold sk. destruct (Nat.compare_spec x kk) as [->|Hlt|Hgt].
      + eapply usageL_eq; [apply (usageL_shift kk dd aa Ha)|].
        intros y; unfold tgt, Usage.tgt, rmv, unitv; rewrite Nat.eqb_refl, mul_1_l.
        destruct (Nat.ltb_spec y kk); destruct (Nat.eqb_spec y kk), (Nat.eqb_spec (S y) kk);
          try lia; now rewrite add_0_l.
      + eapply usageL_eq; [apply ul_var|].
        intros y; unfold tgt, Usage.tgt, rmv, unitv.
        destruct (Nat.eqb_spec kk x); [lia|]. rewrite mul_0_l, madd_0_r.
        destruct (Nat.ltb_spec y kk); [reflexivity|].
        destruct (Nat.eqb_spec y x), (Nat.eqb_spec (S y) x); try lia; reflexivity.
      + eapply usageL_eq; [apply ul_var|].
        intros y; unfold tgt, Usage.tgt, rmv, unitv.
        destruct (Nat.eqb_spec kk x); [lia|]. rewrite mul_0_l, madd_0_r.
        destruct (Nat.ltb_spec y kk).
        * destruct (Nat.eqb_spec y x), (Nat.eqb_spec y (Nat.pred x)); try lia; reflexivity.
        * destruct (Nat.eqb_spec (S y) x), (Nat.eqb_spec y (Nat.pred x)); try lia; reflexivity.
    - eapply ul_sub; [apply (IHusageL kk aa dd Ha)|]. now apply tgt_mono.
    - eapply usageL_eq; [apply ul_sort|]. intros y; apply tgt_zero.
    - eapply usageL_eq; [apply ul_prod; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_lam; [apply (IHusageL1 kk aa dd Ha)|]|].
      + eapply usageL_eq; [apply (IHusageL2 (S kk) aa dd Ha)|]. intros y; now rewrite tgt_scons.
      + tc.
    - eapply usageL_eq; [apply ul_app; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_nat|]. intros y; apply tgt_zero.
    - eapply usageL_eq; [apply ul_zero|]. intros y; apply tgt_zero.
    - now apply ul_succ, (IHusageL kk aa dd Ha).
    - eapply ul_sub; [apply ul_natelim; [apply (IHusageL1 (S kk) aa dd Ha)|apply (IHusageL2 kk aa dd Ha)
        |apply (IHusageL3 kk aa dd Ha)|apply (IHusageL4 kk aa dd Ha)]|].
      intros y. rewrite tgt_add'. eapply le_trans; [apply add_mono; [apply tgt_nr|apply le_refl]|].
      rewrite tgt_mul', tgt_vtl'. unfold vadd, vmul, vtl. apply le_refl.
    - eapply usageL_eq; [apply ul_empty|]. intros y; apply tgt_zero.
    - eapply usageL_eq; [apply ul_emptyelim; [apply (IHusageL1 (S kk) aa dd Ha)|apply (IHusageL2 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_sig; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)]|]. tc.
    - eapply ul_sub; [apply ul_pair; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)
        |apply (IHusageL3 kk aa dd Ha)|apply (IHusageL4 kk aa dd Ha)]|].
      intros y. rewrite tgt_add'. eapply le_trans; [apply add_mono; [apply tgt_meet|apply le_refl]|].
      unfold vmeet. repeat progress (rewrite ?tgt_add', ?tgt_mul', ?tgt_vtl'). unfold vadd, vmul, vtl.
      apply le_refl.
    - apply ul_fst; [assumption|apply (IHusageL kk aa dd Ha)].
    - now apply ul_snd, (IHusageL kk aa dd Ha).
    - eapply usageL_eq; [apply ul_id; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)
        |apply (IHusageL3 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_refl; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_idelim; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)
        |apply (IHusageL3 (S (S kk)) aa dd Ha)|apply (IHusageL4 kk aa dd Ha)
        |apply (IHusageL5 kk aa dd Ha)|apply (IHusageL6 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_sigW; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_pairW; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)
        |apply (IHusageL3 kk aa dd Ha)|apply (IHusageL4 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [eapply (ul_prodrec _ _ _ _ _ _ _ _ (tgt kk d dd));
        [assumption|assumption|apply (IHusageL1 (S kk) aa dd Ha)|apply (IHusageL2 kk aa dd Ha)|]|].
      + eapply usageL_eq; [apply (IHusageL3 (S (S kk)) aa dd Ha)|].
        intros y. rewrite tgt_scons. destruct y as [|y]; cbn; [reflexivity|]. now rewrite tgt_scons.
      + tc.
    - now apply ul_list, (IHusageL kk aa dd Ha).
    - eapply usageL_eq; [apply ul_nil, (IHusageL kk aa dd Ha)|]. tc.
    - eapply usageL_eq; [apply ul_cons; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)
        |apply (IHusageL3 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [eapply (ul_listelim _ _ _ _ _ _ _ _ _ _ _ _ (tgt kk c dd));
        [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)|apply (IHusageL3 kk aa dd Ha)
        |apply (IHusageL4 kk aa dd Ha)|apply (IHusageL5 kk aa dd Ha)|exact H4|]|].
      + destruct H5 as [Hc1 Hc2]; split.
        * now apply tgt_mono.
        * intros z. eapply le_trans; [apply (tgt_mono _ _ _ _ _ Hc2)|].
          rewrite tgt_add'. unfold vadd. rewrite tgt_mul'. apply le_refl.
      + tc.
    - eapply usageL_eq; [apply ul_prop|]. intros y; apply tgt_zero.
    - now apply ul_prf, (IHusageL kk aa dd Ha).
    - eapply usageL_eq; [apply ul_pall; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_plam; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 (S kk) aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_papp; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)]|]. tc.
    - eapply usageL_eq; [apply ul_pabsurd; [apply (IHusageL1 kk aa dd Ha)|apply (IHusageL2 kk aa dd Ha)]|]. tc.
  Qed.

  (** The case used by β: [t[a..]] for [t] of usage [p, γ] and [a] of usage [δ]. *)
  Lemma usageL_subst1 p γ δ t a :
    usageL (scons p γ) t -> usageL δ a -> usageL (vadd γ (vmul p δ)) (subst_term (scons a tRel) t).
  Proof.
    intros Ht Ha. erewrite ext_term; [|apply sk0].
    eapply usageL_eq; [apply (usageL_subst _ _ Ht 0 a δ Ha)|].
    intros y; unfold tgt, Usage.tgt, rmv, shv, vadd, vmul; cbn. now rewrite Nat.sub_0_r.
  Qed.

  (** The case used by the β rule of [prodrec]: [u[b .: a..]] for [u] of usage
      [q, p, γ]. *)
  Lemma usageL_subst2 p q γ δa δb u a b :
    usageL (scons q (scons p γ)) u -> usageL δa a -> usageL δb b ->
    usageL (vadd (vadd γ (vmul p δa)) (vmul q δb)) (subst_term (scons b (scons a tRel)) u).
  Proof.
    intros Hu Ha Hb.
    pose proof (usageL_subst _ _ (usageL_subst _ _ Hu 1 a δa Ha) 0 b δb Hb) as H.
    rewrite (compSubstSubst_term _ _ (scons b (scons a tRel))) in H.
    2:{ intros [|[|x]]; cbn; unfold funcomp, sk; cbn; [apply rinstId'_term| |reflexivity].
        rewrite renSubst_term. apply idSubst_term. intros y; reflexivity. }
    eapply usageL_eq; [exact H|].
    intros y; unfold tgt, Usage.tgt, rmv, shv, vadd, vmul; cbn.
    now rewrite !Nat.sub_0_r, mul_0_r, madd_0_r.
  Qed.
End Subst.

(** * The hypotheses of presence are needed

    Each lemma takes a modality and a code table that satisfy every other hypothesis
    and builds a [usageL] derivation with a relevant occurrence of a variable of grade [0].
    The terms are typable (with [x : U] at index [0]): [(λ^g (Y:U). 0) ·g x : ℕ],
    [f ·0 x : B] for [f : Π0 U B], and [nil x : List x]. *)
Section Needed.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.
  Variable bz : M R.

  (** A nonzero code [g] with [decode g = 0]: the argument of [·g] is relevant but
      charged [0] (counterexample (c) of the map). *)
  Lemma presence_needs_decode g : g <> 0 -> decode g = zero R ->
    exists γ t, usageL R decode prA bz γ t /\ rfv 0 t /\ γ 0 = zero R.
  Proof.
    intros Hg Hd. exists (vadd vzero (vmul (decode g) (unitv 0))), (tApp g (tLambda g (tSort set) tZero) (tRel 0)).
    split; [|split].
    - apply ul_app; [|apply ul_var].
      eapply usageL_eq; [apply (ul_lam R decode prA bz g vzero vzero); [apply ul_sort|]|].
      + eapply usageL_eq; [apply ul_zero|]. intros [|y]; cbn; [exact Hd|reflexivity].
      + intros y. unfold vadd, vmul, vzero. now rewrite mul_0_r, add_0_l.
    - cbn. right. split; [exact Hg|reflexivity].
    - unfold vadd, vmul, vzero. rewrite Hd, mul_0_l. apply add_0_l.
  Qed.

  (** An argument at code [0], when [decode 0 = 0]: [x] occurs in [f ·0 x] with grade
      [0], so presence holds of the relevant occurrences only (counterexample (d)). *)
  Lemma presence_needs_rfv : decode 0 = zero R ->
    usageL R decode prA bz (vadd (unitv 1) (vmul (decode 0) (unitv 0))) (tApp 0 (tRel 1) (tRel 0)) /\
    vadd (unitv 1) (vmul (decode 0) (unitv 0)) 0 = zero R /\ ~ rfv 0 (tApp 0 (tRel 1) (tRel 0)).
  Proof.
    intros Hd. split; [|split].
    - apply ul_app; apply ul_var.
    - unfold vadd, vmul, unitv; cbn. rewrite Hd, mul_0_l. apply add_0_l.
    - cbn. intros [H|[H _]]; [discriminate H|exact (H eq_refl)].
  Qed.

  (** [bz = 0]: the annotation of [nil x] is relevant but charged [0]. *)
  Lemma presence_needs_bz : bz = zero R ->
    exists γ t, usageL R decode prA bz γ t /\ rfv 0 t /\ γ 0 = zero R.
  Proof.
    intros Hb. exists (vmul bz (unitv 0)), (tNil (tRel 0)). split; [|split].
    - apply ul_nil, ul_var.
    - reflexivity.
    - unfold vmul. rewrite Hb. apply mul_0_l.
  Qed.
End Needed.

(** * The interval grades *)
Lemma rho_wbz : WellBehavedZero Rho_mod.
Proof.
  constructor.
  - exact rho_add_zero.
  - exact rho_mul_zero.
  - exact rho_zero_le.
  - exact rho_nr_zero.
Qed.

(** With the code table [rdecode] and [bz := ε]: [usageL] implies [usage] (so erasure and
    counting apply), and a variable of grade [0] has no relevant occurrence. *)
Theorem rho_usageL_usage prA γ t :
  usageL Rho_mod rdecode prA reps γ t -> usage Rho_mod rdecode prA γ t.
Proof. apply usageL_usage, reps_mul_le_zero. Qed.

Theorem rho_presence prA γ t x :
  usageL Rho_mod rdecode prA reps γ t -> rfv x t -> γ x <> None.
Proof.
  intros H Hx. refine (subject_presence Rho_mod rdecode prA reps rho_wbz reps_nz _ γ t H x Hx).
  intros g Hg. apply rdecode_zero_iff, Hg.
Qed.

(** ** Separation: [ε] and [0] differ on a type annotation

    [λ(A :ε U). λ(x :1 A). x] (codes [1 = ε], [2 = 1]) has an L usage; with [A :0] it has
    a usage in the sense of [Usage.v] but no L usage, for any vector: [A] occurs in the
    annotation of [x].  So [usageL] charges type positions. *)
Definition sep_body : term := tLambda 2 (tRel 0) (tRel 0).

Lemma sep_accept_eps prA :
  usageL Rho_mod rdecode prA reps vzero (tLambda 1 (tSort set) sep_body).
Proof.
  eapply usageL_eq; [apply (ul_lam Rho_mod rdecode prA reps 1 vzero vzero); [apply ul_sort|]|].
  - unfold sep_body. eapply usageL_eq;
      [apply (ul_lam Rho_mod rdecode prA reps 2 (unitv 0) vzero); [apply ul_var|]|].
    + eapply usageL_eq; [apply ul_var|]. intros [|y]; reflexivity.
    + intros [|y]; [|reflexivity]. cbn. f_equal. apply IntRT.I_ext; reflexivity.
  - intros y. reflexivity.
Qed.

Lemma sep_reject_zero prA γ : ~ usageL Rho_mod rdecode prA reps γ (tLambda 0 (tSort set) sep_body).
Proof.
  intros H. destruct (genL_lam _ _ _ _ _ _ _ _ H) as (g & c & _ & _ & Hb).
  exact (rho_presence prA _ _ 0 Hb (or_introl eq_refl) eq_refl).
Qed.

Lemma sep_old_zero prA : usage Rho_mod rdecode prA vzero (tLambda 0 (tSort set) sep_body).
Proof.
  apply u_lam. unfold sep_body. apply u_lam.
  eapply usage_eq; [apply u_var|]. intros [|[|y]]; reflexivity.
Qed.

Print Assumptions subject_presence.
Print Assumptions rho_presence.
Print Assumptions rho_usageL_usage.
Print Assumptions sep_reject_zero.
