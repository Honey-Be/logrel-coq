(** * LogRel.Graded.Usage: the usage judgment [γ ▸ t] (graded fork, stage R3).

    The usage judgment is defined on raw terms, separately from typing, as in
    Abel–Danielsson–Eriksson's graded type theory (G4).  Grades in the syntax are
    codes ([grade := nat]); a modality [R] (see [Modality]) interprets them through
    [decode : grade -> M R].  A usage vector [γ : nat -> M R] gives the grade of
    every de Bruijn variable.

    Rules:
    - constants ([U], [ℕ], [0], [Empty], [refl]) have usage 0;
    - type formers add the usages of their parts (the bound variable is dropped);
    - [λ^p] binds a variable of grade [p]; [t ·^p u] has usage [γ + p·δ];
    - [natrec^{p,r}] uses [nr p r] on the usages of the zero case, the step
      function and the scrutinee;
    - strong pairs use a meet ([p·γ ∧ δ], as in G4's [prodˢ]), since a strong pair
      is used through one projection; [fst^p] needs [p ≤ 1];
    - weak pairs ([pairʷ^p], stage R2) add the usages: [p·γ + δ], since [prodrec] uses
      both components at once;
    - [prodrec^r_p C n u]: [u] binds the first component at grade [r·p] and the second
      at [r], and the scrutinee is charged [r] times ([r·γ + δ]).  As in the earlier
      development (and G4 without erased matches), [r] must lie outside E, and [r] must
      be allowed ([prA], G4's [Prodrec-allowed]);
    - lists (stage I4): [List A] has the usage of [A], [nil] usage 0, [cons a l] the sum
      of the usages of [a] and [l] (the element annotations are not counted);
    - [listrec^{p,q,r} P n c l] (the step [c] takes the head at [p], the tail at [q] and
      the induction hypothesis at [r]) has usage [x·e + χ], where [e] is the usage of the
      scrutinee and [χ], [x] solve the inequalities of [NrGen.v] for the signature
      [nil | cons] ([k = 0 :: [1]]): [χ ≤ γ_nil], [χ ≤ γ_cons + r·χ], [x ≤ 1], [x ≤ p],
      [x ≤ q + r·x].  The rule takes any solution; the greatest one (an operator of
      [NrGen.v]) is the most precise, and subsumption reaches every other;
    - stage J (impredicative [Prop]): [Prop] has usage 0, [Prf P] the usage of [P],
      [∀x:A. B] the usages of [A] and [B] (as [Π]); proofs ([λ] and application of proofs)
      and [absurd A e] (the elimination of a proof [e] of [⊥]) have usage 0, so [e] is
      never charged.  Erasure soundness for an open term that contains [absurd] then needs
      a consistent context ([ErasureFund.erasure_sound_open], and
      [erasure_open_needs_consistency] for the counterexample), as in G4 when [emptyrec] at
      grade 0 is allowed; a term without [absurd] needs nothing;
    - type annotations ([λ]'s domain, [pair]'s types, motives) are not counted;
    - subsumption: a usage may be replaced by a smaller one.

    Main results here: generation lemmas, renaming ([usage_ren], [usage_wk1]) and
    single substitution ([usage_subst1]). *)
From Stdlib Require Import Arith Lia.
From LogRel.AutoSubst Require Import core unscoped Ast.
From LogRel.Syntax Require Import BasicAst.
From LogRel.Graded Require Import Modality.

Section Vectors.
  Variable R : Modality.

  Local Notation M := (M R).
  Local Notation "p ⊕ q" := (add R p q) (at level 50, left associativity).
  Local Notation "p ⊙ q" := (mul R p q) (at level 40, left associativity).
  Local Notation "p ⊓ q" := (meet R p q) (at level 40, left associativity).
  Local Notation "p ≼ q" := (Modality.le R p q) (at level 70).

  Definition uvec := nat -> M.
  Definition vzero : uvec := fun _ => zero R.
  Definition unitv (x : nat) : uvec := fun y => if Nat.eqb y x then one R else zero R.
  Definition vadd (g d : uvec) : uvec := fun x => g x ⊕ d x.
  Definition vmul (p : M) (g : uvec) : uvec := fun x => p ⊙ g x.
  Definition vmeet (g d : uvec) : uvec := fun x => g x ⊓ d x.
  Definition vnr (p r : M) (g d e : uvec) : uvec := fun x => nr R p r (g x) (d x) (e x).
  Definition vtl (g : uvec) : uvec := fun x => g (S x).
  Definition vle (g d : uvec) : Prop := forall x, g x ≼ d x.

  Lemma vle_refl g : vle g g.
  Proof. intros x; apply le_refl. Qed.

  Lemma vle_trans g d e : vle g d -> vle d e -> vle g e.
  Proof. intros H1 H2 x; eapply le_trans; eauto. Qed.

  Lemma madd_0_r p : p ⊕ zero R = p.
  Proof. now rewrite add_comm, add_0_l. Qed.

  (** [nr p r 0 0 0 = 0] follows from the laws: [nr_base] gives [≤ 0], and
      [nr_subdistr] with [q = 0] gives [0 ≤]. *)
  Lemma nr_zero p r : nr R p r (zero R) (zero R) (zero R) = zero R.
  Proof.
    apply le_antisym.
    - unfold Modality.le. apply nr_base. now rewrite meet_idem.
    - pose proof (nr_subdistr R p r (zero R) (zero R) (zero R) (zero R)) as H.
      rewrite !mul_0_r in H. exact H.
  Qed.

  Lemma meet_mono p q p' q' : p ≼ q -> p' ≼ q' -> p ⊓ p' ≼ q ⊓ q'.
  Proof.
    intros H H'. apply meet_glb.
    - eapply le_trans; [apply meet_le_l|exact H].
    - eapply le_trans; [apply meet_le_r|exact H'].
  Qed.

  Lemma nr_mono_le p r z s n z' s' n' :
    z ≼ z' -> s ≼ s' -> n ≼ n' -> nr R p r z s n ≼ nr R p r z' s' n'.
  Proof. intros; now apply nr_mono. Qed.

End Vectors.

Arguments vzero {R}.
Arguments unitv {R}.
Arguments vadd {R}.
Arguments vmul {R}.
Arguments vmeet {R}.
Arguments vnr {R}.
Arguments vtl {R}.
Arguments vle {R}.

Section Usage.
  Variable R : Modality.
  Variable decode : grade -> M R.
  (** Which grades [prodrec] may carry (G4's [Prodrec-allowed]).  Erasure allows any;
      the counting theorem needs [PRgood] for the allowed ones ([CountFund.v]). *)
  Variable prA : grade -> Prop.

  Local Notation M := (M R).
  Local Notation uvec := (uvec R).
  Local Notation "p ⊕ q" := (add R p q) (at level 50, left associativity).
  Local Notation "p ⊙ q" := (mul R p q) (at level 40, left associativity).
  Local Notation "p ⊓ q" := (meet R p q) (at level 40, left associativity).
  Local Notation "p ≼ q" := (Modality.le R p q) (at level 70).

  (** The side conditions of [listrec] (see the header). *)
  Definition LXSol (gp gq gr : grade) (x : M) : Prop :=
    x ≼ one R /\ x ≼ decode gp /\ x ≼ decode gq ⊕ decode gr ⊙ x.
  Definition LChiSol (gr : grade) (g d c : uvec) : Prop :=
    vle c g /\ vle c (vadd d (vmul (decode gr) c)).

  Inductive usage : uvec -> term -> Prop :=
  | u_var x : usage (unitv x) (tRel x)
  | u_sub g d t : usage g t -> vle d g -> usage d t
  | u_sort s : usage vzero (tSort s)
  | u_prod gr d e A B : usage d A -> usage e B -> usage (vadd d (vtl e)) (tProd gr A B)
  | u_lam gr g A t : usage (scons (decode gr) g) t -> usage g (tLambda gr A t)
  | u_app gr g d t u : usage g t -> usage d u ->
      usage (vadd g (vmul (decode gr) d)) (tApp gr t u)
  | u_nat : usage vzero tNat
  | u_zero : usage vzero tZero
  | u_succ g t : usage g t -> usage g (tSucc t)
  | u_natelim gp gq g d e P hz hs n : usage g hz -> usage d hs -> usage e n ->
      usage (vnr (decode gp) (decode gq) g d e) (tNatElim gp gq P hz hs n)
  | u_empty : usage vzero tEmpty
  | u_emptyelim g P e : usage g e -> usage g (tEmptyElim P e)
  | u_sig gr d e A B : usage d A -> usage e B -> usage (vadd d (vtl e)) (tSig gr A B)
  | u_pair gr g d A B a b : usage g a -> usage d b ->
      usage (vmeet (vmul (decode gr) g) d) (tPair gr A B a b)
  | u_fst gr g t : decode gr ≼ one R -> usage g t -> usage g (tFst gr t)
  | u_snd gr g t : usage g t -> usage g (tSnd gr t)
  | u_id c d e A x y : usage c A -> usage d x -> usage e y ->
      usage (vadd c (vadd d e)) (tId A x y)
  | u_refl A x : usage vzero (tRefl A x)
  | u_idelim g d A x P hr y e : usage g hr -> usage d e ->
      usage (vadd d g) (tIdElim A x P hr y e)
  | u_sigW gr d e A B : usage d A -> usage e B -> usage (vadd d (vtl e)) (tSigW gr A B)
  | u_pairW gr g d A B a b : usage g a -> usage d b ->
      usage (vadd (vmul (decode gr) g) d) (tPairW gr A B a b)
  | u_prodrec r gr g d C n u : prA r -> inE R (decode r) = false -> usage g n ->
      usage (scons (decode r) (scons (decode r ⊙ decode gr) d)) u ->
      usage (vadd (vmul (decode r) g) d) (tProdRec r gr C n u)
  | u_list c A : usage c A -> usage c (tList A)
  | u_nil A : usage vzero (tNil A)
  | u_cons g d A hd tl : usage g hd -> usage d tl -> usage (vadd g d) (tCons A hd tl)
  | u_listelim gp gq gr g d e c x A P hn hc l :
      usage g hn -> usage d hc -> usage e l -> LXSol gp gq gr x -> LChiSol gr g d c ->
      usage (vadd (vmul x e) c) (tListElim gp gq gr A P hn hc l)
  (** Stage J: [Prop] is a constant; [Prf P] and [∀x:A. B] are formers (as [List] and
      [Π]); proofs, and the absurd elimination of a proof of [⊥], have usage 0. *)
  | u_prop : usage vzero tProp
  | u_prf c P : usage c P -> usage c (tPrf P)
  | u_pall d e A B : usage d A -> usage e B -> usage (vadd d (vtl e)) (tPall A B)
  | u_plam A t : usage vzero (tPlam A t)
  | u_papp f a : usage vzero (tPapp f a)
  | u_pabsurd A e : usage vzero (tPAbsurd A e).

  Lemma usage_eq g d t : usage g t -> (forall x, d x = g x) -> usage d t.
  Proof. intros H E. eapply u_sub; [exact H|]. intros x; rewrite E; apply le_refl. Qed.

  (** ** Generation lemmas *)

  Lemma gen_var γ x : usage γ (tRel x) -> vle γ (unitv x).
  Proof.
    intros H; remember (tRel x) as T eqn:E; induction H; inversion E; subst.
    - apply vle_refl.
    - eapply vle_trans; eauto.
  Qed.

  Lemma gen_zero γ : usage γ tZero -> vle γ vzero.
  Proof.
    intros H; remember tZero as T eqn:E; induction H; inversion E; subst.
    - eapply vle_trans; eauto.
    - apply vle_refl.
  Qed.

  Lemma gen_refl γ A x : usage γ (tRefl A x) -> vle γ vzero.
  Proof.
    intros H; remember (tRefl A x) as T eqn:E; induction H; inversion E; subst.
    - eapply vle_trans; eauto.
    - apply vle_refl.
  Qed.

  Lemma gen_lam γ gr A t : usage γ (tLambda gr A t) ->
    exists g, vle γ g /\ usage (scons (decode gr) g) t.
  Proof.
    intros H; remember (tLambda gr A t) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & ? & ?). exists g'; split; eauto using vle_trans.
    - exists g; split; [apply vle_refl|assumption].
  Qed.

  Lemma gen_app γ gr t u : usage γ (tApp gr t u) ->
    exists g d, vle γ (vadd g (vmul (decode gr) d)) /\ usage g t /\ usage d u.
  Proof.
    intros H; remember (tApp gr t u) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & ? & ? & ?).
      exists g', d'; split; eauto using vle_trans.
    - exists g, d; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_succ γ t : usage γ (tSucc t) -> usage γ t.
  Proof.
    intros H; remember (tSucc t) as T eqn:E; induction H; inversion E; subst.
    - eapply u_sub; eauto.
    - assumption.
  Qed.

  Lemma gen_natelim γ gp gq P hz hs n : usage γ (tNatElim gp gq P hz hs n) ->
    exists g d e, vle γ (vnr (decode gp) (decode gq) g d e) /\
      usage g hz /\ usage d hs /\ usage e n.
  Proof.
    intros H; remember (tNatElim gp gq P hz hs n) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & e' & ? & ? & ? & ?).
      exists g', d', e'; split; eauto using vle_trans.
    - exists g, d, e; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_emptyelim γ P e : usage γ (tEmptyElim P e) -> usage γ e.
  Proof.
    intros H; remember (tEmptyElim P e) as T eqn:E; induction H; inversion E; subst.
    - eapply u_sub; eauto.
    - assumption.
  Qed.

  Lemma gen_pair γ gr A B a b : usage γ (tPair gr A B a b) ->
    exists g d, vle γ (vmeet (vmul (decode gr) g) d) /\ usage g a /\ usage d b.
  Proof.
    intros H; remember (tPair gr A B a b) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & ? & ? & ?).
      exists g', d'; split; eauto using vle_trans.
    - exists g, d; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_fst γ gr t : usage γ (tFst gr t) -> decode gr ≼ one R /\ usage γ t.
  Proof.
    intros H; remember (tFst gr t) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl). split; [assumption|]. eapply u_sub; eauto.
    - auto.
  Qed.

  Lemma gen_snd γ gr t : usage γ (tSnd gr t) -> usage γ t.
  Proof.
    intros H; remember (tSnd gr t) as T eqn:E; induction H; inversion E; subst.
    - eapply u_sub; eauto.
    - assumption.
  Qed.

  Lemma gen_idelim γ A x P hr y e : usage γ (tIdElim A x P hr y e) ->
    exists g d, vle γ (vadd d g) /\ usage g hr /\ usage d e.
  Proof.
    intros H; remember (tIdElim A x P hr y e) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & ? & ? & ?).
      exists g', d'; split; eauto using vle_trans.
    - exists g, d; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_pairW γ gr A B a b : usage γ (tPairW gr A B a b) ->
    exists g d, vle γ (vadd (vmul (decode gr) g) d) /\ usage g a /\ usage d b.
  Proof.
    intros H; remember (tPairW gr A B a b) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & ? & ? & ?).
      exists g', d'; split; eauto using vle_trans.
    - exists g, d; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_prodrec γ r gr C n u : usage γ (tProdRec r gr C n u) ->
    exists g d, vle γ (vadd (vmul (decode r) g) d) /\ prA r /\ inE R (decode r) = false /\
      usage g n /\ usage (scons (decode r) (scons (decode r ⊙ decode gr) d)) u.
  Proof.
    intros H; remember (tProdRec r gr C n u) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & ? & ? & ? & ? & ?).
      exists g', d'; split; eauto using vle_trans.
    - exists g, d; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_nil γ A : usage γ (tNil A) -> vle γ vzero.
  Proof.
    intros H; remember (tNil A) as T eqn:E; induction H; inversion E; subst.
    - eapply vle_trans; eauto.
    - apply vle_refl.
  Qed.

  Lemma gen_cons γ A hd tl : usage γ (tCons A hd tl) ->
    exists g d, vle γ (vadd g d) /\ usage g hd /\ usage d tl.
  Proof.
    intros H; remember (tCons A hd tl) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & ? & ? & ?).
      exists g', d'; split; eauto using vle_trans.
    - exists g, d; split; [apply vle_refl|auto].
  Qed.

  Lemma gen_listelim γ gp gq gr A P hn hc l : usage γ (tListElim gp gq gr A P hn hc l) ->
    exists g d e c x, vle γ (vadd (vmul x e) c) /\ LXSol gp gq gr x /\ LChiSol gr g d c /\
      usage g hn /\ usage d hc /\ usage e l.
  Proof.
    intros H; remember (tListElim gp gq gr A P hn hc l) as T eqn:E; induction H; inversion E; subst.
    - destruct (IHusage eq_refl) as (g' & d' & e' & c' & x' & ? & ? & ? & ? & ? & ?).
      exists g', d', e', c', x'; split; eauto using vle_trans.
    - exists g, d, e, c, x; split; [apply vle_refl|auto].
  Qed.

  (** ** Renaming *)

  (** [ι] is a partial inverse of the renaming [ρ]: it recovers the source of every
      variable in the image of [ρ], and says [None] elsewhere. *)
  Definition RenInv (ρ : nat -> nat) (ι : nat -> option nat) : Prop :=
    (forall x, ι (ρ x) = Some x) /\ (forall y x, ι y = Some x -> ρ x = y).

  (** Usage along a renaming: a variable outside the image of [ρ] is unused. *)
  Definition push (ι : nat -> option nat) (g : uvec) : uvec :=
    fun y => match ι y with Some x => g x | None => zero R end.

  Definition upInv (ι : nat -> option nat) : nat -> option nat :=
    fun y => match y with 0 => Some 0 | S y => option_map S (ι y) end.

  Lemma RenInv_up ρ ι : RenInv ρ ι -> RenInv (upRen_term_term ρ) (upInv ι).
  Proof.
    intros [H1 H2]; split.
    - intros [|x]; cbn; [reflexivity|]. unfold funcomp. cbn. now rewrite H1.
    - intros [|y] x; cbn.
      + now intros [= <-].
      + destruct (ι y) as [x'|] eqn:Ey; cbn; [|discriminate].
        intros [= <-]. cbn. unfold funcomp. now rewrite (H2 _ _ Ey).
  Qed.

  Lemma push_up ι p g y : push (upInv ι) (scons p g) y = scons p (push ι g) y.
  Proof. destruct y as [|y]; cbn; [reflexivity|]. unfold push; cbn. now destruct (ι y). Qed.

  Lemma push_vtl ι e y : vtl (push (upInv ι) e) y = push ι (vtl e) y.
  Proof. unfold vtl, push; cbn. now destruct (ι y). Qed.

  Ltac push_case ι y :=
    unfold push, vadd, vmul, vmeet, vnr, vzero, vtl; destruct (ι y);
    rewrite ?add_0_l, ?mul_0_r, ?meet_idem, ?nr_zero, ?add_0_l; try reflexivity.

  Lemma usage_ren γ t : usage γ t ->
    forall ρ ι, RenInv ρ ι -> usage (push ι γ) (ren_term ρ t).
  Proof.
    induction 1; intros ρ ι Hρ; cbn [ren_term].
    - eapply usage_eq; [apply u_var|]. intros y. unfold push, unitv.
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
    - eapply u_sub; [apply (IHusage ρ ι Hρ)|]. intros y; unfold push.
      destruct (ι y); [apply H0|apply le_refl].
    - eapply usage_eq; [apply u_sort|]. intros y; push_case ι y.
    - eapply usage_eq; [apply u_prod; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 _ _ (RenInv_up _ _ Hρ))]|].
      intros y. unfold push, vadd, vtl; cbn.
      destruct (ι y); cbn; [reflexivity|]. now rewrite add_0_l.
    - apply u_lam. eapply usage_eq; [apply (IHusage _ _ (RenInv_up _ _ Hρ))|].
      intros y; now rewrite push_up.
    - eapply usage_eq; [apply u_app; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)]|].
      intros y; push_case ι y.
    - eapply usage_eq; [apply u_nat|]. intros y; push_case ι y.
    - eapply usage_eq; [apply u_zero|]. intros y; push_case ι y.
    - now apply u_succ, (IHusage ρ ι Hρ).
    - eapply usage_eq; [apply u_natelim; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)|apply (IHusage3 ρ ι Hρ)]|].
      intros y; push_case ι y.
    - eapply usage_eq; [apply u_empty|]. intros y; push_case ι y.
    - now apply u_emptyelim, (IHusage ρ ι Hρ).
    - eapply usage_eq; [apply u_sig; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 _ _ (RenInv_up _ _ Hρ))]|].
      intros y. unfold push, vadd, vtl; cbn.
      destruct (ι y); cbn; [reflexivity|]. now rewrite add_0_l.
    - eapply usage_eq; [apply u_pair; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)]|].
      intros y; push_case ι y.
    - apply u_fst; [assumption|apply (IHusage ρ ι Hρ)].
    - now apply u_snd, (IHusage ρ ι Hρ).
    - eapply usage_eq; [apply u_id; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)|apply (IHusage3 ρ ι Hρ)]|].
      intros z; push_case ι z.
    - eapply usage_eq; [apply u_refl|]. intros z; push_case ι z.
    - eapply usage_eq; [apply u_idelim; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)]|].
      intros z; push_case ι z.
    - eapply usage_eq; [apply u_sigW; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 _ _ (RenInv_up _ _ Hρ))]|].
      intros y. unfold push, vadd, vtl; cbn.
      destruct (ι y); cbn; [reflexivity|]. now rewrite add_0_l.
    - eapply usage_eq; [apply u_pairW; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)]|].
      intros y; push_case ι y.
    - eapply usage_eq; [eapply (u_prodrec _ _ _ (push ι d)); [assumption|assumption|apply (IHusage1 ρ ι Hρ)|]|].
      + eapply usage_eq; [apply (IHusage2 _ _ (RenInv_up _ _ (RenInv_up _ _ Hρ)))|].
        intros [|[|y]]; unfold push; cbn; [reflexivity|reflexivity|]. now destruct (ι y).
      + intros y; push_case ι y.
    - now apply u_list, (IHusage ρ ι Hρ).
    - eapply usage_eq; [apply u_nil|]. intros z; push_case ι z.
    - eapply usage_eq; [apply u_cons; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)]|].
      intros z; push_case ι z.
    - eapply usage_eq; [eapply (u_listelim _ _ _ _ _ _ (push ι c));
        [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 ρ ι Hρ)|apply (IHusage3 ρ ι Hρ)|exact H2|]|].
      + destruct H3 as [Hc1 Hc2]; split; intros z; unfold push, vadd, vmul.
        * destruct (ι z); [apply Hc1|apply le_refl].
        * destruct (ι z); [apply Hc2|]. rewrite mul_0_r, add_0_l. apply le_refl.
      + intros z; push_case ι z.
    - eapply usage_eq; [apply u_prop|]. intros z; push_case ι z.
    - now apply u_prf, (IHusage ρ ι Hρ).
    - eapply usage_eq; [apply u_pall; [apply (IHusage1 ρ ι Hρ)|apply (IHusage2 _ _ (RenInv_up _ _ Hρ))]|].
      intros y. unfold push, vadd, vtl; cbn.
      destruct (ι y); cbn; [reflexivity|]. now rewrite add_0_l.
    - eapply usage_eq; [apply u_plam|]. intros z; push_case ι z.
    - eapply usage_eq; [apply u_papp|]. intros z; push_case ι z.
    - eapply usage_eq; [apply u_pabsurd|]. intros z; push_case ι z.
  Qed.

  (** Shifting by [k]: the usage vector is shifted, the first [k] variables unused. *)
  Definition shv (k : nat) (d : uvec) : uvec :=
    fun x => if Nat.ltb x k then zero R else d (x - k).

  Lemma usage_shift k δ a : usage δ a -> usage (shv k δ) (ren_term (fun i => k + i) a).
  Proof.
    intros H.
    eapply usage_eq; [eapply (usage_ren _ _ H _ (fun y => if Nat.ltb y k then None else Some (y - k)))|].
    - split.
      + intros x; cbv beta. destruct (Nat.ltb_spec (k + x) k); [lia|]. f_equal; lia.
      + intros y x; cbv beta. destruct (Nat.ltb_spec y k); [discriminate|]. intros [= <-]; lia.
    - intros y; unfold shv, push; cbv beta. now destruct (Nat.ltb y k).
  Qed.

  Lemma usage_wk1 δ a : usage δ a -> usage (scons (zero R) δ) (ren_term S a).
  Proof.
    intros H. eapply usage_eq; [eapply (usage_shift 1); exact H|].
    intros [|y]; unfold shv; cbn; [reflexivity|]. now rewrite Nat.sub_0_r.
  Qed.

  (** ** Substitution of one variable *)

  (** Substitute [a] for the variable [k], leaving the variables below [k] alone and
      lowering those above. *)
  Definition sk (k : nat) (a : term) : nat -> term := fun x =>
    match Nat.compare x k with
    | Lt => tRel x
    | Eq => ren_term (fun i => k + i) a
    | Gt => tRel (Nat.pred x)
    end.

  Lemma up_sk k a x : up_term_term (sk k a) x = sk (S k) a x.
  Proof.
    destruct x as [|x]; cbn; [reflexivity|].
    unfold funcomp, sk; cbn.
    destruct (Nat.compare_spec x k); cbn.
    - subst. rewrite renRen_term. reflexivity.
    - reflexivity.
    - destruct x; [lia|reflexivity].
  Qed.

  Lemma up2_sk k a x : up_term_term (up_term_term (sk k a)) x = sk (S (S k)) a x.
  Proof.
    rewrite <- (up_sk (S k)). destruct x as [|x]; cbn; [reflexivity|].
    unfold funcomp. now rewrite up_sk.
  Qed.

  Lemma sk0 a x : scons a tRel x = sk 0 a x.
  Proof.
    destruct x as [|x]; cbn.
    - symmetry. apply rinstId'_term.
    - reflexivity.
  Qed.

  (** Remove the entry [k] of a usage vector. *)
  Definition rmv (k : nat) (g : uvec) : uvec :=
    fun x => if Nat.ltb x k then g x else g (S x).

  (** Usage after substituting [a] (of usage [d]) for [k] in a term of usage [g]. *)
  Definition tgt (k : nat) (g d : uvec) : uvec :=
    fun x => rmv k g x ⊕ g k ⊙ shv k d x.

  Lemma tgt_mono k g g' d : vle g g' -> vle (tgt k g d) (tgt k g' d).
  Proof.
    intros H x; unfold tgt, rmv.
    apply add_mono; [destruct (Nat.ltb x k); apply H|].
    apply mul_mono_r, H.
  Qed.

  Lemma tgt_scons k p g d y : tgt (S k) (scons p g) d y = scons p (tgt k g d) y.
  Proof.
    unfold tgt, rmv, shv; destruct y as [|y]; cbn.
    - now rewrite mul_0_r, madd_0_r.
    - reflexivity.
  Qed.

  Lemma tgt_vtl k e d y : vtl (tgt (S k) e d) y = tgt k (vtl e) d y.
  Proof. unfold tgt, rmv, shv, vtl; cbn. reflexivity. Qed.

  Lemma tgt_zero k d y : tgt k vzero d y = zero R.
  Proof. unfold tgt, rmv, vzero. destruct (Nat.ltb y k); now rewrite mul_0_l, madd_0_r. Qed.

  (** [(a + b) + (c + d) = (a + c) + (b + d)] *)
  Lemma add_shuffle a b c d : (a ⊕ b) ⊕ (c ⊕ d) = (a ⊕ c) ⊕ (b ⊕ d).
  Proof.
    rewrite !add_assoc. f_equal.
    rewrite <- !add_assoc. f_equal. apply add_comm.
  Qed.

  Lemma tgt_add k g g' d y : tgt k (vadd g g') d y = vadd (tgt k g d) (tgt k g' d) y.
  Proof.
    unfold tgt, rmv, vadd. rewrite mul_add_r.
    destruct (Nat.ltb y k); apply add_shuffle.
  Qed.

  Lemma tgt_mul k p g d y : tgt k (vmul p g) d y = vmul p (tgt k g d) y.
  Proof.
    unfold tgt, rmv, vmul. rewrite mul_add_l, mul_assoc.
    destruct (Nat.ltb y k); reflexivity.
  Qed.

  Lemma tgt_meet k g g' d y : tgt k (vmeet g g') d y ≼ vmeet (tgt k g d) (tgt k g' d) y.
  Proof.
    unfold tgt, rmv, vmeet. rewrite mul_meet_r.
    destruct (Nat.ltb y k); apply meet_glb;
      (apply add_mono; [apply meet_le_l + apply meet_le_r|apply meet_le_l + apply meet_le_r]).
  Qed.

  Lemma tgt_nr k p r g g' g'' d y :
    tgt k (vnr p r g g' g'') d y ≼ vnr p r (tgt k g d) (tgt k g' d) (tgt k g'' d) y.
  Proof.
    unfold tgt, rmv, vnr.
    set (q := shv k d y).
    eapply le_trans; [apply add_mono_l; unfold Modality.le; apply nr_subdistr|].
    destruct (Nat.ltb y k); unfold Modality.le; apply nr_interchange.
  Qed.

  Lemma usage_subst γ t : usage γ t ->
    forall k a δ, usage δ a -> usage (tgt k γ δ) (subst_term (sk k a) t).
  Proof.
    induction 1; intros kk aa dd Ha; cbn [subst_term].
    - (* variable *)
      unfold sk. destruct (Nat.compare_spec x kk) as [->|Hlt|Hgt].
      + eapply usage_eq; [apply (usage_shift kk dd aa Ha)|].
        intros y; unfold tgt, rmv, unitv; rewrite Nat.eqb_refl, mul_1_l.
        destruct (Nat.ltb_spec y kk); destruct (Nat.eqb_spec y kk), (Nat.eqb_spec (S y) kk);
          try lia; now rewrite add_0_l.
      + eapply usage_eq; [apply u_var|].
        intros y; unfold tgt, rmv, unitv.
        destruct (Nat.eqb_spec kk x); [lia|]. rewrite mul_0_l, madd_0_r.
        destruct (Nat.ltb_spec y kk); [reflexivity|].
        destruct (Nat.eqb_spec y x), (Nat.eqb_spec (S y) x); try lia; reflexivity.
      + eapply usage_eq; [apply u_var|].
        intros y; unfold tgt, rmv, unitv.
        destruct (Nat.eqb_spec kk x); [lia|]. rewrite mul_0_l, madd_0_r.
        destruct (Nat.ltb_spec y kk).
        * destruct (Nat.eqb_spec y x), (Nat.eqb_spec y (Nat.pred x)); try lia; reflexivity.
        * destruct (Nat.eqb_spec (S y) x), (Nat.eqb_spec y (Nat.pred x)); try lia; reflexivity.
    - eapply u_sub; [apply (IHusage kk aa dd Ha)|]. now apply tgt_mono.
    - eapply usage_eq; [apply u_sort|]. intros y; apply tgt_zero.
    - rewrite (ext_term _ _ (up_sk kk aa)).
      eapply usage_eq; [apply u_prod; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 (S kk) aa dd Ha)]|].
      intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_vtl.
    - apply u_lam. rewrite (ext_term _ _ (up_sk kk aa)).
      eapply usage_eq; [apply (IHusage (S kk) aa dd Ha)|]. intros y; now rewrite tgt_scons.
    - eapply usage_eq; [apply u_app; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)]|].
      intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_mul.
    - eapply usage_eq; [apply u_nat|]. intros y; apply tgt_zero.
    - eapply usage_eq; [apply u_zero|]. intros y; apply tgt_zero.
    - now apply u_succ, (IHusage kk aa dd Ha).
    - eapply u_sub; [apply u_natelim; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)|apply (IHusage3 kk aa dd Ha)]|].
      intros y; apply tgt_nr.
    - eapply usage_eq; [apply u_empty|]. intros y; apply tgt_zero.
    - now apply u_emptyelim, (IHusage kk aa dd Ha).
    - rewrite (ext_term _ _ (up_sk kk aa)).
      eapply usage_eq; [apply u_sig; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 (S kk) aa dd Ha)]|].
      intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_vtl.
    - eapply u_sub; [apply u_pair; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)]|].
      intros y. eapply le_trans; [apply tgt_meet|].
      unfold vmeet. rewrite tgt_mul. apply le_refl.
    - apply u_fst; [assumption|apply (IHusage kk aa dd Ha)].
    - now apply u_snd, (IHusage kk aa dd Ha).
    - eapply usage_eq; [apply u_id; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)|apply (IHusage3 kk aa dd Ha)]|].
      intros z. rewrite tgt_add. unfold vadd at 1. now rewrite tgt_add.
    - eapply usage_eq; [apply u_refl|]. intros z; apply tgt_zero.
    - eapply usage_eq; [apply u_idelim; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)]|].
      intros z. now rewrite tgt_add.
    - rewrite (ext_term _ _ (up_sk kk aa)).
      eapply usage_eq; [apply u_sigW; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 (S kk) aa dd Ha)]|].
      intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_vtl.
    - eapply usage_eq; [apply u_pairW; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)]|].
      intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_mul.
    - rewrite (ext_term _ _ (up2_sk kk aa)).
      eapply usage_eq; [eapply (u_prodrec _ _ _ (tgt kk d dd)); [assumption|assumption|apply (IHusage1 kk aa dd Ha)|]|].
      + eapply usage_eq; [apply (IHusage2 (S (S kk)) aa dd Ha)|].
        intros y. rewrite tgt_scons. destruct y as [|y]; cbn; [reflexivity|]. now rewrite tgt_scons.
      + intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_mul.
    - now apply u_list, (IHusage kk aa dd Ha).
    - eapply usage_eq; [apply u_nil|]. intros z; apply tgt_zero.
    - eapply usage_eq; [apply u_cons; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)]|].
      intros z. now rewrite tgt_add.
    - eapply usage_eq; [eapply (u_listelim _ _ _ _ _ _ (tgt kk c dd));
        [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 kk aa dd Ha)|apply (IHusage3 kk aa dd Ha)|exact H2|]|].
      + destruct H3 as [Hc1 Hc2]; split.
        * now apply tgt_mono.
        * intros z. eapply le_trans; [apply (tgt_mono _ _ _ _ Hc2)|].
          rewrite tgt_add. unfold vadd. rewrite tgt_mul. apply le_refl.
      + intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_mul.
    - eapply usage_eq; [apply u_prop|]. intros y; apply tgt_zero.
    - now apply u_prf, (IHusage kk aa dd Ha).
    - rewrite (ext_term _ _ (up_sk kk aa)).
      eapply usage_eq; [apply u_pall; [apply (IHusage1 kk aa dd Ha)|apply (IHusage2 (S kk) aa dd Ha)]|].
      intros y. rewrite tgt_add. unfold vadd. now rewrite tgt_vtl.
    - eapply usage_eq; [apply u_plam|]. intros y; apply tgt_zero.
    - eapply usage_eq; [apply u_papp|]. intros y; apply tgt_zero.
    - eapply usage_eq; [apply u_pabsurd|]. intros y; apply tgt_zero.
  Qed.

  (** The case used by β: [t[a..]] for [t] of usage [p, γ] and [a] of usage [δ]. *)
  Lemma usage_subst1 p γ δ t a :
    usage (scons p γ) t -> usage δ a -> usage (vadd γ (vmul p δ)) (subst_term (scons a tRel) t).
  Proof.
    intros Ht Ha. erewrite ext_term; [|apply sk0].
    eapply usage_eq; [apply (usage_subst _ _ Ht 0 a δ Ha)|].
    intros y; unfold tgt, rmv, shv, vadd, vmul; cbn. now rewrite Nat.sub_0_r.
  Qed.

  (** The case used by the β rule of [prodrec]: [u[b .: a..]] for [u] of usage
      [q, p, γ] (variable 0 has grade [q], variable 1 grade [p]). *)
  Lemma usage_subst2 p q γ δa δb u a b :
    usage (scons q (scons p γ)) u -> usage δa a -> usage δb b ->
    usage (vadd (vadd γ (vmul p δa)) (vmul q δb)) (subst_term (scons b (scons a tRel)) u).
  Proof.
    intros Hu Ha Hb.
    pose proof (usage_subst _ _ (usage_subst _ _ Hu 1 a δa Ha) 0 b δb Hb) as H.
    rewrite (compSubstSubst_term _ _ (scons b (scons a tRel))) in H.
    2:{ intros [|[|x]]; cbn; unfold funcomp, sk; cbn; [apply rinstId'_term| |reflexivity].
        rewrite renSubst_term. apply idSubst_term. intros y; reflexivity. }
    eapply usage_eq; [exact H|].
    intros y; unfold tgt, rmv, shv, vadd, vmul; cbn.
    now rewrite !Nat.sub_0_r, mul_0_r, madd_0_r.
  Qed.

End Usage.
