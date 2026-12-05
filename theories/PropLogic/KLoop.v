(** * Stage J7: the K rule together with computing proofs loses normalisation

    [Limits.K_from_iota] shows that a data transport along a proof-irrelevant equality that
    computes on reflexivity computes on every proof of [x = x] (the K rule): it fires when
    the endpoints are convertible.  This file shows what that rule does in a type theory
    whose impredicative propositions are definitionally proof-irrelevant but whose proofs
    still compute, as in Rocq's [SProp] with definitional UIP (the example "Non termination
    with UIP" of the Rocq reference manual, after A. Abel and T. Coquand, "Failure of
    normalization in impredicative type theory with proof-irrelevant propositional
    equality", LMCS 16(2), 2020).

    The calculus below has only what the example needs:
    - sorts [sP] (impredicative propositions: a [Π] into [sP] is in [sP]), [sS] (small
      relevant types) and [sT] (the type of both);
    - [Π], [λ], application with β, also for proofs;
    - [Box P : sS] for [P : sP], with [mkbox], [unbox] and [unbox (mkbox t) → t];
    - an equality [seqT X Y : sP] of small types and the transport [tr X Y e v : Y] for
      [v : X], with the K rule [tr X X e v → v] (for syntactically equal endpoints, a
      special case of "convertible endpoints").
    In the context [Γ0 = AE], [AE : ∀P Q : sP. P → Q → seqT (Box P) (Box Q)] (boxes of two
    inhabited propositions are equal), the term [L := c (top → top) id c], with
    [top := ∀P:sP. P → P],
    [c := λP p. unbox (tr (Box (top → top)) (Box P) (AE _ _ δ p) (mkbox δ))] and
    [δ := λx:top. x (top → top) id x], is well typed ([L_typed]: [Γ0 ⊢ L : top]) and
    reduces to itself in five weak-head steps ([L_cycle]).  Weak-head reduction is
    deterministic ([whr_det]), so every reduct of [L] reduces again ([L_no_whnf]): [L] has
    no weak-head normal form, and so no normal form ([L_diverges]: reduction from [L] goes
    on for ever).

    Normalisation is a property of the terms of every context, so the claim does not need
    [AE] to be consistent.  (The manual's example uses the stronger, inconsistent axiom
    [∀P Q. seq P Q]; [AE] holds in the proof-irrelevant model where a proposition is a
    truth value and [Box P] the set of its proofs; that model is not formalised here.)

    J has neither ingredient: its proofs do not compute (a proof application [tPapp] is a
    weak-head normal form, [whnf_tPapp]), and it has no data transport along equalities in
    [Prop] (data move along the relevant [Id]). *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Inductive srt := sP | sS | sT.

Inductive tm :=
| var (n : nat) | sort (s : srt)
| pi (A B : tm) | lam (A t : tm) | app (t u : tm)
| box (P : tm) | mkbox (t : tm) | unbox (t : tm)
| seqT (X Y : tm) | tr (X Y e v : tm).

Definition upr (ξ : nat -> nat) : nat -> nat := fun n => match n with 0 => 0 | S n => S (ξ n) end.

Fixpoint ren (ξ : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (ξ n)
  | sort s => sort s
  | pi A B => pi (ren ξ A) (ren (upr ξ) B)
  | lam A b => lam (ren ξ A) (ren (upr ξ) b)
  | app t u => app (ren ξ t) (ren ξ u)
  | box P => box (ren ξ P)
  | mkbox t => mkbox (ren ξ t)
  | unbox t => unbox (ren ξ t)
  | seqT X Y => seqT (ren ξ X) (ren ξ Y)
  | tr X Y e v => tr (ren ξ X) (ren ξ Y) (ren ξ e) (ren ξ v)
  end.

Definition scons (a : tm) (σ : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => a | S n => σ n end.

Definition ups (σ : nat -> tm) : nat -> tm := scons (var 0) (fun n => ren S (σ n)).

Fixpoint subst (σ : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => σ n
  | sort s => sort s
  | pi A B => pi (subst σ A) (subst (ups σ) B)
  | lam A b => lam (subst σ A) (subst (ups σ) b)
  | app t u => app (subst σ t) (subst σ u)
  | box P => box (subst σ P)
  | mkbox t => mkbox (subst σ t)
  | unbox t => unbox (subst σ t)
  | seqT X Y => seqT (subst σ X) (subst σ Y)
  | tr X Y e v => tr (subst σ X) (subst σ Y) (subst σ e) (subst σ v)
  end.

Definition inst1 (u b : tm) : tm := subst (scons u var) b.

(** ** Typing *)

(** The sort of [Π x:A. B] for [A : s1] and [B : s2]; impredicative into [sP]. *)
Definition prule (s1 s2 : srt) : srt :=
  match s2 with sP => sP | sS => match s1 with sT => sT | _ => sS end | sT => sT end.

(** Contexts are lists, the most recent entry first; the type of [var n] is its entry lifted
    over the [n + 1] entries up to and including it.  There is no conversion rule: the
    derivation of [L] needs none (types are compared by Rocq's computation of [subst]). *)
Inductive wf : list tm -> Prop :=
| wf_nil : wf []
| wf_cons Γ A s : ty Γ A (sort s) -> wf (A :: Γ)
with ty : list tm -> tm -> tm -> Prop :=
| ty_var Γ n A T : wf Γ -> nth_error Γ n = Some A -> T = ren (Nat.add (S n)) A -> ty Γ (var n) T
| ty_sortP Γ : wf Γ -> ty Γ (sort sP) (sort sT)
| ty_sortS Γ : wf Γ -> ty Γ (sort sS) (sort sT)
| ty_pi Γ A B s1 s2 s3 : ty Γ A (sort s1) -> ty (A :: Γ) B (sort s2) -> s3 = prule s1 s2 ->
    ty Γ (pi A B) (sort s3)
| ty_lam Γ A B b s : ty Γ (pi A B) (sort s) -> ty (A :: Γ) b B -> ty Γ (lam A b) (pi A B)
| ty_app Γ t u A B T : ty Γ t (pi A B) -> ty Γ u A -> T = inst1 u B -> ty Γ (app t u) T
| ty_box Γ P : ty Γ P (sort sP) -> ty Γ (box P) (sort sS)
| ty_mkbox Γ P t : ty Γ P (sort sP) -> ty Γ t P -> ty Γ (mkbox t) (box P)
| ty_unbox Γ P t : ty Γ t (box P) -> ty Γ (unbox t) P
| ty_seq Γ X Y : ty Γ X (sort sS) -> ty Γ Y (sort sS) -> ty Γ (seqT X Y) (sort sP)
| ty_tr Γ X Y e v : ty Γ X (sort sS) -> ty Γ Y (sort sS) -> ty Γ e (seqT X Y) -> ty Γ v X ->
    ty Γ (tr X Y e v) Y.

(** ** Weak-head reduction, with the K rule *)

Inductive whr : tm -> tm -> Prop :=
| whr_beta A b u : whr (app (lam A b) u) (inst1 u b)
| whr_app t t' u : whr t t' -> whr (app t u) (app t' u)
| whr_unboxB t : whr (unbox (mkbox t)) t
| whr_unbox t t' : whr t t' -> whr (unbox t) (unbox t')
| whr_K X e v : whr (tr X X e v) v.

Lemma whr_det t u u' : whr t u -> whr t u' -> u = u'.
Proof.
  intros h; revert u'; induction h; intros w h'; inversion h'; subst; try reflexivity;
    try match goal with H : whr (lam _ _) _ |- _ => inversion H end;
    try match goal with H : whr (mkbox _) _ |- _ => inversion H end;
    f_equal; auto.
Qed.

(** [n] steps of weak-head reduction. *)
Inductive whrn : nat -> tm -> tm -> Prop :=
| whrn_0 t : whrn 0 t t
| whrn_S n t u v : whr t u -> whrn n u v -> whrn (S n) t v.

Lemma whrn_det n t u u' : whrn n t u -> whrn n t u' -> u = u'.
Proof.
  intros h; revert u'; induction h as [t|n t u v r _ IH]; intros u' h'; inversion h'; subst.
  - reflexivity.
  - match goal with r' : whr t ?w |- _ => pose proof (whr_det _ _ _ r r') as <- end.
    apply IH; assumption.
Qed.

Lemma whrn_split a b t v : whrn (a + b) t v -> exists u, whrn a t u /\ whrn b u v.
Proof.
  revert t; induction a as [|a IH]; intros t h; cbn in h.
  - exists t; split; [constructor|exact h].
  - inversion h as [|n t' u v' r h1]; subst.
    destruct (IH _ h1) as (w & h2 & h3).
    exists w; split; [econstructor; eassumption|exact h3].
Qed.

Lemma whrn_snoc n t u v : whrn n t u -> whr u v -> whrn (S n) t v.
Proof.
  induction 1 as [t|n t u w r _ IH]; intros r'.
  - econstructor; [exact r'|constructor].
  - econstructor; [exact r|exact (IH r')].
Qed.

(** ** The looping term *)

(** [∀P Q : sP. P → Q → seqT (Box P) (Box Q)] *)
Definition AE : tm :=
  pi (sort sP) (pi (sort sP) (pi (var 1) (pi (var 1) (seqT (box (var 3)) (box (var 2)))))).

(** [∀P:sP. P → P] *)
Definition top : tm := pi (sort sP) (pi (var 0) (var 1)).
Definition ttop : tm := pi top top.
Definition idt : tm := lam top (var 0).
(** [λx:top. x (top → top) id x] *)
Definition delta : tm := lam top (app (app (app (var 0) ttop) idt) (var 0)).
(** [unbox (tr (Box P) (Box Q) (ae P Q x y) (mkbox x))] *)
Definition transportS (ae P Q x y : tm) : tm :=
  unbox (tr (box P) (box Q) (app (app (app (app ae P) Q) x) y) (mkbox x)).
(** Under [λP p.], the hypothesis [AE] is the variable [2]. *)
Definition c : tm := lam (sort sP) (lam (var 0) (transportS (var 2) ttop (var 1) delta (var 0))).
Definition L : tm := app (app (app c ttop) idt) c.

Definition Γ0 : list tm := [AE].

(** *** Typing *)

Ltac ty_var_tac := eapply ty_var; [assumption|reflexivity|reflexivity].

Lemma AE_ty : ty [] AE (sort sP).
Proof.
  assert (w0 : wf []) by constructor.
  assert (h1 : ty [] (sort sP) (sort sT)) by (constructor; exact w0).
  assert (w1 : wf [sort sP]) by (econstructor; exact h1).
  assert (h2 : ty [sort sP] (sort sP) (sort sT)) by (constructor; exact w1).
  assert (w2 : wf [sort sP; sort sP]) by (econstructor; exact h2).
  assert (h3 : ty [sort sP; sort sP] (var 1) (sort sP)) by ty_var_tac.
  assert (w3 : wf [var 1; sort sP; sort sP]) by (econstructor; exact h3).
  assert (h4 : ty [var 1; sort sP; sort sP] (var 1) (sort sP)) by ty_var_tac.
  assert (w4 : wf [var 1; var 1; sort sP; sort sP]) by (econstructor; exact h4).
  assert (h5 : ty [var 1; var 1; sort sP; sort sP] (seqT (box (var 3)) (box (var 2))) (sort sP)).
  { apply ty_seq; apply ty_box; ty_var_tac. }
  exact (ty_pi _ _ _ _ _ _ h1 (ty_pi _ _ _ _ _ _ h2
           (ty_pi _ _ _ _ _ _ h3 (ty_pi _ _ _ _ _ _ h4 h5 eq_refl) eq_refl) eq_refl) eq_refl).
Qed.

Lemma wf_Γ0 : wf Γ0.
Proof. econstructor; exact AE_ty. Qed.

(** [top] and [top → top] are propositions in every well-formed context ([top] is closed). *)
Lemma top_ty Γ : wf Γ -> ty Γ top (sort sP).
Proof.
  intros w; pose proof (ty_sortP _ w) as h1.
  assert (w1 : wf (sort sP :: Γ)) by (econstructor; exact h1).
  assert (h2 : ty (sort sP :: Γ) (var 0) (sort sP)) by ty_var_tac.
  assert (w2 : wf (var 0 :: sort sP :: Γ)) by (econstructor; exact h2).
  assert (h3 : ty (var 0 :: sort sP :: Γ) (var 1) (sort sP)) by ty_var_tac.
  exact (ty_pi _ _ _ _ _ _ h1 (ty_pi _ _ _ _ _ _ h2 h3 eq_refl) eq_refl).
Qed.

Lemma ttop_ty Γ : wf Γ -> ty Γ ttop (sort sP).
Proof.
  intros w; pose proof (top_ty _ w) as h.
  assert (w1 : wf (top :: Γ)) by (econstructor; exact h).
  exact (ty_pi _ _ _ _ _ _ h (top_ty _ w1) eq_refl).
Qed.

Lemma idt_ty Γ : wf Γ -> ty Γ idt ttop.
Proof.
  intros w; pose proof (top_ty _ w) as h.
  assert (w1 : wf (top :: Γ)) by (econstructor; exact h).
  eapply ty_lam; [exact (ttop_ty _ w)|ty_var_tac].
Qed.

Lemma delta_ty Γ : wf Γ -> ty Γ delta ttop.
Proof.
  intros w; pose proof (top_ty _ w) as h.
  assert (w1 : wf (top :: Γ)) by (econstructor; exact h).
  assert (hx : ty (top :: Γ) (var 0) top) by ty_var_tac.
  eapply ty_lam; [exact (ttop_ty _ w)|].
  eapply ty_app;
    [eapply ty_app;
       [eapply ty_app; [exact hx|exact (ttop_ty _ w1)|reflexivity]
       |exact (idt_ty _ w1)|reflexivity]
    |exact hx|reflexivity].
Qed.

Lemma c_ty : ty Γ0 c top.
Proof.
  pose proof wf_Γ0 as w; pose proof (ty_sortP _ w) as h1.
  assert (w1 : wf (sort sP :: Γ0)) by (econstructor; exact h1).
  assert (hP : ty (sort sP :: Γ0) (var 0) (sort sP)) by ty_var_tac.
  assert (w2 : wf (var 0 :: sort sP :: Γ0)) by (econstructor; exact hP).
  assert (hP2 : ty (var 0 :: sort sP :: Γ0) (var 1) (sort sP)) by ty_var_tac.
  assert (hp : ty (var 0 :: sort sP :: Γ0) (var 0) (var 1)) by ty_var_tac.
  assert (hae : ty (var 0 :: sort sP :: Γ0) (var 2) AE) by ty_var_tac.
  pose proof (ttop_ty _ w2) as hT.
  assert (he : ty (var 0 :: sort sP :: Γ0) (app (app (app (app (var 2) ttop) (var 1)) delta) (var 0))
                 (seqT (box ttop) (box (var 1)))).
  { eapply ty_app;
      [eapply ty_app;
         [eapply ty_app;
            [eapply ty_app; [exact hae|exact hT|reflexivity]
            |exact hP2|reflexivity]
         |exact (delta_ty _ w2)|reflexivity]
      |exact hp|reflexivity]. }
  eapply ty_lam; [exact (top_ty _ wf_Γ0)|].
  eapply ty_lam.
  - exact (ty_pi _ _ _ _ _ _ hP hP2 eq_refl).
  - unfold transportS; eapply ty_unbox.
    eapply ty_tr; [exact (ty_box _ _ hT)|exact (ty_box _ _ hP2)|exact he|].
    exact (ty_mkbox _ _ _ hT (delta_ty _ w2)).
Qed.

Theorem L_typed : ty Γ0 L top.
Proof.
  pose proof c_ty as hc; pose proof wf_Γ0 as w.
  eapply ty_app;
    [eapply ty_app;
       [eapply ty_app; [exact hc|exact (ttop_ty _ w)|reflexivity]
       |exact (idt_ty _ w)|reflexivity]
    |exact hc|reflexivity].
Qed.

(** *** The cycle *)

(** [L → (λp. transportS AE (top → top) (top → top) δ p) id c
       → unbox (tr (Box (top → top)) (Box (top → top)) _ (mkbox δ)) c
       → unbox (mkbox δ) c → δ c → L]; the third step is the K rule. *)
Theorem L_cycle : whrn 5 L L.
Proof.
  unfold L at 1.
  econstructor; [apply whr_app, whr_app, whr_beta|].
  econstructor; [apply whr_app, whr_beta|].
  econstructor; [apply whr_app, whr_unbox, whr_K|].
  econstructor; [apply whr_app, whr_unboxB|].
  econstructor; [apply whr_beta|].
  constructor.
Qed.

(** Every reduct of [L] reduces again: [L] has no weak-head normal form. *)
Theorem L_no_whnf n u : whrn n L u -> exists v, whr u v.
Proof.
  revert u; induction n as [n IH] using lt_wf_ind; intros u h.
  destruct (Nat.lt_ge_cases n 5) as [lt|ge].
  - pose proof L_cycle as cyc; replace 5 with (n + S (4 - n)) in cyc by lia.
    destruct (whrn_split _ _ _ _ cyc) as (w & h1 & h2).
    pose proof (whrn_det _ _ _ _ h h1) as <-.
    inversion h2; subst; eexists; eassumption.
  - replace n with (5 + (n - 5)) in h by lia.
    destruct (whrn_split _ _ _ _ h) as (w & h1 & h2).
    pose proof (whrn_det _ _ _ _ h1 L_cycle) as ->.
    apply (IH (n - 5)); [lia|exact h2].
Qed.

(** Reduction from [L] goes on for ever. *)
Corollary L_diverges n : exists u, whrn n L u.
Proof.
  induction n as [|n [u h]]; [exists L; constructor|].
  destruct (L_no_whnf _ _ h) as [v r].
  exists v; exact (whrn_snoc _ _ _ _ h r).
Qed.

Print Assumptions L_typed.
Print Assumptions L_no_whnf.
Print Assumptions L_diverges.
