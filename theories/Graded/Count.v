(** * LogRel.Graded.Count: budgets and counting evaluation (stage R5).

    Quantitative soundness is stated on the target calculus ([Target.v]).  The free
    variables of a target term are labels: [ρ] binds each label to a target term, and
    weak-head evaluation forces a label in head position by stepping to [ρ x] and
    recording [x] in a trace ([cstep]).  Forcing a label is the only counted event, so
    [cnt tr x] is the number of times the evaluation demanded the value of [x].

    A budget is a label vector ([lv]); [sub g d] says that [g] is below [d] up to a slack
    in E ([ub]).  The laws needed beyond [Modality] are those of the earlier [Count.v]
    ([CountLaws]): E closed under [+], [nr p r 0 0 0 = 0], and the two inequalities N0,
    N1 that say what [nr] charges for one unfolding of [natrec]. *)
From Stdlib Require Import List Arith Lia.
From LogRel.AutoSubst Require Import core unscoped.
From LogRel.Graded Require Import Modality Usage Target.
Import ListNotations.

Record CountLaws (R : Modality) : Prop := {
  cl_Eadd : forall p q, inE R p = true -> inE R q = true -> inE R (add R p q) = true;
  cl_NZ : forall p r, nr R p r (zero R) (zero R) (zero R) = zero R;
  cl_N0 : forall p r z s n, le R (nr R p r z s n) (add R n z);
  cl_N1 : forall p r z s a m,
      le R (nr R p r z s (add R a m))
           (add R a (add R s (add R (mul R p m) (mul R r (nr R p r z s m)))))
}.

Section Budgets.
  Variable R : Modality.
  Hypothesis CL : CountLaws R.

  Local Notation M := (M R).
  Local Notation zero := (zero R).
  Local Notation one := (one R).
  Local Notation add := (add R).
  Local Notation mul := (mul R).
  Local Notation le := (le R).
  Local Notation inE := (inE R).

  Fixpoint emb1 (k : nat) : M := match k with 0 => zero | S k => add one (emb1 k) end.

  (** [ub p q]: [p ≤ q + e] for some [e ∈ E]. *)
  Definition ub (p q : M) : Prop := exists e, inE e = true /\ le p (add q e).

  Lemma add_0_r p : add p zero = p.
  Proof. rewrite (add_comm R). apply add_0_l. Qed.

  Lemma emb1_add a b : emb1 (a + b) = add (emb1 a) (emb1 b).
  Proof.
    induction a; simpl.
    - now rewrite (add_0_l R).
    - now rewrite IHa, (add_assoc R).
  Qed.

  Lemma ub_le p q : le p q -> ub p q.
  Proof. intros H. exists zero. split; [apply inE_zero|]. now rewrite add_0_r. Qed.

  Lemma ub_eq p q : p = q -> ub p q.
  Proof. intros ->. apply ub_le, le_refl. Qed.

  Lemma ub_trans p q r : ub p q -> ub q r -> ub p r.
  Proof.
    intros (e1 & He1 & H1) (e2 & He2 & H2). exists (add e2 e1). split; [apply (cl_Eadd _ CL); auto|].
    eapply le_trans; [exact H1|]. rewrite <- (add_assoc R). apply add_mono; auto using le_refl.
  Qed.

  Lemma ub_add p q p' q' : ub p q -> ub p' q' -> ub (add p p') (add q q').
  Proof.
    intros (e1 & He1 & H1) (e2 & He2 & H2). exists (add e1 e2). split; [apply (cl_Eadd _ CL); auto|].
    eapply le_trans; [apply add_mono; eauto|].
    replace (add (add q e1) (add q' e2)) with (add (add q q') (add e1 e2)); [apply le_refl|].
    rewrite !(add_assoc R). f_equal.
    rewrite <- !(add_assoc R). f_equal. apply (add_comm R).
  Qed.

  Lemma ub_mul r p q : ub p q -> ub (mul r p) (mul r q).
  Proof.
    intros (e & He & H). exists (mul r e). split; [apply inE_mul_l; auto|].
    rewrite <- (mul_add_l R). now apply mul_mono_l.
  Qed.

  Lemma ub_slack p e : inE e = true -> ub (add p e) p.
  Proof. intros He. exists e. split; auto. apply le_refl. Qed.

  Lemma ub_add_l p q x : ub p q -> ub (add x p) (add x q).
  Proof. intros H. apply ub_add; auto. apply ub_le, le_refl. Qed.
  Lemma ub_add_r p q x : ub p q -> ub (add p x) (add q x).
  Proof. intros H. apply ub_add; auto. apply ub_le, le_refl. Qed.

  Lemma add_swap a b c : add a (add b c) = add b (add a c).
  Proof. rewrite <- !(add_assoc R), (add_comm R a b). reflexivity. Qed.

  (** *** Label vectors and traces *)
  Definition lv := nat -> M.
  Definition sub (g d : lv) : Prop := forall l, ub (g l) (d l).

  Definition cnt (tr : list nat) (l : nat) : nat := count_occ Nat.eq_dec tr l.
  Definition embt (tr : list nat) : lv := fun l => emb1 (cnt tr l).

  Lemma embt_app tr tr' l : embt (tr ++ tr') l = add (embt tr l) (embt tr' l).
  Proof. unfold embt, cnt. now rewrite count_occ_app, emb1_add. Qed.
  Lemma embt_nil l : embt [] l = zero. Proof. reflexivity. Qed.

  Lemma sub_trans g d f : sub g d -> sub d f -> sub g f.
  Proof. intros H1 H2 l. eapply ub_trans; eauto. Qed.
  Lemma sub_le g d : (forall l, le (g l) (d l)) -> sub g d.
  Proof. intros H l. apply ub_le, H. Qed.
  Lemma sub_refl g : sub g g.
  Proof. apply sub_le. intros; apply le_refl. Qed.

  (** [sub g (embt tr + d)] composes along a trace. *)
  Lemma sub_back g g' tr tr2 d : sub g (vadd (embt tr) g') -> sub g' (vadd (embt tr2) d) ->
    sub g (vadd (embt (tr ++ tr2)) d).
  Proof.
    intros H1 H2 l. eapply ub_trans; [apply H1|]. unfold vadd. rewrite embt_app, (add_assoc R).
    apply ub_add_l, H2.
  Qed.

  Lemma sub_vadd_nil g : sub g (vadd (embt []) g).
  Proof. apply sub_le. intros l. unfold vadd. rewrite embt_nil, (add_0_l R). apply le_refl. Qed.

  (** *** Weighted sums of label vectors over a context of length [n] *)
  Fixpoint sumv (n : nat) (g : nat -> M) (gs : nat -> lv) : lv :=
    match n with
    | 0 => fun _ => zero
    | S n => fun l => add (mul (g 0) (gs 0 l)) (sumv n (fun x => g (S x)) (fun x => gs (S x)) l)
    end.

  Lemma sumv_add n : forall g d gs l, sumv n (vadd g d) gs l = add (sumv n g gs l) (sumv n d gs l).
  Proof.
    induction n; intros g d gs l; simpl.
    - now rewrite (add_0_l R).
    - unfold vadd at 1. rewrite (mul_add_r R). rewrite (IHn (fun x => g (S x)) (fun x => d (S x))).
      rewrite !(add_assoc R). f_equal. rewrite <- !(add_assoc R). f_equal. apply (add_comm R).
  Qed.

  Lemma sumv_mul n : forall p g gs l, sumv n (vmul p g) gs l = mul p (sumv n g gs l).
  Proof.
    induction n; intros p g gs l; simpl.
    - now rewrite (mul_0_r R).
    - unfold vmul at 1. rewrite (mul_add_l R), (mul_assoc R). f_equal. apply (IHn p (fun x => g (S x))).
  Qed.

  Lemma sumv_le n : forall g d gs l, (forall x, le (d x) (g x)) -> le (sumv n d gs l) (sumv n g gs l).
  Proof.
    induction n; intros g d gs l H; simpl; [apply le_refl|].
    apply add_mono; [apply mul_mono_r, H | apply IHn; auto].
  Qed.

  Lemma sumv_vle n g d gs : vle d g -> sub (sumv n d gs) (sumv n g gs).
  Proof. intros H. apply sub_le. intros l. now apply sumv_le. Qed.

  Lemma sumv_zero n : forall g gs l, (forall x, g x = zero) -> sumv n g gs l = zero.
  Proof.
    induction n; intros g gs l H; simpl; auto.
    rewrite H, (mul_0_l R), (add_0_l R). apply IHn; auto.
  Qed.

  Lemma sumv_unit n : forall x gs l, x < n -> sumv n (unitv x) gs l = gs x l.
  Proof.
    induction n; intros x gs l Hx; [lia|]. simpl. destruct x as [|x].
    - simpl. rewrite (mul_1_l R). rewrite sumv_zero; [apply add_0_r|].
      intros y. reflexivity.
    - simpl. rewrite (mul_0_l R), (add_0_l R).
      rewrite <- (IHn x (fun y => gs (S y)) l); [|lia]. reflexivity.
  Qed.

  Lemma sumv_nr n : forall p r g d e gs l,
    le (sumv n (vnr p r g d e) gs l) (nr R p r (sumv n g gs l) (sumv n d gs l) (sumv n e gs l)).
  Proof.
    induction n; intros p r g d e gs l; simpl.
    - rewrite (cl_NZ _ CL). apply le_refl.
    - eapply le_trans; [apply add_mono; [apply (nr_subdistr R) | apply IHn; auto]|].
      apply (nr_interchange R).
  Qed.

  Lemma sumv_scons n p g ga gs l :
    sumv (S n) (scons p g) (scons ga gs) l = add (mul p (ga l)) (sumv n g gs l).
  Proof. reflexivity. Qed.

  Lemma sumv_ext_gs n : forall g gs gs' l l', (forall y, gs y l = gs' y l') ->
    sumv n g gs l = sumv n g gs' l'.
  Proof.
    induction n; intros g gs gs' l l' H; simpl; [reflexivity|].
    rewrite H. f_equal. apply IHn. intros y; apply H.
  Qed.

  Lemma sumv_zero_gs n : forall g gs l, (forall y, gs y l = zero) -> sumv n g gs l = zero.
  Proof.
    induction n; intros g gs l H; simpl; [reflexivity|].
    rewrite H, (mul_0_r R), (add_0_l R). apply IHn. intros y; apply H.
  Qed.

  (** With [gs x] the unit vector at [x], [sumv n g gs] is [g] below [n]. *)
  Lemma sumv_pick n : forall g x, x < n -> sumv n g (fun y => unitv y) x = g x.
  Proof.
    induction n; intros g x Hx; [lia|]. simpl. destruct x as [|x].
    - unfold unitv at 1. simpl. rewrite (mul_1_r R).
      rewrite sumv_zero_gs; [apply add_0_r|]. intros y. reflexivity.
    - unfold unitv at 1. simpl. rewrite (mul_0_r R), (add_0_l R).
      rewrite <- (IHn (fun y => g (S y)) x) by lia. apply sumv_ext_gs. intros y. reflexivity.
  Qed.

  Lemma nr_le p r z s n z' s' n' : le z z' -> le s s' -> le n n' -> le (nr R p r z s n) (nr R p r z' s' n').
  Proof. apply (nr_mono R). Qed.

  (** What [natrec] charges for its two cases. *)
  Lemma nrZ_budget p r Z S N T : ub N T -> ub (nr R p r Z S N) (add T Z).
  Proof.
    intros (e0 & He0 & Hle). exists e0. split; [exact He0|].
    eapply le_trans; [apply nr_le; [apply le_refl | apply le_refl | exact Hle]|].
    eapply le_trans; [apply (cl_N0 _ CL)|].
    replace (add (add T e0) Z) with (add (add T Z) e0); [apply le_refl|].
    rewrite !(add_assoc R), (add_comm R Z e0). reflexivity.
  Qed.

  Lemma nrS_budget p r Z S N T N' : ub N (add T N') ->
    ub (nr R p r Z S N) (add T (add (add S (mul p N')) (mul r (nr R p r Z S N')))).
  Proof.
    intros (e0 & He0 & Hle). exists e0. split; [exact He0|].
    replace (add (add T N') e0) with (add (add T e0) N') in Hle
      by (rewrite !(add_assoc R), (add_comm R N' e0); reflexivity).
    eapply le_trans; [apply nr_le; [apply le_refl | apply le_refl | exact Hle]|].
    eapply le_trans; [apply (cl_N1 _ CL)|].
    match goal with |- le ?x ?y => replace y with x; [apply le_refl|] end.
    rewrite !(add_assoc R). f_equal.
    rewrite (add_swap e0 S), (add_swap e0 (mul p N')), (add_comm R e0 (mul r _)). reflexivity.
  Qed.
  (** [prodrec r] charges its scrutinee [r] times, and call by name forces it once:
      [PRgood r] says that [r] times a count pays for the count, up to a slack in E.
      [r ≤ 1] is enough. *)
  Definition PRgood (r : M) : Prop := forall k, ub (mul r (emb1 k)) (emb1 k).

  Lemma PRgood_le_one r : le r one -> PRgood r.
  Proof. intros H k. apply ub_le. rewrite <- (mul_1_l R (emb1 k)) at 2. now apply mul_mono_r. Qed.
End Budgets.

Arguments ub {R}.
Arguments sub {R}.
Arguments embt {R}.
Arguments sumv {R}.
Arguments emb1 {R}.
Arguments PRgood {R}.

(** ** Counting call-by-name evaluation of target terms *)
Section Counting.
  Variable ρ : nat -> ttm.

  Inductive cstep : ttm -> ttm -> list nat -> Prop :=
  | c_var x : cstep (tvar x) (ρ x) [x]
  | c_beta t u : cstep (tapp (tlam t) u) (tsubst (tcons u tvar) t) []
  | c_app t t' u tr : cstep t t' tr -> cstep (tapp t u) (tapp t' u) tr
  | c_nrZ z s : cstep (tnatrec z s tzero) z []
  | c_nrS z s n : cstep (tnatrec z s (tsucc n)) (tsubst (tcons (tnatrec z s n) (tcons n tvar)) s) []
  | c_nr z s n n' tr : cstep n n' tr -> cstep (tnatrec z s n) (tnatrec z s n') tr
  | c_fstP a b : cstep (tfst (tprod a b)) a []
  | c_sndP a b : cstep (tsnd (tprod a b)) b []
  | c_fst t t' tr : cstep t t' tr -> cstep (tfst t) (tfst t') tr
  | c_snd t t' tr : cstep t t' tr -> cstep (tsnd t) (tsnd t') tr
  | c_prP a b u : cstep (tprodrec (tprod a b) u) (tsubst (tcons b (tcons a tvar)) u) []
  | c_pr t t' u tr : cstep t t' tr -> cstep (tprodrec t u) (tprodrec t' u) tr
  | c_lrN n c : cstep (tlistrec n c tlnil) n []
  | c_lrC n c a l : cstep (tlistrec n c (tlcons a l))
      (tsubst (tcons (tlistrec n c l) (tcons l (tcons a tvar))) c) []
  | c_lr n c l l' tr : cstep l l' tr -> cstep (tlistrec n c l) (tlistrec n c l') tr.

  Inductive csteps : ttm -> ttm -> list nat -> Prop :=
  | cs_refl t : csteps t t []
  | cs_step t t' t'' tr tr' : cstep t t' tr -> csteps t' t'' tr' -> csteps t t'' (tr ++ tr').

  Lemma csteps_trans t t' t'' tr tr' : csteps t t' tr -> csteps t' t'' tr' -> csteps t t'' (tr ++ tr').
  Proof. induction 1; intros; simpl; auto. rewrite <- app_assoc. econstructor; eauto. Qed.

  Lemma csteps1 t t' tr : cstep t t' tr -> csteps t t' tr.
  Proof. intros H. rewrite <- (app_nil_r tr). econstructor; eauto. constructor. Qed.

  Lemma csteps_pure t t' t'' tr : cstep t t' [] -> csteps t' t'' tr -> csteps t t'' tr.
  Proof. intros H1 H2. change tr with ([] ++ tr). econstructor; eauto. Qed.

  Local Ltac cong := induction 1; [constructor | econstructor; [econstructor; eassumption | assumption]].
  Lemma csteps_app t t' u tr : csteps t t' tr -> csteps (tapp t u) (tapp t' u) tr. Proof. cong. Qed.
  Lemma csteps_nr z s n n' tr : csteps n n' tr -> csteps (tnatrec z s n) (tnatrec z s n') tr. Proof. cong. Qed.
  Lemma csteps_fst t t' tr : csteps t t' tr -> csteps (tfst t) (tfst t') tr. Proof. cong. Qed.
  Lemma csteps_snd t t' tr : csteps t t' tr -> csteps (tsnd t) (tsnd t') tr. Proof. cong. Qed.
  Lemma csteps_pr t t' u tr : csteps t t' tr -> csteps (tprodrec t u) (tprodrec t' u) tr. Proof. cong. Qed.
  Lemma csteps_lr n c l l' tr : csteps l l' tr -> csteps (tlistrec n c l) (tlistrec n c l') tr. Proof. cong. Qed.

  (** Evaluation is deterministic, so "the" trace of a program is well defined. *)
  Local Ltac noval := match goal with
    | H : cstep (tlam _) _ _ |- _ => inversion H
    | H : cstep tzero _ _ |- _ => inversion H
    | H : cstep (tsucc _) _ _ |- _ => inversion H
    | H : cstep (tprod _ _) _ _ |- _ => inversion H
    | H : cstep tlnil _ _ |- _ => inversion H
    | H : cstep (tlcons _ _) _ _ |- _ => inversion H
    end.
  Lemma cstep_det t w1 tr1 : cstep t w1 tr1 -> forall w2 tr2, cstep t w2 tr2 -> w1 = w2 /\ tr1 = tr2.
  Proof.
    induction 1; intros w2 tr2 Hw; inversion Hw; subst; try noval; try (split; reflexivity);
      match goal with
      | IH : forall _ _, cstep ?t _ _ -> _ = _ /\ _ = _, H : cstep ?t _ _ |- _ =>
          destruct (IH _ _ H) as [-> ->]; split; reflexivity end.
  Qed.

  Definition stuck (t : ttm) : Prop := forall t' tr, ~ cstep t t' tr.

  Lemma csteps_det t v1 tr1 : csteps t v1 tr1 -> stuck v1 ->
    forall v2 tr2, csteps t v2 tr2 -> stuck v2 -> v1 = v2 /\ tr1 = tr2.
  Proof.
    induction 1 as [t|t t' t'' tr tr' Hs Hss IH]; intros S1 v2 tr2 H2 S2.
    - inversion H2; subst; [split; reflexivity|]. exfalso; eapply S1; eauto.
    - inversion H2; subst; [exfalso; eapply S2; eauto|].
      match goal with H : cstep t _ _ |- _ => destruct (cstep_det _ _ _ Hs _ _ H) as [<- <-] end.
      destruct (IH S1 _ _ ltac:(eassumption) S2) as [-> ->]. split; reflexivity.
  Qed.

  Lemma stuck_zero : stuck tzero. Proof. intros ? ? H; inversion H. Qed.
  Lemma stuck_succ t : stuck (tsucc t). Proof. intros ? ? H; inversion H. Qed.

  (** Evaluation to a numeral, with its trace. *)
  Inductive cevaln : ttm -> nat -> list nat -> Prop :=
  | cv_z t tr : csteps t tzero tr -> cevaln t 0 tr
  | cv_s t t' tr k tr' : csteps t (tsucc t') tr -> cevaln t' k tr' -> cevaln t (S k) (tr ++ tr').

  Lemma cevaln_det t k tr : cevaln t k tr -> forall k' tr', cevaln t k' tr' -> k = k' /\ tr = tr'.
  Proof.
    induction 1 as [t tr H | t t' tr k tr' H Hk IH]; intros k2 tr2 H2; inversion H2; subst.
    - destruct (csteps_det _ _ _ H stuck_zero _ _ H0 stuck_zero) as [_ ->]. split; reflexivity.
    - destruct (csteps_det _ _ _ H stuck_zero _ _ H0 (stuck_succ _)) as [E _]. discriminate.
    - destruct (csteps_det _ _ _ H (stuck_succ _) _ _ H0 stuck_zero) as [E _]. discriminate.
    - destruct (csteps_det _ _ _ H (stuck_succ _) _ _ H0 (stuck_succ _)) as [E ->].
      injection E as <-. destruct (IH _ _ H1) as [-> ->]. split; reflexivity.
  Qed.
End Counting.
