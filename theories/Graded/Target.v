(** * LogRel.Graded.Target: the target calculus of erasure (graded fork, stage R4).

    An untyped λ-calculus with natural numbers, pairs (with projections, and with
    [tprodrec t u], which forces [t] once and binds both components in [u]; stage R2)
    and a constant [terased] (G4's ↯),
    which stands for erased arguments and for everything without computational content
    (types, equality proofs).  [tnatrec z s n]: [s] binds two variables, [tvar 1] is the
    predecessor and [tvar 0] the recursive result.  Evaluation is weak-head, call-by-name
    ([tstep], [treds]).  Lists (stage I4): [tlnil], [tlcons a l] and [tlistrec n c l],
    where [c] binds three variables: [tvar 2] is the head, [tvar 1] the tail and
    [tvar 0] the recursive result. *)
From Stdlib Require Import Arith.

Inductive ttm : Type :=
| tvar (x : nat)
| tlam (t : ttm)                      (* binds 1 *)
| tapp (t u : ttm)
| tzero
| tsucc (t : ttm)
| tnatrec (z s n : ttm)               (* s binds 2 *)
| tprod (a b : ttm)
| tfst (t : ttm)
| tsnd (t : ttm)
| tprodrec (t u : ttm)                (* u binds 2: tvar 1 first component, tvar 0 second *)
| tlnil
| tlcons (a l : ttm)
| tlistrec (n c l : ttm)               (* c binds 3: tvar 2 head, tvar 1 tail, tvar 0 result *)
| terased.

Definition tcons {X} (a : X) (f : nat -> X) : nat -> X :=
  fun x => match x with 0 => a | S y => f y end.
Definition turen (xi : nat -> nat) : nat -> nat := tcons 0 (fun x => S (xi x)).

Fixpoint tren (xi : nat -> nat) (t : ttm) : ttm :=
  match t with
  | tvar x => tvar (xi x)
  | tlam t => tlam (tren (turen xi) t)
  | tapp t u => tapp (tren xi t) (tren xi u)
  | tsucc t => tsucc (tren xi t)
  | tnatrec z s n => tnatrec (tren xi z) (tren (turen (turen xi)) s) (tren xi n)
  | tprod a b => tprod (tren xi a) (tren xi b)
  | tfst t => tfst (tren xi t)
  | tsnd t => tsnd (tren xi t)
  | tprodrec t u => tprodrec (tren xi t) (tren (turen (turen xi)) u)
  | tlnil => tlnil
  | tlcons a l => tlcons (tren xi a) (tren xi l)
  | tlistrec n c l => tlistrec (tren xi n) (tren (turen (turen (turen xi))) c) (tren xi l)
  | tzero => tzero
  | terased => terased
  end.

Definition tup (s : nat -> ttm) : nat -> ttm := tcons (tvar 0) (fun x => tren S (s x)).

Fixpoint tsubst (s : nat -> ttm) (t : ttm) : ttm :=
  match t with
  | tvar x => s x
  | tlam t => tlam (tsubst (tup s) t)
  | tapp t u => tapp (tsubst s t) (tsubst s u)
  | tsucc t => tsucc (tsubst s t)
  | tnatrec z s' n => tnatrec (tsubst s z) (tsubst (tup (tup s)) s') (tsubst s n)
  | tprod a b => tprod (tsubst s a) (tsubst s b)
  | tfst t => tfst (tsubst s t)
  | tsnd t => tsnd (tsubst s t)
  | tprodrec t u => tprodrec (tsubst s t) (tsubst (tup (tup s)) u)
  | tlnil => tlnil
  | tlcons a l => tlcons (tsubst s a) (tsubst s l)
  | tlistrec n c l => tlistrec (tsubst s n) (tsubst (tup (tup (tup s))) c) (tsubst s l)
  | tzero => tzero
  | terased => terased
  end.

Lemma tren_ext t : forall xi zeta, (forall x, xi x = zeta x) -> tren xi t = tren zeta t.
Proof.
  induction t; intros xi zeta H; simpl; f_equal; auto;
    match goal with IH : forall _ _, _ -> tren _ ?t = tren _ ?t |- tren _ ?t = tren _ ?t =>
      apply IH; intros [|[|[|x]]]; simpl; auto end.
Qed.

Lemma tsubst_ext t : forall s s', (forall x, s x = s' x) -> tsubst s t = tsubst s' t.
Proof.
  induction t; intros s s' H; simpl; f_equal; auto;
    match goal with IH : forall _ _, _ -> tsubst _ ?t = tsubst _ ?t |- tsubst _ ?t = tsubst _ ?t =>
      apply IH; intros [|[|[|x]]]; simpl; rewrite ?H; auto end.
Qed.

Ltac crw := match goal with
  | IH : forall _ _, _ = _ |- _ => rewrite IH
  end.

Lemma tren_tren t : forall xi zeta, tren zeta (tren xi t) = tren (fun x => zeta (xi x)) t.
Proof.
  induction t; intros xi zeta; simpl; f_equal; auto;
    crw; apply tren_ext; intros [|[|[|x]]]; reflexivity.
Qed.

Lemma tsubst_tren t : forall xi s, tsubst s (tren xi t) = tsubst (fun x => s (xi x)) t.
Proof.
  induction t; intros xi s; simpl; f_equal; auto;
    crw; apply tsubst_ext; intros [|[|[|x]]]; reflexivity.
Qed.

Lemma tren_tsubst t : forall xi s, tren xi (tsubst s t) = tsubst (fun x => tren xi (s x)) t.
Proof.
  induction t; intros xi s; simpl; f_equal; auto;
    crw; apply tsubst_ext; intros [|[|[|x]]]; simpl;
    rewrite ?tren_tren; try reflexivity; apply tren_ext; intros; reflexivity.
Qed.

Lemma tsubst_tsubst t : forall s s', tsubst s' (tsubst s t) = tsubst (fun x => tsubst s' (s x)) t.
Proof.
  induction t; intros s s'; simpl; f_equal; auto;
    crw; apply tsubst_ext; intros [|[|[|x]]]; simpl;
    try reflexivity;
    rewrite ?tsubst_tren, ?tren_tsubst, ?tren_tren; try reflexivity;
    rewrite ?tsubst_tren, ?tren_tsubst; apply tsubst_ext; intros; simpl; rewrite ?tren_tren; reflexivity.
Qed.

Lemma tsubst_tvar t : tsubst tvar t = t.
Proof.
  induction t; simpl; f_equal; auto;
    match goal with IH : tsubst tvar ?t = ?t |- _ = ?t => rewrite <- IH at 2 end;
    apply tsubst_ext; intros [|[|[|x]]]; reflexivity.
Qed.

Lemma tren_as_tsubst t : forall xi, tren xi t = tsubst (fun x => tvar (xi x)) t.
Proof.
  intros xi. rewrite <- (tsubst_tvar (tren xi t)), tsubst_tren. reflexivity.
Qed.

Lemma tbeta1 s u t : tsubst (tcons u tvar) (tsubst (tup s) t) = tsubst (tcons u s) t.
Proof.
  rewrite tsubst_tsubst. apply tsubst_ext; intros [|x]; simpl; [reflexivity|].
  rewrite tsubst_tren. apply tsubst_tvar.
Qed.

Lemma tbeta2 s a b t :
  tsubst (tcons a (tcons b tvar)) (tsubst (tup (tup s)) t) = tsubst (tcons a (tcons b s)) t.
Proof.
  rewrite tsubst_tsubst. apply tsubst_ext; intros [|[|x]]; simpl; try reflexivity.
  rewrite !tsubst_tren. apply tsubst_tvar.
Qed.

(** ** Evaluation *)
Inductive tstep : ttm -> ttm -> Prop :=
| ts_beta t u : tstep (tapp (tlam t) u) (tsubst (tcons u tvar) t)
| ts_app t t' u : tstep t t' -> tstep (tapp t u) (tapp t' u)
| ts_nr_zero z s : tstep (tnatrec z s tzero) z
| ts_nr_succ z s n : tstep (tnatrec z s (tsucc n)) (tsubst (tcons (tnatrec z s n) (tcons n tvar)) s)
| ts_nr n n' z s : tstep n n' -> tstep (tnatrec z s n) (tnatrec z s n')
| ts_fst_pair a b : tstep (tfst (tprod a b)) a
| ts_snd_pair a b : tstep (tsnd (tprod a b)) b
| ts_fst t t' : tstep t t' -> tstep (tfst t) (tfst t')
| ts_snd t t' : tstep t t' -> tstep (tsnd t) (tsnd t')
| ts_pr_pair a b u : tstep (tprodrec (tprod a b) u) (tsubst (tcons b (tcons a tvar)) u)
| ts_pr t t' u : tstep t t' -> tstep (tprodrec t u) (tprodrec t' u)
| ts_lr_nil n c : tstep (tlistrec n c tlnil) n
| ts_lr_cons n c a l :
    tstep (tlistrec n c (tlcons a l)) (tsubst (tcons (tlistrec n c l) (tcons l (tcons a tvar))) c)
| ts_lr l l' n c : tstep l l' -> tstep (tlistrec n c l) (tlistrec n c l').

Inductive treds : ttm -> ttm -> Prop :=
| tr_refl t : treds t t
| tr_step t t' u : tstep t t' -> treds t' u -> treds t u.

Lemma treds_trans t u v : treds t u -> treds u v -> treds t v.
Proof. induction 1; eauto using treds. Qed.

Lemma treds_one t u : tstep t u -> treds t u.
Proof. eauto using treds. Qed.

Lemma treds_app t t' u : treds t t' -> treds (tapp t u) (tapp t' u).
Proof. induction 1; eauto using treds, tstep. Qed.

Lemma treds_natrec z s n n' : treds n n' -> treds (tnatrec z s n) (tnatrec z s n').
Proof. induction 1; eauto using treds, tstep. Qed.

Lemma treds_fst t t' : treds t t' -> treds (tfst t) (tfst t').
Proof. induction 1; eauto using treds, tstep. Qed.

Lemma treds_snd t t' : treds t t' -> treds (tsnd t) (tsnd t').
Proof. induction 1; eauto using treds, tstep. Qed.

Lemma treds_prodrec t t' u : treds t t' -> treds (tprodrec t u) (tprodrec t' u).
Proof. induction 1; eauto using treds, tstep. Qed.

Lemma treds_listrec n c l l' : treds l l' -> treds (tlistrec n c l) (tlistrec n c l').
Proof. induction 1; eauto using treds, tstep. Qed.

Lemma tbeta3 s a b c t :
  tsubst (tcons a (tcons b (tcons c tvar))) (tsubst (tup (tup (tup s))) t)
  = tsubst (tcons a (tcons b (tcons c s))) t.
Proof.
  rewrite tsubst_tsubst. apply tsubst_ext; intros [|[|[|x]]]; simpl; try reflexivity.
  rewrite !tsubst_tren. apply tsubst_tvar.
Qed.

(** Numerals and evaluation to a numeral (weak-head, under [tsucc]). *)
Fixpoint tnum (k : nat) : ttm := match k with 0 => tzero | S k => tsucc (tnum k) end.

Inductive tevaln : ttm -> nat -> Prop :=
| tev_z t : treds t tzero -> tevaln t 0
| tev_s t t' k : treds t (tsucc t') -> tevaln t' k -> tevaln t (S k).
