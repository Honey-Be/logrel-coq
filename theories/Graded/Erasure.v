(** * LogRel.Graded.Erasure: erasure of source terms into the target calculus (stage R4).

    [ext] keeps the computational content of a term.  An argument (of an application or
    of the first component of a pair) whose grade lies in E is replaced by [terased];
    types and [emptyrec] become [terased].  [refl] becomes [tzero] and [J] becomes
    [tnatrec (ext hr) terased (ext e)]: the target forces the equality proof (which
    evaluates to [tzero]) and continues with the [refl] case.  Forcing the proof is what
    the usage rule of [J] charges for, so the counting theorem (stage R5) needs it; the
    erasure theorem does not care.  [natrec]'s successor case [hs] is a function of two
    arguments in the source; in the target it becomes a body with two bound variables,
    which applies [hs] to them, erasing the ones whose grade lies in E.  A weak pair
    becomes a target pair (its first component erased when its grade lies in E) and
    [prodrec] becomes [tprodrec], which forces the scrutinee once (stage R2).  Lists
    (stage I4) become target lists; [listrec]'s step [hc] (a function of three arguments)
    becomes a body with three bound variables, as for [natrec].  Stage J: propositions,
    proofs and [absurd A e] (which never reduces) become [terased]. *)
From LogRel Require Import Utils Syntax.All.
From LogRel.Graded Require Import Modality Target.

(** Terms without [absurd] (stage J).  The fundamental lemmas of erasure and counting
    need the context to be consistent only for terms that contain [absurd]. *)
Fixpoint absurd_free (t : term) : Prop :=
  match t with
  | tRel _ | tSort _ | tNat | tZero | tEmpty | tProp => True
  | tSucc a | tFst _ a | tSnd _ a | tList a | tNil a | tPrf a => absurd_free a
  | tProd _ a b | tLambda _ a b | tApp _ a b | tEmptyElim a b | tSig _ a b | tRefl a b
  | tSigW _ a b | tPall a b | tPlam a b | tPapp a b => absurd_free a /\ absurd_free b
  | tId a b c | tCons a b c | tProdRec _ _ a b c => absurd_free a /\ absurd_free b /\ absurd_free c
  | tNatElim _ _ a b c d | tPair _ a b c d | tPairW _ a b c d =>
      absurd_free a /\ absurd_free b /\ absurd_free c /\ absurd_free d
  | tListElim _ _ _ a b c d e => absurd_free a /\ absurd_free b /\ absurd_free c /\ absurd_free d /\ absurd_free e
  | tIdElim a b c d e f =>
      absurd_free a /\ absurd_free b /\ absurd_free c /\ absurd_free d /\ absurd_free e /\ absurd_free f
  | tPAbsurd _ _ => False
  end.

Section Erasure.
  Variable R : Modality.
  Variable decode : grade -> M R.

  Definition arg (p : grade) (w : ttm) : ttm := if inE R (decode p) then terased else w.

  Definition natrec_body (gp gq : grade) (s : ttm) : ttm :=
    tapp (tapp (tren (fun x => S (S x)) s) (arg gp (tvar 1))) (arg gq (tvar 0)).

  Definition listrec_body (gp gq gr : grade) (c : ttm) : ttm :=
    tapp (tapp (tapp (tren (fun x => S (S (S x))) c) (arg gp (tvar 2))) (arg gq (tvar 1)))
      (arg gr (tvar 0)).

  Fixpoint ext (t : term) : ttm :=
    match t with
    | tRel x => tvar x
    | tLambda _ _ t => tlam (ext t)
    | tApp p t u => tapp (ext t) (arg p (ext u))
    | tZero => tzero
    | tSucc t => tsucc (ext t)
    | tNatElim gp gq _ hz hs n => tnatrec (ext hz) (natrec_body gp gq (ext hs)) (ext n)
    | tPair p _ _ a b => tprod (arg p (ext a)) (ext b)
    | tFst _ t => tfst (ext t)
    | tSnd _ t => tsnd (ext t)
    | tIdElim _ _ _ hr _ e => tnatrec (ext hr) terased (ext e)
    | tRefl _ _ => tzero
    | tPairW p _ _ a b => tprod (arg p (ext a)) (ext b)
    | tProdRec _ _ _ n u => tprodrec (ext n) (ext u)
    | tNil _ => tlnil
    | tCons _ hd tl => tlcons (ext hd) (ext tl)
    | tListElim gp gq gr _ _ hn hc l => tlistrec (ext hn) (listrec_body gp gq gr (ext hc)) (ext l)
    | tSort _ | tProd _ _ _ | tNat | tEmpty | tEmptyElim _ _ | tSig _ _ _
    | tId _ _ _ | tSigW _ _ _ | tList _ => terased
    | tProp | tPrf _ | tPall _ _ | tPlam _ _ | tPapp _ _ | tPAbsurd _ _ => terased
    end.

  Lemma tren_arg xi p w : tren xi (arg p w) = arg p (tren xi w).
  Proof. unfold arg; destruct (inE R (decode p)); reflexivity. Qed.

  Lemma tsubst_arg s p w : tsubst s (arg p w) = arg p (tsubst s w).
  Proof. unfold arg; destruct (inE R (decode p)); reflexivity. Qed.

  Lemma arg_nE p w : inE R (decode p) = false -> arg p w = w.
  Proof. unfold arg; intros ->; reflexivity. Qed.

  Ltac ihrw := repeat match goal with
    | IH : forall _, ext (_ _ ?t) = _ |- context [ext (_ _ ?t)] => rewrite IH end.

  Lemma ext_ren t : forall ρ, ext (ren_term ρ t) = tren ρ (ext t).
  Proof.
    induction t; intros ρ; cbn; rewrite ?tren_arg; ihrw; try reflexivity.
    all: try (f_equal; apply tren_ext; intros [|[]]; reflexivity).
    - unfold natrec_body. rewrite ?tren_arg, !tren_tren. cbn. reflexivity.
    - unfold listrec_body. rewrite ?tren_arg, !tren_tren. cbn. reflexivity.
  Qed.

  Lemma ext_subst t : forall σ, ext (subst_term σ t) = tsubst (fun x => ext (σ x)) (ext t).
  Proof.
    induction t; intros σ; cbn; rewrite ?tsubst_arg; ihrw; try reflexivity.
    all: try (f_equal; apply tsubst_ext; intros []; cbn; [reflexivity|];
      unfold funcomp; now rewrite ext_ren).
    2:{ f_equal. apply tsubst_ext. intros [|[]]; cbn; [reflexivity|reflexivity|]. now rewrite !ext_ren. }
    - unfold natrec_body. rewrite ?tsubst_arg, tsubst_tren. cbn.
      rewrite tren_tsubst. do 3 f_equal. apply tsubst_ext. intros x. now rewrite tren_tren.
    - unfold listrec_body. rewrite ?tsubst_arg, tsubst_tren. cbn.
      rewrite tren_tsubst. do 4 f_equal. apply tsubst_ext. intros x. now rewrite !tren_tren.
  Qed.

  Corollary ext_beta t a : ext (t[a..]) = tsubst (tcons (ext a) tvar) (ext t).
  Proof. rewrite ext_subst. apply tsubst_ext. intros []; reflexivity. Qed.

  (** The target of [natrec] on a successor applies [hs] to the predecessor and to the
      recursive result. *)
  Lemma natrec_body_step gp gq s z n :
    tsubst (tcons (tnatrec z (natrec_body gp gq s) n) (tcons n tvar)) (natrec_body gp gq s)
    = tapp (tapp s (arg gp n)) (arg gq (tnatrec z (natrec_body gp gq s) n)).
  Proof.
    unfold natrec_body at 2. cbn. rewrite !tsubst_arg, tsubst_tren. cbn.
    now rewrite tsubst_tvar.
  Qed.

  Lemma natrec_body_subst gp gq s w :
    tsubst (tup (tup s)) (natrec_body gp gq w) = natrec_body gp gq (tsubst s w).
  Proof.
    unfold natrec_body. cbn. rewrite !tsubst_arg, tsubst_tren. cbn.
    rewrite tren_tsubst. do 2 f_equal. apply tsubst_ext. intros x. now rewrite tren_tren.
  Qed.

  Lemma ext_natrec_subst gp gq P hz hs n s :
    tsubst s (ext (tNatElim gp gq P hz hs n))
    = tnatrec (tsubst s (ext hz)) (natrec_body gp gq (tsubst s (ext hs))) (tsubst s (ext n)).
  Proof. cbn -[natrec_body]. now rewrite natrec_body_subst. Qed.

  (** The target of [listrec] on a [cons] applies [hc] to the head, the tail and the
      recursive result. *)
  Lemma listrec_body_step gp gq gr c n a l :
    tsubst (tcons (tlistrec n (listrec_body gp gq gr c) l) (tcons l (tcons a tvar)))
      (listrec_body gp gq gr c)
    = tapp (tapp (tapp c (arg gp a)) (arg gq l)) (arg gr (tlistrec n (listrec_body gp gq gr c) l)).
  Proof.
    unfold listrec_body at 2. cbn. rewrite !tsubst_arg, tsubst_tren. cbn.
    now rewrite tsubst_tvar.
  Qed.

  Lemma listrec_body_subst gp gq gr s w :
    tsubst (tup (tup (tup s))) (listrec_body gp gq gr w) = listrec_body gp gq gr (tsubst s w).
  Proof.
    unfold listrec_body. cbn. rewrite !tsubst_arg, tsubst_tren. cbn.
    rewrite tren_tsubst. do 3 f_equal. apply tsubst_ext. intros x. now rewrite !tren_tren.
  Qed.

  Lemma ext_listrec_subst gp gq gr A P hn hc l s :
    tsubst s (ext (tListElim gp gq gr A P hn hc l))
    = tlistrec (tsubst s (ext hn)) (listrec_body gp gq gr (tsubst s (ext hc))) (tsubst s (ext l)).
  Proof. cbn -[listrec_body]. now rewrite listrec_body_subst. Qed.

End Erasure.
