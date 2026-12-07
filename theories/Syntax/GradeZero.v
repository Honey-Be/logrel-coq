(** * LogRel.Syntax.GradeZero: syntax for the grade-0 (irrelevant) positions of stage O.

    - [unliftk k t] decides whether the variable [k] occurs in [t] and, if not, returns the
      [t0] with [t = t0⟨lift_at k⟩] (the variables above [k] moved down by one).
      [unlift := unliftk 0] decides [t = t0⟨↑⟩] (a grade-0 codomain, body or
      second-component type) and [unlift1 := unliftk 1] decides [u = u0⟨upRen ↑⟩] (a
      grade-0 [prodrec] branch).  Soundness, completeness, commutation with renamings and
      substitutions, and the renaming inversions the strengthening proofs need.
    - [term_size], invariant under renaming (the typing checker recurses on unlifted
      subterms, which are not syntactic subterms).
    - [Shaped b t] / [ShapedU b u]: the side conditions of the eliminators at grade 0.
    - [irr_eq t t']: [t] and [t'] are equal except in the argument of a grade-0 application
      and in the first component of a grade-0 pair (strong or weak). *)

From Stdlib Require Import Lia PeanoNat.
From LogRel Require Import Utils AutoSubst.Extra.
From LogRel.Syntax Require Import BasicAst Weakening.

(** ** Skipping a variable *)

(** [lift_at k] skips the variable [k]: [lift_at 0 = ↑] and [lift_at 1 = upRen ↑],
    definitionally. *)
Fixpoint lift_at (k : nat) : nat -> nat :=
  match k with
  | 0 => ↑
  | S k => upRen_term_term (lift_at k)
  end.

(** [drop_at k] is its inverse away from [k]. *)
Definition drop_at (k n : nat) : nat := if Nat.ltb n k then n else Nat.pred n.

Lemma lift_at_val k n : lift_at k n = if Nat.ltb n k then n else S n.
Proof.
  induction k in n |- *.
  - reflexivity.
  - destruct n; [reflexivity|].
    change (S (lift_at k n) = if Nat.ltb (S n) (S k) then S n else S (S n)).
    rewrite IHk. destruct (Nat.ltb_spec n k), (Nat.ltb_spec (S n) (S k)); lia.
Qed.

Lemma lift_at_drop k n : n <> k -> lift_at k (drop_at k n) = n.
Proof.
  intros Hn. rewrite lift_at_val. unfold drop_at.
  destruct (Nat.ltb_spec n k).
  - now rewrite (proj2 (Nat.ltb_lt n k) H).
  - destruct (Nat.ltb_spec (Nat.pred n) k); lia.
Qed.

Lemma drop_at_succ k n : n <> k -> drop_at (S k) (S n) = S (drop_at k n).
Proof.
  intros Hn. unfold drop_at.
  destruct (Nat.ltb_spec n k), (Nat.ltb_spec (S n) (S k)); lia.
Qed.

Lemma drop_at_lift k n : drop_at k (lift_at k n) = n.
Proof.
  rewrite lift_at_val. unfold drop_at.
  destruct (Nat.ltb_spec n k).
  - now rewrite (proj2 (Nat.ltb_lt n k) H).
  - destruct (Nat.ltb_spec (S n) k); lia.
Qed.

Lemma lift_at_neq k n : lift_at k n <> k.
Proof. rewrite lift_at_val; destruct (Nat.ltb_spec n k); lia. Qed.

(** ** Unlifting *)

Fixpoint unliftk (k : nat) (t : term) {struct t} : option term :=
  match t with
  | tRel n => if Nat.eqb n k then None else Some (tRel (drop_at k n))
  | tSort s => Some (tSort s)
  | tProd g A B =>
      match unliftk k A, unliftk (S k) B with
      | Some A', Some B' => Some (tProd g A' B')
      | _, _ => None
      end
  | tLambda g A t =>
      match unliftk k A, unliftk (S k) t with
      | Some A', Some t' => Some (tLambda g A' t')
      | _, _ => None
      end
  | tApp g f a =>
      match unliftk k f, unliftk k a with
      | Some f', Some a' => Some (tApp g f' a')
      | _, _ => None
      end
  | tNat => Some tNat
  | tZero => Some tZero
  | tSucc n =>
      match unliftk k n with
      | Some n' => Some (tSucc n')
      | None => None
      end
  | tNatElim gp gr P hz hs n =>
      match unliftk (S k) P, unliftk k hz, unliftk k hs, unliftk k n with
      | Some P', Some hz', Some hs', Some n' => Some (tNatElim gp gr P' hz' hs' n')
      | _, _, _, _ => None
      end
  | tEmpty => Some tEmpty
  | tEmptyElim P e =>
      match unliftk (S k) P, unliftk k e with
      | Some P', Some e' => Some (tEmptyElim P' e')
      | _, _ => None
      end
  | tSig g A B =>
      match unliftk k A, unliftk (S k) B with
      | Some A', Some B' => Some (tSig g A' B')
      | _, _ => None
      end
  | tPair g A B a b =>
      match unliftk k A, unliftk (S k) B, unliftk k a, unliftk k b with
      | Some A', Some B', Some a', Some b' => Some (tPair g A' B' a' b')
      | _, _, _, _ => None
      end
  | tFst g p =>
      match unliftk k p with
      | Some p' => Some (tFst g p')
      | None => None
      end
  | tSnd g p =>
      match unliftk k p with
      | Some p' => Some (tSnd g p')
      | None => None
      end
  | tId A x y =>
      match unliftk k A, unliftk k x, unliftk k y with
      | Some A', Some x', Some y' => Some (tId A' x' y')
      | _, _, _ => None
      end
  | tRefl A x =>
      match unliftk k A, unliftk k x with
      | Some A', Some x' => Some (tRefl A' x')
      | _, _ => None
      end
  | tIdElim A x P hr y e =>
      match unliftk k A, unliftk k x, unliftk (S (S k)) P, unliftk k hr, unliftk k y,
        unliftk k e with
      | Some A', Some x', Some P', Some hr', Some y', Some e' =>
          Some (tIdElim A' x' P' hr' y' e')
      | _, _, _, _, _, _ => None
      end
  | tSigW g A B =>
      match unliftk k A, unliftk (S k) B with
      | Some A', Some B' => Some (tSigW g A' B')
      | _, _ => None
      end
  | tPairW g A B a b =>
      match unliftk k A, unliftk (S k) B, unliftk k a, unliftk k b with
      | Some A', Some B', Some a', Some b' => Some (tPairW g A' B' a' b')
      | _, _, _, _ => None
      end
  | tProdRec r g C n u =>
      match unliftk (S k) C, unliftk k n, unliftk (S (S k)) u with
      | Some C', Some n', Some u' => Some (tProdRec r g C' n' u')
      | _, _, _ => None
      end
  | tList A =>
      match unliftk k A with
      | Some A' => Some (tList A')
      | None => None
      end
  | tNil A =>
      match unliftk k A with
      | Some A' => Some (tNil A')
      | None => None
      end
  | tCons A hd tl =>
      match unliftk k A, unliftk k hd, unliftk k tl with
      | Some A', Some hd', Some tl' => Some (tCons A' hd' tl')
      | _, _, _ => None
      end
  | tListElim gp gq gr A P hn hc l =>
      match unliftk k A, unliftk (S k) P, unliftk k hn, unliftk k hc, unliftk k l with
      | Some A', Some P', Some hn', Some hc', Some l' =>
          Some (tListElim gp gq gr A' P' hn' hc' l')
      | _, _, _, _, _ => None
      end
  | tProp => Some tProp
  | tPrf P =>
      match unliftk k P with
      | Some P' => Some (tPrf P')
      | None => None
      end
  | tPall A B =>
      match unliftk k A, unliftk (S k) B with
      | Some A', Some B' => Some (tPall A' B')
      | _, _ => None
      end
  | tPlam A t =>
      match unliftk k A, unliftk (S k) t with
      | Some A', Some t' => Some (tPlam A' t')
      | _, _ => None
      end
  | tPapp f a =>
      match unliftk k f, unliftk k a with
      | Some f', Some a' => Some (tPapp f' a')
      | _, _ => None
      end
  | tPAbsurd A e =>
      match unliftk k A, unliftk k e with
      | Some A', Some e' => Some (tPAbsurd A' e')
      | _, _ => None
      end
  end.

(** [unlift t = Some t0] iff [t = t0⟨↑⟩]; [unlift1 u = Some u0] iff [u = u0⟨upRen ↑⟩]. *)
Definition unlift (t : term) : option term := unliftk 0 t.
Definition unlift1 (u : term) : option term := unliftk 1 u.

#[local] Ltac destruct_unliftk H :=
  repeat match type of H with
  | context [unliftk ?k ?t] =>
      let e := fresh "e" in destruct (unliftk k t) eqn:e; try discriminate H
  end.

Lemma unliftk_sound k t t0 : unliftk k t = Some t0 -> t = t0⟨lift_at k⟩.
Proof.
  induction t in k, t0 |- *; cbn [unliftk]; intros H.
  1: {
    destruct (Nat.eqb_spec n k); [discriminate|].
    injection H as <-. cbn. now rewrite lift_at_drop.
  }
  all: destruct_unliftk H; injection H as <-.
  all: repeat match goal with
    | IH : forall k t0, unliftk k ?t = Some t0 -> _, e : unliftk _ ?t = Some _ |- _ =>
        apply IH in e; clear IH
    end.
  all: subst; reflexivity.
Qed.

Lemma unliftk_complete k t0 : unliftk k (t0⟨lift_at k⟩) = Some t0.
Proof.
  change (unliftk k (ren_term (lift_at k) t0) = Some t0).
  induction t0 in k |- *; cbn [ren_term unliftk].
  1: {
    destruct (Nat.eqb_spec (lift_at k n) k) as [e|]; [now apply lift_at_neq in e|].
    now rewrite drop_at_lift.
  }
  all: try change (upRen_term_term (upRen_term_term (lift_at k))) with (lift_at (S (S k))).
  all: try change (upRen_term_term (lift_at k)) with (lift_at (S k)).
  all: repeat match goal with
    | IH : forall k, unliftk k (ren_term (lift_at k) ?t) = Some ?t |- context [unliftk ?k' (ren_term _ ?t)] =>
        rewrite (IH k'); clear IH
    end.
  all: reflexivity.
Qed.

Lemma unliftk_spec k t t0 : unliftk k t = Some t0 <-> t = t0⟨lift_at k⟩.
Proof.
  split; [apply unliftk_sound|].
  intros ->; apply unliftk_complete.
Qed.

Lemma unliftk_None k t : unliftk k t = None -> forall t0, t <> t0⟨lift_at k⟩.
Proof.
  intros H t0 ->. rewrite unliftk_complete in H; discriminate.
Qed.

Lemma unliftk_inj k t t' : t⟨lift_at k⟩ = t'⟨lift_at k⟩ -> t = t'.
Proof.
  intros e. apply (f_equal (unliftk k)) in e.
  rewrite !unliftk_complete in e. now injection e.
Qed.

(** *** Commutation with renamings *)

(** [ξ] sends [k] (and only [k]) to [k'], and [ξ'] is [ξ] seen through [drop_at]. *)
Record unlift_ren_ok (k k' : nat) (ξ ξ' : nat -> nat) := {
  urok_hit : forall n, ξ n = k' <-> n = k ;
  urok_comm : forall n, n <> k -> ξ' (drop_at k n) = drop_at k' (ξ n)
}.

Lemma unlift_ren_ok_up k k' ξ ξ' :
  unlift_ren_ok k k' ξ ξ' ->
  unlift_ren_ok (S k) (S k') (upRen_term_term ξ) (upRen_term_term ξ').
Proof.
  intros [Hhit Hcomm]; split.
  - intros [|n]; cbn; [split; discriminate|].
    unfold funcomp. split.
    + intros e. f_equal. apply Hhit. now injection e.
    + intros e. injection e as e. f_equal. now apply Hhit.
  - intros [|n] Hn; cbn; [reflexivity|].
    assert (n <> k) by congruence.
    assert (ξ n <> k') by (intros e; now apply Hhit in e).
    rewrite (drop_at_succ k n) by assumption. cbn. unfold funcomp.
    rewrite (drop_at_succ k' (ξ n)) by assumption.
    now rewrite Hcomm.
Qed.

Lemma unliftk_ren k k' ξ ξ' t :
  unlift_ren_ok k k' ξ ξ' ->
  unliftk k' (t⟨ξ⟩) = option_map (ren_term ξ') (unliftk k t).
Proof.
  change (unlift_ren_ok k k' ξ ξ' -> unliftk k' (ren_term ξ t) = option_map (ren_term ξ') (unliftk k t)).
  induction t in k, k', ξ, ξ' |- *; intros Hok; cbn [ren_term unliftk].
  1: {
    destruct Hok as [Hhit Hcomm].
    destruct (Nat.eqb_spec n k) as [->|Hn].
    - now rewrite (proj2 (Nat.eqb_eq _ _) (proj2 (Hhit k) eq_refl)).
    - destruct (Nat.eqb_spec (ξ n) k') as [e|].
      + now apply Hhit in e.
      + cbn. now rewrite Hcomm.
  }
  all: repeat match goal with
    | IH : forall k k' ξ ξ', unlift_ren_ok k k' ξ ξ' -> unliftk k' (ren_term ξ ?t) = _
      |- context [unliftk _ (ren_term _ ?t)] =>
        first
        [ rewrite (IH _ _ _ _ Hok)
        | rewrite (IH _ _ _ _ (unlift_ren_ok_up _ _ _ _ Hok))
        | rewrite (IH _ _ _ _ (unlift_ren_ok_up _ _ _ _ (unlift_ren_ok_up _ _ _ _ Hok))) ];
        clear IH
    end.
  all: repeat match goal with |- context [unliftk ?k ?t] => destruct (unliftk k t) end.
  all: reflexivity.
Qed.

Lemma unlift_ren_ok_shift k : unlift_ren_ok k (S k) ↑ ↑.
Proof.
  split.
  - intros n; cbn; split; [intros e; now injection e|now intros ->].
  - intros n Hn. cbn. now rewrite drop_at_succ.
Qed.

Lemma unliftk_shift k t : unliftk (S k) (t⟨↑⟩) = option_map (ren_term ↑) (unliftk k t).
Proof. apply unliftk_ren, unlift_ren_ok_shift. Qed.

(** *** Commutation with substitutions *)

(** [σ] sends [k] to the variable [k'], and every other variable to a term without [k']
    that [σ'] describes through [drop_at]. *)
Record unlift_subst_ok (k k' : nat) (σ σ' : nat -> term) := {
  usok_hit : σ k = tRel k' ;
  usok_comm : forall n, n <> k -> unliftk k' (σ n) = Some (σ' (drop_at k n))
}.

Lemma unlift_subst_ok_up k k' σ σ' :
  unlift_subst_ok k k' σ σ' ->
  unlift_subst_ok (S k) (S k') (up_term_term σ) (up_term_term σ').
Proof.
  intros [Hhit Hcomm]; split.
  - cbn. unfold funcomp. now rewrite Hhit.
  - intros [|n] Hn; cbn.
    + reflexivity.
    + assert (n <> k) by congruence.
      rewrite drop_at_succ by assumption. cbn. unfold funcomp.
      rewrite unliftk_shift, Hcomm by assumption. reflexivity.
Qed.

Lemma unliftk_subst k k' σ σ' t :
  unlift_subst_ok k k' σ σ' ->
  unliftk k' (t[σ]) = option_map (subst_term σ') (unliftk k t).
Proof.
  change (unlift_subst_ok k k' σ σ' -> unliftk k' (subst_term σ t) = option_map (subst_term σ') (unliftk k t)).
  induction t in k, k', σ, σ' |- *; intros Hok; cbn [subst_term unliftk].
  1: {
    destruct Hok as [Hhit Hcomm].
    destruct (Nat.eqb_spec n k) as [->|Hn].
    - rewrite Hhit; cbn. now rewrite Nat.eqb_refl.
    - now rewrite Hcomm.
  }
  all: repeat match goal with
    | IH : forall k k' σ σ', unlift_subst_ok k k' σ σ' -> unliftk k' (subst_term σ ?t) = _
      |- context [unliftk _ (subst_term _ ?t)] =>
        first
        [ rewrite (IH _ _ _ _ Hok)
        | rewrite (IH _ _ _ _ (unlift_subst_ok_up _ _ _ _ Hok))
        | rewrite (IH _ _ _ _ (unlift_subst_ok_up _ _ _ _ (unlift_subst_ok_up _ _ _ _ Hok))) ];
        clear IH
    end.
  all: repeat match goal with |- context [unliftk ?k ?t] => destruct (unliftk k t) end.
  all: reflexivity.
Qed.

(** *** [unlift] and [unlift1] *)

Lemma unlift_sound {t t0} : unlift t = Some t0 -> t = t0⟨↑⟩.
Proof. apply (unliftk_sound 0). Qed.

Lemma unlift_complete t0 : unlift t0⟨↑⟩ = Some t0.
Proof. apply (unliftk_complete 0). Qed.

Lemma unlift_spec t t0 : unlift t = Some t0 <-> t = t0⟨↑⟩.
Proof. apply (unliftk_spec 0). Qed.

Lemma unlift_None {t} : unlift t = None -> forall t0, t <> t0⟨↑⟩.
Proof. apply (unliftk_None 0). Qed.

Lemma unlift1_sound {u u0} : unlift1 u = Some u0 -> u = u0⟨upRen_term_term ↑⟩.
Proof. apply (unliftk_sound 1). Qed.

Lemma unlift1_complete u0 : unlift1 u0⟨upRen_term_term ↑⟩ = Some u0.
Proof. apply (unliftk_complete 1). Qed.

Lemma unlift1_spec u u0 : unlift1 u = Some u0 <-> u = u0⟨upRen_term_term ↑⟩.
Proof. apply (unliftk_spec 1). Qed.

Lemma unlift1_None {u} : unlift1 u = None -> forall u0, u <> u0⟨upRen_term_term ↑⟩.
Proof. apply (unliftk_None 1). Qed.

(** Deciding the shapes. *)
Definition unlift_dec (t : term) : (∑ t0, t = t0⟨↑⟩) + (forall t0, t <> t0⟨↑⟩) :=
  match unlift t as o return unlift t = o -> _ with
  | Some t0 => fun e => inl (t0; unlift_sound e)
  | None => fun e => inr (unlift_None e)
  end eq_refl.

Definition unlift1_dec (u : term) :
  (∑ u0, u = u0⟨upRen_term_term ↑⟩) + (forall u0, u <> u0⟨upRen_term_term ↑⟩) :=
  match unlift1 u as o return unlift1 u = o -> _ with
  | Some u0 => fun e => inl (u0; unlift1_sound e)
  | None => fun e => inr (unlift1_None e)
  end eq_refl.

Lemma unlift_ren_ok_0 (ρ : nat -> nat) : unlift_ren_ok 0 0 (upRen_term_term ρ) ρ.
Proof.
  split.
  - intros [|n]; cbv [upRen_term_term up_ren scons funcomp shift]; split; congruence.
  - intros [|n] Hn; [congruence|]. reflexivity.
Qed.

Lemma unlift_ren_ok_1 (ρ : nat -> nat) :
  unlift_ren_ok 1 1 (upRen_term_term (upRen_term_term ρ)) (upRen_term_term ρ).
Proof.
  split.
  - intros [|[|n]]; cbv [upRen_term_term up_ren scons funcomp shift]; split; congruence.
  - intros [|[|n]] Hn; [reflexivity|congruence|reflexivity].
Qed.

(** Renaming commutes with unlifting: [unlift (t⟨upRen ρ⟩) = option_map (ren ρ) (unlift t)],
    for every renaming [ρ] (injective or not). *)
Lemma unlift_ren t (ρ : nat -> nat) :
  unlift t⟨upRen_term_term ρ⟩ = option_map (ren_term ρ) (unlift t).
Proof. apply unliftk_ren, unlift_ren_ok_0. Qed.

Lemma unlift1_ren u (ρ : nat -> nat) :
  unlift1 u⟨upRen_term_term (upRen_term_term ρ)⟩ =
  option_map (ren_term (upRen_term_term ρ)) (unlift1 u).
Proof. apply unliftk_ren, unlift_ren_ok_1. Qed.

Lemma unlift_subst_ok_0 (σ : nat -> term) : unlift_subst_ok 0 0 (up_term_term σ) σ.
Proof.
  split; [reflexivity|].
  intros [|n] Hn; [congruence|].
  cbn. unfold funcomp. apply (unliftk_complete 0).
Qed.

Lemma unlift_subst_ok_1 (σ : nat -> term) :
  unlift_subst_ok 1 1 (up_term_term (up_term_term σ)) (up_term_term σ).
Proof.
  split; [reflexivity|].
  intros [|[|n]] Hn; [reflexivity|congruence|].
  cbn. unfold funcomp.
  replace (ren_term ↑ (ren_term ↑ (σ n))) with ((ren_term ↑ (σ n))⟨lift_at 1⟩)
    by (cbn; now asimpl).
  apply unliftk_complete.
Qed.

Lemma unlift_subst t (σ : nat -> term) :
  unlift t[up_term_term σ] = option_map (subst_term σ) (unlift t).
Proof. apply unliftk_subst, unlift_subst_ok_0. Qed.

Lemma unlift1_subst u (σ : nat -> term) :
  unlift1 u[up_term_term (up_term_term σ)] =
  option_map (subst_term (up_term_term σ)) (unlift1 u).
Proof. apply unliftk_subst, unlift_subst_ok_1. Qed.

(** *** Renaming inversions (for strengthening) *)

Lemma shift_ren_inv {t0 t} (ρ : nat -> nat) :
  t0⟨↑⟩ = t⟨upRen_term_term ρ⟩ -> ∑ t1, t = t1⟨↑⟩ × t0 = t1⟨ρ⟩.
Proof.
  intros e.
  pose proof (unlift_ren t ρ) as H.
  rewrite <- e, unlift_complete in H.
  destruct (unlift t) as [t1|] eqn:Ht; [|discriminate].
  injection H as ->.
  exists t1; split; [now apply unlift_sound|reflexivity].
Qed.

Lemma upshift_ren_inv {u0 u} (ρ : nat -> nat) :
  u0⟨upRen_term_term ↑⟩ = u⟨upRen_term_term (upRen_term_term ρ)⟩ ->
  ∑ u1, u = u1⟨upRen_term_term ↑⟩ × u0 = u1⟨upRen_term_term ρ⟩.
Proof.
  intros e.
  pose proof (unlift1_ren u ρ) as H.
  rewrite <- e, unlift1_complete in H.
  destruct (unlift1 u) as [u1|] eqn:Hu; [|discriminate].
  injection H as ->.
  exists u1; split; [now apply unlift1_sound|reflexivity].
Qed.

Lemma shift_subst_inv {t0 t} (σ : nat -> term) :
  t0⟨↑⟩ = t[up_term_term σ] -> ∑ t1, t = t1⟨↑⟩ × t0 = t1[σ].
Proof.
  intros e.
  pose proof (unlift_subst t σ) as H.
  rewrite <- e, unlift_complete in H.
  destruct (unlift t) as [t1|] eqn:Ht; [|discriminate].
  injection H as ->.
  exists t1; split; [now apply unlift_sound|reflexivity].
Qed.

Lemma upshift_subst_inv {u0 u} (σ : nat -> term) :
  u0⟨upRen_term_term ↑⟩ = u[up_term_term (up_term_term σ)] ->
  ∑ u1, u = u1⟨upRen_term_term ↑⟩ × u0 = u1[up_term_term σ].
Proof.
  intros e.
  pose proof (unlift1_subst u σ) as H.
  rewrite <- e, unlift1_complete in H.
  destruct (unlift1 u) as [u1|] eqn:Hu; [|discriminate].
  injection H as ->.
  exists u1; split; [now apply unlift1_sound|reflexivity].
Qed.

Lemma wk_shift_inv {Γ Δ A t0 t} (ρ : Δ ≤ Γ) :
  t0⟨↑⟩ = t⟨wk_up A ρ⟩ -> ∑ t1, t = t1⟨↑⟩ × t0 = t1⟨ρ⟩.
Proof. apply (shift_ren_inv (wk_to_ren ρ)). Qed.

Lemma wk_upshift_inv {Γ Δ A B u0 u} (ρ : Δ ≤ Γ) :
  u0⟨upRen_term_term ↑⟩ = u⟨wk_up B (wk_up A ρ)⟩ ->
  ∑ u1, u = u1⟨upRen_term_term ↑⟩ × u0 = u1⟨upRen_term_term ρ⟩.
Proof. apply (upshift_ren_inv (wk_to_ren ρ)). Qed.

(** ** Size of terms *)

(** The typing checker recurses, at grade 0, on [unlift]ed bodies and codomains, which
    are not syntactic subterms; [term_size] is the measure it can use instead. *)
Fixpoint term_size (t : term) : nat :=
  match t with
  | tRel _ | tSort _ | tNat | tZero | tEmpty | tProp => 1
  | tSucc u | tFst _ u | tSnd _ u | tList u | tNil u | tPrf u => S (term_size u)
  | tProd _ A B | tLambda _ A B | tApp _ A B | tEmptyElim A B | tSig _ A B | tRefl A B
  | tSigW _ A B | tPall A B | tPlam A B | tPapp A B | tPAbsurd A B =>
      S (term_size A + term_size B)
  | tId A B C | tCons A B C | tProdRec _ _ A B C =>
      S (term_size A + term_size B + term_size C)
  | tNatElim _ _ A B C D | tPair _ A B C D | tPairW _ A B C D =>
      S (term_size A + term_size B + term_size C + term_size D)
  | tListElim _ _ _ A B C D E =>
      S (term_size A + term_size B + term_size C + term_size D + term_size E)
  | tIdElim A B C D E F =>
      S (term_size A + term_size B + term_size C + term_size D + term_size E + term_size F)
  end.

Lemma term_size_pos t : 0 < term_size t.
Proof. destruct t; cbn; lia. Qed.

Lemma term_size_ren t (ρ : nat -> nat) : term_size t⟨ρ⟩ = term_size t.
Proof.
  change (term_size (ren_term ρ t) = term_size t).
  induction t in ρ |- *; cbn [ren_term term_size]; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4,
    ?IHt5, ?IHt6; reflexivity.
Qed.

Lemma term_size_wk {Γ Δ} t (ρ : Δ ≤ Γ) : term_size t⟨ρ⟩ = term_size t.
Proof. apply term_size_ren. Qed.

Lemma unliftk_size {k t t0} : unliftk k t = Some t0 -> term_size t0 = term_size t.
Proof. intros ->%unliftk_sound. now rewrite term_size_ren. Qed.

Lemma unlift_size {t t0} : unlift t = Some t0 -> term_size t0 = term_size t.
Proof. apply unliftk_size. Qed.

Lemma unlift1_size {u u0} : unlift1 u = Some u0 -> term_size u0 = term_size u.
Proof. apply unliftk_size. Qed.

(** ** Shape side conditions *)

(** [Shaped b t]: when [b] holds, [t] does not use its last variable.  It is the side
    condition on the motive of [natElim] (with [b := is0 gp]) and of [listElim] (with
    [b := is0 gp || is0 gq]); [ShapedU b u] is the side condition on a [prodrec] branch
    (with [b := is0 gr]: the branch does not use the first component).  Both are
    non-recursive, so they can be premises of the typing rules. *)
Definition Shaped (b : bool) (t : term) : Type := b = true -> ∑ t0, t = t0⟨↑⟩.
Definition ShapedU (b : bool) (u : term) : Type :=
  b = true -> ∑ u0, u = u0⟨upRen_term_term ↑⟩.

Lemma Shaped_false t : Shaped false t.
Proof. intros e; discriminate e. Qed.

Lemma ShapedU_false u : ShapedU false u.
Proof. intros e; discriminate e. Qed.

Lemma Shaped_shift b t0 : Shaped b t0⟨↑⟩.
Proof. intros _; now exists t0. Qed.

Lemma ShapedU_shift b u0 : ShapedU b u0⟨upRen_term_term ↑⟩.
Proof. intros _; now exists u0. Qed.

Lemma Shaped_true {t} : Shaped true t -> ∑ t0, t = t0⟨↑⟩.
Proof. intros H; now apply H. Qed.

Lemma ShapedU_true {u} : ShapedU true u -> ∑ u0, u = u0⟨upRen_term_term ↑⟩.
Proof. intros H; now apply H. Qed.

Lemma Shaped_weaken {b b' t} : (b' = true -> b = true) -> Shaped b t -> Shaped b' t.
Proof. intros Hb H e; now apply H, Hb. Qed.

Lemma Shaped_orb_l {b b' t} : Shaped (b || b') t -> Shaped b t.
Proof. apply Shaped_weaken; intros ->; reflexivity. Qed.

Lemma Shaped_orb_r {b b' t} : Shaped (b || b') t -> Shaped b' t.
Proof. apply Shaped_weaken; intros ->; now destruct b. Qed.

(** Decidability, through [unlift]/[unlift1]. *)

Lemma Shaped_unlift b t : Shaped b t -> b = true -> ∑ t0, unlift t = Some t0.
Proof.
  intros H e. destruct (H e) as [t0 ->]. exists t0. apply unlift_complete.
Qed.

Definition Shaped_dec (b : bool) (t : term) : Shaped b t + (Shaped b t -> False).
Proof.
  destruct b; [|left; apply Shaped_false].
  destruct (unlift_dec t) as [H|H].
  - left; intros _; exact H.
  - right; intros H'. destruct (H' eq_refl) as [t0 e]. exact (H t0 e).
Defined.

Definition ShapedU_dec (b : bool) (u : term) : ShapedU b u + (ShapedU b u -> False).
Proof.
  destruct b; [|left; apply ShapedU_false].
  destruct (unlift1_dec u) as [H|H].
  - left; intros _; exact H.
  - right; intros H'. destruct (H' eq_refl) as [u0 e]. exact (H u0 e).
Defined.

(** Stability under renaming and substitution, in both directions. *)

Lemma Shaped_ren {b t} (ρ : nat -> nat) : Shaped b t -> Shaped b t⟨upRen_term_term ρ⟩.
Proof.
  intros H e. destruct (H e) as [t0 ->].
  exists t0⟨ρ⟩. apply shift_upRen_eq.
Qed.

Lemma Shaped_ren_inv {b t} (ρ : nat -> nat) : Shaped b t⟨upRen_term_term ρ⟩ -> Shaped b t.
Proof.
  intros H e. destruct (H e) as [t0 e'].
  destruct (shift_ren_inv ρ (eq_sym e')) as [t1 [-> _]].
  now exists t1.
Qed.

Lemma Shaped_subst {b t} (σ : nat -> term) : Shaped b t -> Shaped b t[up_term_term σ].
Proof.
  intros H e. destruct (H e) as [t0 ->].
  exists t0[σ]. apply shift_up_eq.
Qed.

Lemma Shaped_subst_inv {b t} (σ : nat -> term) : Shaped b t[up_term_term σ] -> Shaped b t.
Proof.
  intros H e. destruct (H e) as [t0 e'].
  destruct (shift_subst_inv σ (eq_sym e')) as [t1 [-> _]].
  now exists t1.
Qed.

Lemma ShapedU_ren {b u} (ρ : nat -> nat) :
  ShapedU b u -> ShapedU b u⟨upRen_term_term (upRen_term_term ρ)⟩.
Proof.
  intros H e. destruct (H e) as [u0 ->].
  exists u0⟨upRen_term_term ρ⟩. apply upshift_upRen_eq.
Qed.

Lemma ShapedU_ren_inv {b u} (ρ : nat -> nat) :
  ShapedU b u⟨upRen_term_term (upRen_term_term ρ)⟩ -> ShapedU b u.
Proof.
  intros H e. destruct (H e) as [u0 e'].
  destruct (upshift_ren_inv ρ (eq_sym e')) as [u1 [-> _]].
  now exists u1.
Qed.

Lemma ShapedU_subst {b u} (σ : nat -> term) :
  ShapedU b u -> ShapedU b u[up_term_term (up_term_term σ)].
Proof.
  intros H e. destruct (H e) as [u0 ->].
  exists u0[up_term_term σ]. apply upshift_up_eq.
Qed.

Lemma ShapedU_subst_inv {b u} (σ : nat -> term) :
  ShapedU b u[up_term_term (up_term_term σ)] -> ShapedU b u.
Proof.
  intros H e. destruct (H e) as [u0 e'].
  destruct (upshift_subst_inv σ (eq_sym e')) as [u1 [-> _]].
  now exists u1.
Qed.

Lemma Shaped_wk {Γ Δ b t A} (ρ : Δ ≤ Γ) : Shaped b t -> Shaped b t⟨wk_up A ρ⟩.
Proof. apply (Shaped_ren (wk_to_ren ρ)). Qed.

Lemma ShapedU_wk {Γ Δ b u A B} (ρ : Δ ≤ Γ) : ShapedU b u -> ShapedU b u⟨wk_up B (wk_up A ρ)⟩.
Proof. apply (ShapedU_ren (wk_to_ren ρ)). Qed.

(** At a [Shaped] motive the instances do not depend on the instantiated variable. *)
Lemma Shaped_subst1_irr {t} a a' : Shaped true t -> t[a..] = t[a'..].
Proof.
  intros H. destruct (H eq_refl) as [t0 ->].
  now rewrite !shift_one_eq.
Qed.

Lemma ShapedU_beta_irr {u} a a' b : ShapedU true u -> u[b .: a..] = u[b .: a'..].
Proof.
  intros H. destruct (H eq_refl) as [u0 ->].
  now rewrite !upshift_beta.
Qed.

(** ** Equality up to irrelevant positions *)

(** [irr_eq t t']: [t] and [t'] have the same structure, except that the argument of a
    grade-0 application ([tApp g f a] with [is0 g = true]) and the first component of a
    grade-0 pair ([tPair g A B a b], [tPairW g A B a b] with [is0 g = true]) are
    unconstrained.  Everything else, including type annotations and the irrelevant
    positions' surroundings, is related by [irr_eq] again.  The irrelevance theorem (stage
    O, C8) states that typable [irr_eq]-related terms are convertible. *)
Inductive irr_eq : term -> term -> Type :=
  | ieRel n : irr_eq (tRel n) (tRel n)
  | ieSort s : irr_eq (tSort s) (tSort s)
  | ieProd g A A' B B' : irr_eq A A' -> irr_eq B B' -> irr_eq (tProd g A B) (tProd g A' B')
  | ieLambda g A A' t t' :
      irr_eq A A' -> irr_eq t t' -> irr_eq (tLambda g A t) (tLambda g A' t')
  | ieApp g f f' a a' : irr_eq f f' -> irr_eq a a' -> irr_eq (tApp g f a) (tApp g f' a')
  | ieApp0 g f f' a a' : is0 g = true -> irr_eq f f' -> irr_eq (tApp g f a) (tApp g f' a')
  | ieNat : irr_eq tNat tNat
  | ieZero : irr_eq tZero tZero
  | ieSucc n n' : irr_eq n n' -> irr_eq (tSucc n) (tSucc n')
  | ieNatElim gp gr P P' hz hz' hs hs' n n' :
      irr_eq P P' -> irr_eq hz hz' -> irr_eq hs hs' -> irr_eq n n' ->
      irr_eq (tNatElim gp gr P hz hs n) (tNatElim gp gr P' hz' hs' n')
  | ieEmpty : irr_eq tEmpty tEmpty
  | ieEmptyElim P P' e e' :
      irr_eq P P' -> irr_eq e e' -> irr_eq (tEmptyElim P e) (tEmptyElim P' e')
  | ieSig g A A' B B' : irr_eq A A' -> irr_eq B B' -> irr_eq (tSig g A B) (tSig g A' B')
  | iePair g A A' B B' a a' b b' :
      irr_eq A A' -> irr_eq B B' -> irr_eq a a' -> irr_eq b b' ->
      irr_eq (tPair g A B a b) (tPair g A' B' a' b')
  | iePair0 g A A' B B' a a' b b' :
      is0 g = true -> irr_eq A A' -> irr_eq B B' -> irr_eq b b' ->
      irr_eq (tPair g A B a b) (tPair g A' B' a' b')
  | ieFst g p p' : irr_eq p p' -> irr_eq (tFst g p) (tFst g p')
  | ieSnd g p p' : irr_eq p p' -> irr_eq (tSnd g p) (tSnd g p')
  | ieId A A' x x' y y' :
      irr_eq A A' -> irr_eq x x' -> irr_eq y y' -> irr_eq (tId A x y) (tId A' x' y')
  | ieRefl A A' x x' : irr_eq A A' -> irr_eq x x' -> irr_eq (tRefl A x) (tRefl A' x')
  | ieIdElim A A' x x' P P' hr hr' y y' e e' :
      irr_eq A A' -> irr_eq x x' -> irr_eq P P' -> irr_eq hr hr' -> irr_eq y y' ->
      irr_eq e e' -> irr_eq (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e')
  | ieSigW g A A' B B' : irr_eq A A' -> irr_eq B B' -> irr_eq (tSigW g A B) (tSigW g A' B')
  | iePairW g A A' B B' a a' b b' :
      irr_eq A A' -> irr_eq B B' -> irr_eq a a' -> irr_eq b b' ->
      irr_eq (tPairW g A B a b) (tPairW g A' B' a' b')
  | iePairW0 g A A' B B' a a' b b' :
      is0 g = true -> irr_eq A A' -> irr_eq B B' -> irr_eq b b' ->
      irr_eq (tPairW g A B a b) (tPairW g A' B' a' b')
  | ieProdRec r g C C' n n' u u' :
      irr_eq C C' -> irr_eq n n' -> irr_eq u u' ->
      irr_eq (tProdRec r g C n u) (tProdRec r g C' n' u')
  | ieList A A' : irr_eq A A' -> irr_eq (tList A) (tList A')
  | ieNil A A' : irr_eq A A' -> irr_eq (tNil A) (tNil A')
  | ieCons A A' hd hd' tl tl' :
      irr_eq A A' -> irr_eq hd hd' -> irr_eq tl tl' -> irr_eq (tCons A hd tl) (tCons A' hd' tl')
  | ieListElim gp gq gr A A' P P' hn hn' hc hc' l l' :
      irr_eq A A' -> irr_eq P P' -> irr_eq hn hn' -> irr_eq hc hc' -> irr_eq l l' ->
      irr_eq (tListElim gp gq gr A P hn hc l) (tListElim gp gq gr A' P' hn' hc' l')
  | ieProp : irr_eq tProp tProp
  | iePrf P P' : irr_eq P P' -> irr_eq (tPrf P) (tPrf P')
  | iePall A A' B B' : irr_eq A A' -> irr_eq B B' -> irr_eq (tPall A B) (tPall A' B')
  | iePlam A A' t t' : irr_eq A A' -> irr_eq t t' -> irr_eq (tPlam A t) (tPlam A' t')
  | iePapp f f' a a' : irr_eq f f' -> irr_eq a a' -> irr_eq (tPapp f a) (tPapp f' a')
  | iePAbsurd A A' e e' : irr_eq A A' -> irr_eq e e' -> irr_eq (tPAbsurd A e) (tPAbsurd A' e').

#[local] Ltac irr_constructor :=
  first
  [ solve [ eapply ieApp0; eauto ]
  | solve [ eapply iePair0; eauto ]
  | solve [ eapply iePairW0; eauto ]
  | solve [ econstructor; eauto ] ].

Lemma irr_eq_refl t : irr_eq t t.
Proof. induction t; now econstructor. Qed.

Lemma irr_eq_eq {t t'} : t = t' -> irr_eq t t'.
Proof. intros ->; apply irr_eq_refl. Qed.

Lemma irr_eq_sym {t t'} : irr_eq t t' -> irr_eq t' t.
Proof. induction 1; irr_constructor. Qed.

Lemma irr_eq_trans {t t' t''} : irr_eq t t' -> irr_eq t' t'' -> irr_eq t t''.
Proof.
  intros H; induction H in t'' |- *; intros H'; inversion H'; subst; irr_constructor.
Qed.

Lemma irr_eq_ren {t t'} (ρ : nat -> nat) : irr_eq t t' -> irr_eq t⟨ρ⟩ t'⟨ρ⟩.
Proof.
  intros H.
  change (irr_eq (ren_term ρ t) (ren_term ρ t')).
  induction H in ρ |- *; cbn [ren_term]; irr_constructor.
Qed.

Lemma irr_eq_up {σ τ : nat -> term} :
  (forall n, irr_eq (σ n) (τ n)) -> forall n, irr_eq (up_term_term σ n) (up_term_term τ n).
Proof.
  intros H [|n]; cbn; [constructor|].
  unfold funcomp. now apply irr_eq_ren.
Qed.

Lemma irr_eq_subst {t t'} (σ τ : nat -> term) :
  irr_eq t t' -> (forall n, irr_eq (σ n) (τ n)) -> irr_eq t[σ] t'[τ].
Proof.
  intros H.
  change ((forall n, irr_eq (σ n) (τ n)) -> irr_eq (subst_term σ t) (subst_term τ t')).
  induction H in σ, τ |- *; intros Hστ; cbn [subst_term].
  all: try solve [apply Hστ].
  all: pose proof (irr_eq_up Hστ); pose proof (irr_eq_up (irr_eq_up Hστ)).
  all: irr_constructor.
Qed.

Lemma irr_eq_subst1 {t t' a a'} : irr_eq t t' -> irr_eq a a' -> irr_eq t[a..] t'[a'..].
Proof.
  intros Ht Ha. apply irr_eq_subst; tea.
  intros [|n]; cbn; [assumption|constructor].
Qed.

(** Grade-0 positions are irrelevant: changing them gives [irr_eq] terms. *)
Lemma irr_eq_app0 {g f a a'} : is0 g = true -> irr_eq (tApp g f a) (tApp g f a').
Proof. intros; apply ieApp0; tea; apply irr_eq_refl. Qed.

Lemma irr_eq_pair0 {g A B a a' b} :
  is0 g = true -> irr_eq (tPair g A B a b) (tPair g A B a' b).
Proof. intros; apply iePair0; tea; apply irr_eq_refl. Qed.

Lemma irr_eq_pairW0 {g A B a a' b} :
  is0 g = true -> irr_eq (tPairW g A B a b) (tPairW g A B a' b).
Proof. intros; apply iePairW0; tea; apply irr_eq_refl. Qed.

(** ** Examples *)

(** [unlift] computes: a codomain that does not use its variable is unlifted, variables above
    it move down, and a use of the variable (even in a grade-0 argument) is rejected. *)
Example unlift_example_prod :
  unlift (tProd 0 tNat (tApp 1 (tRel 2) (tRel 0))) = Some (tProd 0 tNat (tApp 1 (tRel 1) (tRel 0))).
Proof. reflexivity. Qed.

Example unlift_example_var : unlift (tRel 0) = None.
Proof. reflexivity. Qed.

Example unlift_example_app0 : unlift (tApp 0 (tRel 1) (tRel 0)) = None.
Proof. reflexivity. Qed.

Example unlift1_example : unlift1 (tPair 1 tNat tNat (tRel 0) (tRel 2)) = Some (tPair 1 tNat tNat (tRel 0) (tRel 1)).
Proof. reflexivity. Qed.

Example unlift1_example_none : unlift1 (tSucc (tRel 1)) = None.
Proof. reflexivity. Qed.
