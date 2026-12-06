(** * LogRel.Syntax.ObsSubst: substitutions commute with the reducts of observational equality
    (stage OB), as renamings do ([UntypedReduction]). *)
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Context NormalForms Weakening UntypedReduction.

Create HintDb obs_subst.
#[global] Hint Rewrite pAnd_subst pFst_subst pSnd_subst pImp_subst pIff_subst : obs_subst.

Ltac obs_sleaf := first [reflexivity | (asimpl; reflexivity) | (asimpl; unfold funcomp; cbn; asimpl; reflexivity)
  | (asimpl; repeat progress (cbn; autorewrite with obs_subst); asimpl; reflexivity)
  | (asimpl; repeat progress (cbn; autorewrite with obs_subst); asimpl; unfold funcomp; cbn; asimpl; reflexivity)].

Ltac obs_sleaf2 := asimpl; rewrite ?rinstInst'_term; try reflexivity; eapply ext_term; intros [|n];
  cbn; unfold funcomp; first [reflexivity | (asimpl; reflexivity) | (rewrite ?rinstInst'_term; reflexivity)
  | (asimpl; rewrite ?rinstInst'_term; reflexivity)].

Lemma shift_up_subst t σ : t⟨↑⟩[up_term_term σ] = t[σ]⟨↑⟩. Proof. now asimpl. Qed.
Lemma scons_shift_up B c σ :
  B[c .: ↑ >> tRel][up_term_term σ] = B[up_term_term σ][c[up_term_term σ] .: ↑ >> tRel].
Proof. asimpl. apply ext_term; intros [|n]; cbn; [reflexivity|]. unfold funcomp. now rewrite rinstInst'_term. Qed.

Ltac obs_scongr := repeat (match goal with
  | |- ?B[_] = ?B[_] => f_equal
  | |- scons _ ?τ = scons _ ?τ => f_equal
  end; obs_congr).
Ltac obs_sleaf3 := rewrite ?scons_shift_up; obs_congr; obs_scongr; cbn; obs_congr;
  rewrite ?shift_up_subst; autorewrite with obs_subst; cbn; reflexivity.

Ltac obs_sleaf4 := asimpl; apply ext_term; intros [|[|n]]; cbn; unfold funcomp; asimpl; try reflexivity;
  rewrite ?rinstInst'_term; asimpl; try reflexivity; unfold funcomp; rewrite ?rinstInst'_term; reflexivity.

Ltac obs_subst_tac := repeat progress (cbn; autorewrite with obs_subst); obs_congr;
  first [obs_sleaf|obs_sleaf2|obs_sleaf3|obs_sleaf4].

Lemma eqSym_subst σ A a b e : (eqSym A a b e)[σ] = eqSym A[σ] a[σ] b[σ] e[σ].
Proof. unfold eqSym; obs_subst_tac. Qed.
#[global] Hint Rewrite eqSym_subst : obs_subst.

Lemma eqTrans_subst σ A a b c e1 e2 :
  (eqTrans A a b c e1 e2)[σ] = eqTrans A[σ] a[σ] b[σ] c[σ] e1[σ] e2[σ].
Proof. unfold eqTrans; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTrans_subst : obs_subst.

Lemma eqAp_subst σ A B a b f e :
  (eqAp A B a b f e)[σ] = eqAp A[σ] B[σ] a[σ] b[σ] f[up_term_term σ] e[σ].
Proof. unfold eqAp; obs_subst_tac. Qed.
#[global] Hint Rewrite eqAp_subst : obs_subst.

Lemma eqTyAp_subst σ A a b B e :
  (eqTyAp A a b B e)[σ] = eqTyAp A[σ] a[σ] b[σ] B[up_term_term σ] e[σ].
Proof. unfold eqTyAp; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTyAp_subst : obs_subst.

Lemma eqTyPiRest_subst σ A B A' B' :
  (eqTyPiRest A B A' B')[σ] = eqTyPiRest A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ].
Proof. unfold eqTyPiRest; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTyPiRest_subst : obs_subst.

Lemma eqTyPi_subst σ A B A' B' :
  (eqTyPi A B A' B')[σ] = eqTyPi A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ].
Proof. unfold eqTyPi; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTyPi_subst : obs_subst.

Lemma eqTySigRest_subst σ A B A' B' :
  (eqTySigRest A B A' B')[σ] = eqTySigRest A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ].
Proof. unfold eqTySigRest; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTySigRest_subst : obs_subst.

Lemma eqTySig_subst σ A B A' B' :
  (eqTySig A B A' B')[σ] = eqTySig A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ].
Proof. unfold eqTySig; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTySig_subst : obs_subst.

Lemma eqTyIdRest_subst σ A x y A' x' y' :
  (eqTyIdRest A x y A' x' y')[σ] = eqTyIdRest A[σ] x[σ] y[σ] A'[σ] x'[σ] y'[σ].
Proof. unfold eqTyIdRest; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTyIdRest_subst : obs_subst.

Lemma eqTyId_subst σ A x y A' x' y' :
  (eqTyId A x y A' x' y')[σ] = eqTyId A[σ] x[σ] y[σ] A'[σ] x'[σ] y'[σ].
Proof. unfold eqTyId; obs_subst_tac. Qed.
#[global] Hint Rewrite eqTyId_subst : obs_subst.

(** On type formers only: a variable may be substituted by a type former. *)
Lemma eqTyRed_subst σ A B : isHeadType A -> isHeadType B ->
  (eqTyRed A B)[σ] = eqTyRed A[σ] B[σ].
Proof.
  intros hA hB; destruct hA; destruct hB; cbn; try reflexivity.
  all: try (destruct (PeanoNat.Nat.eqb _ _); [|reflexivity]).
  all: lazymatch goal with
    | |- (pIff _ _)[_] = _ => rewrite pIff_subst; reflexivity
    | |- (eqTyPi _ _ _ _)[_] = _ => rewrite eqTyPi_subst; reflexivity
    | |- (eqTySig _ _ _ _)[_] = _ => rewrite eqTySig_subst; reflexivity
    | |- (eqTyId _ _ _ _ _ _)[_] = _ => rewrite eqTyId_subst; reflexivity
    | |- _ => reflexivity
    end.
Qed.

Lemma eqPi_subst σ gr A B f g :
  (eqPi gr A B f g)[σ] = eqPi gr A[σ] B[up_term_term σ] f[σ] g[σ].
Proof. unfold eqPi; obs_subst_tac. Qed.

Lemma eqSigLike_subst σ A B a b a' b' :
  (eqSigLike A B a b a' b')[σ] = eqSigLike A[σ] B[up_term_term σ] a[σ] b[σ] a'[σ] b'[σ].
Proof. unfold eqSigLike; obs_subst_tac. Qed.

Lemma castPiDom_subst σ A B A' B' e :
  (castPiDom A B A' B' e)[σ] = castPiDom A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ].
Proof. unfold castPiDom; obs_subst_tac. Qed.
#[global] Hint Rewrite castPiDom_subst : obs_subst.

Lemma castPi_subst σ gr A B A' B' e f :
  (castPi gr A B A' B' e f)[σ] =
  castPi gr A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ] f[σ].
Proof. unfold castPi; obs_subst_tac. Qed.

Lemma castSigDom_subst σ A B A' B' e :
  (castSigDom A B A' B' e)[σ] = castSigDom A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ].
Proof. unfold castSigDom; obs_subst_tac. Qed.
#[global] Hint Rewrite castSigDom_subst : obs_subst.

Lemma castSigFst_subst σ A B A' B' e a :
  (castSigFst A B A' B' e a)[σ] =
  castSigFst A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ] a[σ].
Proof. unfold castSigFst; obs_subst_tac. Qed.
#[global] Hint Rewrite castSigFst_subst : obs_subst.

Lemma castSigSnd_subst σ A B A' B' e a b :
  (castSigSnd A B A' B' e a b)[σ] =
  castSigSnd A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ] a[σ] b[σ].
Proof. unfold castSigSnd; obs_subst_tac. Qed.
#[global] Hint Rewrite castSigSnd_subst : obs_subst.

Lemma castSig_subst σ gr A B A' B' e t :
  (castSig gr A B A' B' e t)[σ] =
  castSig gr A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ] t[σ].
Proof. unfold castSig; obs_subst_tac. Qed.

Lemma castSigW_subst σ gr A B A' B' e a b :
  (castSigW gr A B A' B' e a b)[σ] =
  castSigW gr A[σ] B[up_term_term σ] A'[σ] B'[up_term_term σ] e[σ] a[σ] b[σ].
Proof. unfold castSigW; obs_subst_tac. Qed.

Lemma castIdProof_subst σ A x y A' x' y' e p :
  (castIdProof A x y A' x' y' e p)[σ] =
  castIdProof A[σ] x[σ] y[σ] A'[σ] x'[σ] y'[σ] e[σ] p[σ].
Proof. unfold castIdProof; obs_subst_tac. Qed.

Lemma reflAt_subst σ A x : (reflAt A x)[σ] = reflAt A[σ] x[σ].
Proof. reflexivity. Qed.

Lemma idElimMotiveEq_subst σ A x P :
  (idElimMotiveEq A x P)[up_term_term σ] =
  idElimMotiveEq A[σ] x[σ] P[up_term_term (up_term_term σ)].
Proof. unfold idElimMotiveEq, reflAt; obs_subst_tac. Qed.
#[global] Hint Rewrite idElimMotiveEq_subst : obs_subst.

Lemma idElimProof_subst σ A x P y p :
  (idElimProof A x P y p)[σ] =
  idElimProof A[σ] x[σ] P[up_term_term (up_term_term σ)] y[σ] p[σ].
Proof. unfold idElimProof, reflAt; obs_subst_tac. Qed.
#[global] Hint Rewrite idElimProof_subst : obs_subst.

Lemma idElimFord_subst σ A x P hr y A' x' y' p :
  (idElimFord A x P hr y A' x' y' p)[σ] =
  idElimFord A[σ] x[σ] P[up_term_term (up_term_term σ)] hr[σ] y[σ] A'[σ] x'[σ] y'[σ] p[σ].
Proof. unfold idElimFord, reflAt; obs_subst_tac. Qed.
