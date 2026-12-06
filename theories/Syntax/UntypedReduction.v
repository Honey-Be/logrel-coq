(** * LogRel.Syntax.UntypedReduction: untyped reduction, used to define algorithmic typing.*)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Context NormalForms Weakening.

(** ** Reductions *)

(** *** One-step reduction. *)

Inductive OneRedAlg : term -> term -> Type :=
| BRed {gr gr' A a t} :
    [ tApp gr (tLambda gr' A t) a ⤳ t[a..] ]
| appSubst {gr t u a} :
    [ t ⤳ u ] ->
    [ tApp gr t a ⤳ tApp gr u a ]
| natElimSubst {gp gq P hz hs n n'} :
    [ n ⤳ n' ] ->
    [ tNatElim gp gq P hz hs n ⤳ tNatElim gp gq P hz hs n' ]
| natElimZero {gp gq P hz hs} :
    [ tNatElim gp gq P hz hs tZero ⤳ hz ]
| natElimSucc {gp gq P hz hs n} :
    [ tNatElim gp gq P hz hs (tSucc n) ⤳ tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n) ]
| emptyElimSubst {P e e'} :
    [e ⤳ e'] ->
    [tEmptyElim P e ⤳ tEmptyElim P e']        
| fstSubst {gr p p'} :
    [ p ⤳ p'] ->
    [ tFst gr p ⤳ tFst gr p']
| fstPair {gr gr' A B a b} :
    [ tFst gr' (tPair gr A B a b) ⤳ a ]
| sndSubst {gr p p'} :
    [ p ⤳ p'] ->
    [ tSnd gr p ⤳ tSnd gr p']
| sndPair {gr gr' A B a b} :
    [ tSnd gr' (tPair gr A B a b) ⤳ b ]
| idElimRefl {A x P hr y A' x' y' p} :
  [ tIdElim A x P hr y (tRefl A' x' y' p) ⤳ idElimFord A x P hr y A' x' y' p ]
| idElimSubst {A x P hr y e e'} :
  [e ⤳ e'] ->
  [ tIdElim A x P hr y e ⤳ tIdElim A x P hr y e' ]
| prodRecSubst {r gr C t t' u} :
  [t ⤳ t'] ->
  [ tProdRec r gr C t u ⤳ tProdRec r gr C t' u ]
| prodRecPairW {r gr gr' C A B a b u} :
  [ tProdRec r gr C (tPairW gr' A B a b) u ⤳ u[b .: a..] ]
| listElimSubst {gp gq gr A P hn hc l l'} :
  [l ⤳ l'] ->
  [ tListElim gp gq gr A P hn hc l ⤳ tListElim gp gq gr A P hn hc l' ]
| listElimNil {gp gq gr A P hn hc A'} :
  [ tListElim gp gq gr A P hn hc (tNil A') ⤳ hn ]
| listElimCons {gp gq gr A P hn hc A' x xs} :
  [ tListElim gp gq gr A P hn hc (tCons A' x xs) ⤳
    tApp gr (tApp gq (tApp gp hc x) xs) (tListElim gp gq gr A P hn hc xs) ]
(** Stage OB: observational equality of terms. *)
| eqSubst {A A' a b} :
  [ A ⤳ A' ] ->
  [ tEq A a b ⤳ tEq A' a b ]
| eqUniv {s a b} :
  [ tEq (tSort s) a b ⤳ tEqTy a b ]
| eqProp {a b} :
  [ tEq tProp a b ⤳ pIff a b ]
| eqPrf {P a b} :
  [ tEq (tPrf P) a b ⤳ pTrue ]
| eqEmpty {a b} :
  [ tEq tEmpty a b ⤳ pTrue ]
| eqIdTy {A x y a b} :
  [ tEq (tId A x y) a b ⤳ pTrue ]
| eqPiRed {gr A B f g} :
  [ tEq (tProd gr A B) f g ⤳ eqPi gr A B f g ]
| eqSigRed {gr A B u v} :
  [ tEq (tSig gr A B) u v ⤳ eqSigLike A B (tFst gr u) (tSnd gr u) (tFst gr v) (tSnd gr v) ]
| eqNatSubstL {a a' b} :
  [ a ⤳ a' ] ->
  [ tEq tNat a b ⤳ tEq tNat a' b ]
| eqNatZeroSubstR {b b'} :
  [ b ⤳ b' ] ->
  [ tEq tNat tZero b ⤳ tEq tNat tZero b' ]
| eqNatSuccSubstR {m b b'} :
  [ b ⤳ b' ] ->
  [ tEq tNat (tSucc m) b ⤳ tEq tNat (tSucc m) b' ]
| eqNatZZ :
  [ tEq tNat tZero tZero ⤳ pTrue ]
| eqNatZS {n} :
  [ tEq tNat tZero (tSucc n) ⤳ pFalse ]
| eqNatSZ {m} :
  [ tEq tNat (tSucc m) tZero ⤳ pFalse ]
| eqNatSS {m n} :
  [ tEq tNat (tSucc m) (tSucc n) ⤳ tEq tNat m n ]
| eqListSubstL {A a a' b} :
  [ a ⤳ a' ] ->
  [ tEq (tList A) a b ⤳ tEq (tList A) a' b ]
| eqListNilSubstR {A A' b b'} :
  [ b ⤳ b' ] ->
  [ tEq (tList A) (tNil A') b ⤳ tEq (tList A) (tNil A') b' ]
| eqListConsSubstR {A A' h t b b'} :
  [ b ⤳ b' ] ->
  [ tEq (tList A) (tCons A' h t) b ⤳ tEq (tList A) (tCons A' h t) b' ]
| eqListNN {A A1 A2} :
  [ tEq (tList A) (tNil A1) (tNil A2) ⤳ pTrue ]
| eqListNC {A A1 A2 h t} :
  [ tEq (tList A) (tNil A1) (tCons A2 h t) ⤳ pFalse ]
| eqListCN {A A1 A2 h t} :
  [ tEq (tList A) (tCons A1 h t) (tNil A2) ⤳ pFalse ]
| eqListCC {A A1 A2 h t h' t'} :
  [ tEq (tList A) (tCons A1 h t) (tCons A2 h' t') ⤳ pAnd (tEq A h h') (tEq (tList A) t t') ]
| eqSigWSubstL {gr A B a a' b} :
  [ a ⤳ a' ] ->
  [ tEq (tSigW gr A B) a b ⤳ tEq (tSigW gr A B) a' b ]
| eqSigWSubstR {gr A B gr' A' B' a1 a2 b b'} :
  [ b ⤳ b' ] ->
  [ tEq (tSigW gr A B) (tPairW gr' A' B' a1 a2) b ⤳ tEq (tSigW gr A B) (tPairW gr' A' B' a1 a2) b' ]
| eqSigWPair {gr A B g1 A1 B1 a1 a2 g2 A2 B2 b1 b2} :
  [ tEq (tSigW gr A B) (tPairW g1 A1 B1 a1 a2) (tPairW g2 A2 B2 b1 b2) ⤳ eqSigLike A B a1 a2 b1 b2 ]
(** Stage OB: observational equality of types. *)
| eqTySubstL {A A' B} :
  [ A ⤳ A' ] ->
  [ tEqTy A B ⤳ tEqTy A' B ]
| eqTySubstR {A B B'} :
  isHeadType A ->
  [ B ⤳ B' ] ->
  [ tEqTy A B ⤳ tEqTy A B' ]
| eqTyHead {A B} :
  isHeadType A -> isHeadType B ->
  [ tEqTy A B ⤳ eqTyRed A B ]
(** Stage OB: casts. *)
| castSubstL {A A' B e t} :
  [ A ⤳ A' ] ->
  [ tCast A B e t ⤳ tCast A' B e t ]
| castSubstR {A B B' e t} :
  isHeadType A ->
  [ B ⤳ B' ] ->
  [ tCast A B e t ⤳ tCast A B' e t ]
| castUniv {s s' e t} :
  [ tCast (tSort s) (tSort s') e t ⤳ t ]
| castNat {e t} :
  [ tCast tNat tNat e t ⤳ t ]
| castEmpty {e t} :
  [ tCast tEmpty tEmpty e t ⤳ t ]
| castProp {e t} :
  [ tCast tProp tProp e t ⤳ t ]
| castPrf {P Q e t} :
  [ tCast (tPrf P) (tPrf Q) e t ⤳ tPapp (pFst (pImp P Q) (pImp Q P) e) t ]
| castPiRed {gr A B A' B' e f} :
  [ tCast (tProd gr A B) (tProd gr A' B') e f ⤳ castPi gr A B A' B' e f ]
| castSigRed {gr A B A' B' e t} :
  [ tCast (tSig gr A B) (tSig gr A' B') e t ⤳ castSig gr A B A' B' e t ]
| castSigWSubst {gr A B A' B' e t t'} :
  [ t ⤳ t' ] ->
  [ tCast (tSigW gr A B) (tSigW gr A' B') e t ⤳ tCast (tSigW gr A B) (tSigW gr A' B') e t' ]
| castSigWPair {gr A B A' B' e g0 A0 B0 a b} :
  [ tCast (tSigW gr A B) (tSigW gr A' B') e (tPairW g0 A0 B0 a b) ⤳ castSigW gr A B A' B' e a b ]
| castListSubst {A A' e t t'} :
  [ t ⤳ t' ] ->
  [ tCast (tList A) (tList A') e t ⤳ tCast (tList A) (tList A') e t' ]
| castListNil {A A' e A0} :
  [ tCast (tList A) (tList A') e (tNil A0) ⤳ tNil A' ]
| castListCons {A A' e A0 h tl} :
  [ tCast (tList A) (tList A') e (tCons A0 h tl) ⤳
    tCons A' (tCast A A' e h) (tCast (tList A) (tList A') e tl) ]
| castIdSubst {A x y A' x' y' e t t'} :
  [ t ⤳ t' ] ->
  [ tCast (tId A x y) (tId A' x' y') e t ⤳ tCast (tId A x y) (tId A' x' y') e t' ]
| castIdRefl {A x y A' x' y' e A0 x0 y0 p} :
  [ tCast (tId A x y) (tId A' x' y') e (tRefl A0 x0 y0 p) ⤳
    tRefl A' x' y' (castIdProof A x y A' x' y' e p) ]
(** Casts out of a neutral type: the target type, then the argument, are put in weak-head normal
    form (see [whne_tCastLH], [whne_tCastLN]). *)
| castSubstRNe {A B B' e t} :
  whne A ->
  [ B ⤳ B' ] ->
  [ tCast A B e t ⤳ tCast A B' e t ]
| castSubstNeH {A B e t t'} :
  whne A -> isHeadType B ->
  [ t ⤳ t' ] ->
  [ tCast A B e t ⤳ tCast A B e t' ]
| castSubstNeN {A B e t t'} :
  whne A -> whne B ->
  [ t ⤳ t' ] ->
  [ tCast A B e t ⤳ tCast A B e t' ]

where "[ t ⤳ t' ]" := (OneRedAlg t t') : typing_scope.

(* Keep in sync with OneRedTermDecl! *)

(** *** Multi-step reduction *)

Inductive RedClosureAlg : term -> term -> Type :=
  | redIdAlg {t} :
    [ t ⤳* t ]
  | redSuccAlg {t t' u} :
    [ t ⤳ t'] ->
    [ t' ⤳* u ] ->
    [ t ⤳* u ]
  where "[ t ⤳* t' ]" := (RedClosureAlg t t') : typing_scope.

#[export] Instance RedAlgTrans : PreOrder RedClosureAlg.
  Proof.
    split.
    - now econstructor.
    - intros * ; induction 1.
      1: easy.
      intros.
      now econstructor.
  Qed.

(** *** Co-reduction *)
(** The symmetric of reduction, in Prop. The well-founded relation on which the reduction
  machine operates. *)

Record cored t t' : Prop := { _ : [t' ⤳ t] }.

(** ** Properties *)

(** *** Weak-head normal forms do not reduce *)

Ltac inv_whne :=
  match goal with [ H : whne _ |- _ ] => inversion H end.

Lemma can_whnf {t} : isCanonical t -> whnf t.
Proof. intros []; now constructor. Qed.

Lemma isHeadType_nored {A B} : isHeadType A -> [A ⤳ B] -> False.
Proof. intros []; inversion 1. Qed.

Lemma whne_nored n u :
  whne n -> [n ⤳ u] -> False.
Proof.
  intros ne red.
  induction red in ne |- *.
  all: inversion ne ; subst ; clear ne.
  all: try solve [eauto].
  all: try solve [inv_whne].
  all: try solve [match goal with H : [_ ⤳ _] |- _ => inversion H end].
  all: try solve [exfalso; eauto using isHeadType_nored].
  all: try solve [exfalso; eauto using isHeadType_whne].
  all: try solve [cbn in *; rewrite ?PeanoNat.Nat.eqb_refl in *; discriminate].
  all: match goal with H : whne _ |- _ => solve [inversion H] end.
Qed.

Lemma whnf_nored n u :
  whnf n -> [n ⤳ u] -> False.
Proof.
  intros nf red.
  destruct (whnf_can_whne n) as [fwd _]; destruct (fwd nf) as [c|ne].
  - inversion red; subst; inversion c.
  - now eapply whne_nored.
Qed.

(** *** Determinism of reduction *)

Lemma ored_det {t u v} :
  [t ⤳ u] -> [t ⤳ v] ->
  u = v.
Proof.
  intros red red'.
  induction red in v, red' |- *.
  all: inversion red' ; subst ; clear red'.
  all: try reflexivity.
  all: try solve [f_equal; eauto].
  all: try solve [exfalso; eauto using isHeadType_nored].
  all: try solve [exfalso; eauto using isHeadType_whne].
  all: exfalso.
  all: try match goal with H : whne _ |- _ => solve [inversion H] end.
  all: match goal with H : [?n ⤳ _] |- _ =>
         first [ solve [eapply (whnf_nored n); [apply can_whnf; constructor | exact H]]
               | solve [eapply (whne_nored n); [eassumption | exact H]] ] end.
Qed.

Lemma red_whne t u : [t ⤳* u] -> whne t -> t = u.
Proof.
  intros [] ?.
  1: reflexivity.
  exfalso.
  eauto using whne_nored.
Qed.

Lemma red_whnf t u : [t ⤳* u] -> whnf t -> t = u.
Proof.
  intros [] ?.
  1: reflexivity.
  exfalso.
  eauto using whnf_nored.
Qed.

Lemma whred_red_det t u u' :
  whnf u ->
  [t ⤳* u] -> [t ⤳* u'] ->
  [u' ⤳* u].
Proof.
  intros whnf red red'.
  induction red in whnf, u', red' |- *.
  - eapply red_whnf in red' as -> ; tea.
    now econstructor.
  - destruct red' as [? | ? ? ? o'].
    + now econstructor.
    + unshelve epose proof (ored_det o o') as <-.
      now eapply IHred.
Qed.

Corollary whred_det t u u' :
  whnf u -> whnf u' ->
  [t ⤳* u] -> [t ⤳* u'] ->
  u = u'.
Proof.
  intros.
  eapply red_whnf ; tea.
  now eapply whred_red_det.
Qed.

(** *** Renaming of the reducts of observational equality *)

(** Congruence through the term constructors and the (opaque) connectives, down to leaves that
    [asimpl] closes.  Never goes through [ren_term]/[subst_term] themselves. *)
Ltac obs_congr :=
  repeat (match goal with
  | |- tPall _ _ = tPall _ _ => f_equal
  | |- tPlam _ _ = tPlam _ _ => f_equal
  | |- tPapp _ _ = tPapp _ _ => f_equal
  | |- tPrf _ = tPrf _ => f_equal
  | |- tEqTy _ _ = tEqTy _ _ => f_equal
  | |- tEq _ _ _ = tEq _ _ _ => f_equal
  | |- tCast _ _ _ _ = tCast _ _ _ _ => f_equal
  | |- tEqTransp _ _ _ _ _ _ = tEqTransp _ _ _ _ _ _ => f_equal
  | |- tEqRefl _ _ = tEqRefl _ _ => f_equal
  | |- tEqTyRefl _ = tEqTyRefl _ => f_equal
  | |- tLambda _ _ _ = tLambda _ _ _ => f_equal
  | |- tApp _ _ _ = tApp _ _ _ => f_equal
  | |- tPair _ _ _ _ _ = tPair _ _ _ _ _ => f_equal
  | |- tPairW _ _ _ _ _ = tPairW _ _ _ _ _ => f_equal
  | |- tFst _ _ = tFst _ _ => f_equal
  | |- tSnd _ _ = tSnd _ _ => f_equal
  | |- tRefl _ _ _ _ = tRefl _ _ _ _ => f_equal
  | |- pAnd _ _ = pAnd _ _ => f_equal
  | |- pFst _ _ _ = pFst _ _ _ => f_equal
  | |- pSnd _ _ _ = pSnd _ _ _ => f_equal
  | |- pImp _ _ = pImp _ _ => f_equal
  end).

Ltac obs_leaf := first [reflexivity | (asimpl; reflexivity) | (asimpl; unfold funcomp; cbn; asimpl; reflexivity)
  | (asimpl; repeat progress (cbn; autorewrite with obs_ren); asimpl; reflexivity)
  | (asimpl; repeat progress (cbn; autorewrite with obs_ren); asimpl; unfold funcomp; cbn; asimpl; reflexivity)].

Create HintDb obs_ren.
#[global] Hint Rewrite pAnd_ren pFst_ren pSnd_ren pImp_ren pIff_ren : obs_ren.

Ltac obs_ren_tac := repeat progress (cbn; autorewrite with obs_ren); obs_congr; obs_leaf.

Lemma eqSym_ren ρ A a b e : (eqSym A a b e)⟨ρ⟩ = eqSym A⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ e⟨ρ⟩.
Proof. unfold eqSym; obs_ren_tac. Qed.
#[global] Hint Rewrite eqSym_ren : obs_ren.

Lemma eqTrans_ren ρ A a b c e1 e2 :
  (eqTrans A a b c e1 e2)⟨ρ⟩ = eqTrans A⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ c⟨ρ⟩ e1⟨ρ⟩ e2⟨ρ⟩.
Proof. unfold eqTrans; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTrans_ren : obs_ren.

Lemma eqAp_ren ρ A B a b f e :
  (eqAp A B a b f e)⟨ρ⟩ = eqAp A⟨ρ⟩ B⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ f⟨upRen_term_term ρ⟩ e⟨ρ⟩.
Proof. unfold eqAp; obs_ren_tac. Qed.
#[global] Hint Rewrite eqAp_ren : obs_ren.

Lemma eqTyAp_ren ρ A a b B e :
  (eqTyAp A a b B e)⟨ρ⟩ = eqTyAp A⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ B⟨upRen_term_term ρ⟩ e⟨ρ⟩.
Proof. unfold eqTyAp; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTyAp_ren : obs_ren.

Lemma eqTyPiRest_ren ρ A B A' B' :
  (eqTyPiRest A B A' B')⟨ρ⟩ =
  eqTyPiRest A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩.
Proof. unfold eqTyPiRest; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTyPiRest_ren : obs_ren.

Lemma eqTyPi_ren ρ A B A' B' :
  (eqTyPi A B A' B')⟨ρ⟩ = eqTyPi A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩.
Proof. unfold eqTyPi; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTyPi_ren : obs_ren.

Lemma eqTySigRest_ren ρ A B A' B' :
  (eqTySigRest A B A' B')⟨ρ⟩ =
  eqTySigRest A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩.
Proof. unfold eqTySigRest; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTySigRest_ren : obs_ren.

Lemma eqTySig_ren ρ A B A' B' :
  (eqTySig A B A' B')⟨ρ⟩ = eqTySig A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩.
Proof. unfold eqTySig; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTySig_ren : obs_ren.

Lemma eqTyIdRest_ren ρ A x y A' x' y' :
  (eqTyIdRest A x y A' x' y')⟨ρ⟩ = eqTyIdRest A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩.
Proof. unfold eqTyIdRest; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTyIdRest_ren : obs_ren.

Lemma eqTyId_ren ρ A x y A' x' y' :
  (eqTyId A x y A' x' y')⟨ρ⟩ = eqTyId A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩.
Proof. unfold eqTyId; obs_ren_tac. Qed.
#[global] Hint Rewrite eqTyId_ren : obs_ren.

Lemma eqTyRed_ren ρ A B : (eqTyRed A B)⟨ρ⟩ = eqTyRed A⟨ρ⟩ B⟨ρ⟩.
Proof.
  destruct A; try solve [destruct B; reflexivity].
  all: destruct B; try reflexivity; cbn.
  all: try (destruct (PeanoNat.Nat.eqb _ _); [|reflexivity]).
  all: lazymatch goal with
    | |- (pIff _ _)⟨_⟩ = _ => rewrite pIff_ren; reflexivity
    | |- (eqTyPi _ _ _ _)⟨_⟩ = _ => rewrite eqTyPi_ren; reflexivity
    | |- (eqTySig _ _ _ _)⟨_⟩ = _ => rewrite eqTySig_ren; reflexivity
    | |- (eqTyId _ _ _ _ _ _)⟨_⟩ = _ => rewrite eqTyId_ren; reflexivity
    | |- _ => reflexivity
    end.
Qed.

Lemma eqPi_ren ρ gr A B f g :
  (eqPi gr A B f g)⟨ρ⟩ = eqPi gr A⟨ρ⟩ B⟨upRen_term_term ρ⟩ f⟨ρ⟩ g⟨ρ⟩.
Proof. unfold eqPi; obs_ren_tac. Qed.

Lemma eqSigLike_ren ρ A B a b a' b' :
  (eqSigLike A B a b a' b')⟨ρ⟩ = eqSigLike A⟨ρ⟩ B⟨upRen_term_term ρ⟩ a⟨ρ⟩ b⟨ρ⟩ a'⟨ρ⟩ b'⟨ρ⟩.
Proof. unfold eqSigLike; obs_ren_tac. Qed.

Lemma castPiDom_ren ρ A B A' B' e :
  (castPiDom A B A' B' e)⟨ρ⟩ =
  castPiDom A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩.
Proof. unfold castPiDom; obs_ren_tac. Qed.
#[global] Hint Rewrite castPiDom_ren : obs_ren.

Lemma castPi_ren ρ gr A B A' B' e f :
  (castPi gr A B A' B' e f)⟨ρ⟩ =
  castPi gr A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩ f⟨ρ⟩.
Proof. unfold castPi; obs_ren_tac. Qed.

Lemma castSigDom_ren ρ A B A' B' e :
  (castSigDom A B A' B' e)⟨ρ⟩ =
  castSigDom A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩.
Proof. unfold castSigDom; obs_ren_tac. Qed.
#[global] Hint Rewrite castSigDom_ren : obs_ren.

Lemma castSigFst_ren ρ A B A' B' e a :
  (castSigFst A B A' B' e a)⟨ρ⟩ =
  castSigFst A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩ a⟨ρ⟩.
Proof. unfold castSigFst; obs_ren_tac. Qed.
#[global] Hint Rewrite castSigFst_ren : obs_ren.

Lemma castSigSnd_ren ρ A B A' B' e a b :
  (castSigSnd A B A' B' e a b)⟨ρ⟩ =
  castSigSnd A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩.
Proof. unfold castSigSnd; obs_ren_tac. Qed.
#[global] Hint Rewrite castSigSnd_ren : obs_ren.

Lemma castSig_ren ρ gr A B A' B' e t :
  (castSig gr A B A' B' e t)⟨ρ⟩ =
  castSig gr A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩ t⟨ρ⟩.
Proof. unfold castSig; obs_ren_tac. Qed.

Lemma castSigW_ren ρ gr A B A' B' e a b :
  (castSigW gr A B A' B' e a b)⟨ρ⟩ =
  castSigW gr A⟨ρ⟩ B⟨upRen_term_term ρ⟩ A'⟨ρ⟩ B'⟨upRen_term_term ρ⟩ e⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩.
Proof. unfold castSigW; obs_ren_tac. Qed.

Lemma castIdProof_ren ρ A x y A' x' y' e p :
  (castIdProof A x y A' x' y' e p)⟨ρ⟩ =
  castIdProof A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩ e⟨ρ⟩ p⟨ρ⟩.
Proof. unfold castIdProof; obs_ren_tac. Qed.

Lemma reflAt_ren ρ A x : (reflAt A x)⟨ρ⟩ = reflAt A⟨ρ⟩ x⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma idElimMotiveEq_ren ρ A x P :
  (idElimMotiveEq A x P)⟨upRen_term_term ρ⟩ =
  idElimMotiveEq A⟨ρ⟩ x⟨ρ⟩ P⟨upRen_term_term (upRen_term_term ρ)⟩.
Proof. unfold idElimMotiveEq, reflAt; obs_ren_tac. Qed.
#[global] Hint Rewrite idElimMotiveEq_ren : obs_ren.

Lemma idElimProof_ren ρ A x P y p :
  (idElimProof A x P y p)⟨ρ⟩ =
  idElimProof A⟨ρ⟩ x⟨ρ⟩ P⟨upRen_term_term (upRen_term_term ρ)⟩ y⟨ρ⟩ p⟨ρ⟩.
Proof. unfold idElimProof, reflAt; obs_ren_tac. Qed.
#[global] Hint Rewrite idElimProof_ren : obs_ren.

Lemma idElimFord_ren ρ A x P hr y A' x' y' p :
  (idElimFord A x P hr y A' x' y' p)⟨ρ⟩ =
  idElimFord A⟨ρ⟩ x⟨ρ⟩ P⟨upRen_term_term (upRen_term_term ρ)⟩ hr⟨ρ⟩ y⟨ρ⟩ A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩ p⟨ρ⟩.
Proof. unfold idElimFord, reflAt; obs_ren_tac. Qed.

Lemma castPrf_ren ρ P Q e t :
  (tPapp (pFst (pImp P Q) (pImp Q P) e) t)⟨ρ⟩ =
  tPapp (pFst (pImp P⟨ρ⟩ Q⟨ρ⟩) (pImp Q⟨ρ⟩ P⟨ρ⟩) e⟨ρ⟩) t⟨ρ⟩.
Proof. obs_ren_tac. Qed.

Lemma pTrue_ren ρ : pTrue⟨ρ⟩ = pTrue.
Proof. reflexivity. Qed.

Lemma isHeadType_ren_fwd (ρ : nat -> nat) A : isHeadType A -> isHeadType A⟨ρ⟩.
Proof. intros []; constructor. Qed.

Lemma isHeadType_ren_bwd (ρ : nat -> nat) A : isHeadType A⟨ρ⟩ -> isHeadType A.
Proof. destruct A; cbn; inversion 1; constructor. Qed.

Lemma whne_ren_fwd (ρ : nat -> nat) A : whne A -> whne A⟨ρ⟩.
Proof. intros h; destruct (whne_ren ρ A) as [_ f]; exact (f h). Qed.

Lemma whne_ren_bwd (ρ : nat -> nat) A : whne A⟨ρ⟩ -> whne A.
Proof. intros h; destruct (whne_ren ρ A) as [f _]; exact (f h). Qed.

#[global] Hint Rewrite eqTyRed_ren eqPi_ren eqSigLike_ren castPi_ren castSig_ren castSigW_ren
  castIdProof_ren idElimFord_ren pTrue_ren : obs_ren.

(** *** Stability by weakening *)

Lemma oredalg_wk (ρ : nat -> nat) (t u : term) :
[t ⤳ u] ->
[t⟨ρ⟩ ⤳ u⟨ρ⟩].
Proof.
  intros Hred.
  induction Hred in ρ |- *.
  2-10,12-13,15-17: cbn; asimpl; now econstructor.
  all: try solve [cbn; autorewrite with obs_ren; econstructor; eauto;
                  first [now apply isHeadType_ren_fwd | now apply whne_ren_fwd]].
  - cbn ; asimpl.
    evar (t' : term).
    replace (subst_term _ t) with t'.
    all: subst t'.
    1: econstructor.
    now asimpl.
  - cbn.
    replace ((u[b .: a..])⟨ρ⟩) with (u⟨upRen_term_term (upRen_term_term ρ)⟩[b⟨ρ⟩ .: a⟨ρ⟩..])
      by (now asimpl).
    apply prodRecPairW.
Qed.

Lemma oredalg_str_ren (ρ : nat -> nat) (t u : term) :
  [t⟨ρ⟩ ⤳ u] ->
  ∑ u', u = u'⟨ρ⟩ × [t ⤳ u'].
Proof.
  intros Hred.
  remember t⟨ρ⟩ as t' eqn:eqt in *.
  induction Hred in t, eqt |- *.
  all: repeat match goal with
    | eq : _ = ?t⟨_⟩ |- _ =>
        destruct t ; cbn in * ; try solve [congruence] ;
        inversion eq ; subst ; clear eq
  end.
  all: repeat match goal with H : isHeadType (_⟨_⟩) |- _ => apply isHeadType_ren_bwd in H end.
  all: repeat match goal with H : whne (_⟨_⟩) |- _ => apply whne_ren_bwd in H end.
  all: try (edestruct IHHred as [? [->]]; [reflexivity|..]).
  all: eexists ; split ; cycle -1 ; [now econstructor | ].
  all: first [reflexivity | (cbn; autorewrite with obs_ren; reflexivity) | now bsimpl].
Qed.

Lemma oredalg_str (Γ Δ : context) (ρ : Δ ≤ Γ) (t u : term) :
  [t⟨ρ⟩ ⤳ u] ->
  ∑ u', u = u'⟨ρ⟩ × [t ⤳ u'].
Proof. exact (oredalg_str_ren (wk_to_ren ρ.(wk)) t u). Qed.

Lemma credalg_wk (ρ : nat -> nat) (t u : term) :
[t ⤳* u] ->
[t⟨ρ⟩ ⤳* u⟨ρ⟩].
Proof.
  induction 1 ; econstructor ; eauto using oredalg_wk.
Qed.

Lemma credalg_str (Γ Δ : context) (ρ : Δ ≤ Γ) (t u : term) :
  [t⟨ρ⟩ ⤳* u] ->
  ∑ u', u = u'⟨ρ⟩ × [t ⤳* u'].
Proof.
  intros Hred.
  remember t⟨ρ⟩ as t' eqn:eqt in *.
  induction Hred in t, eqt |- *.
  - eexists ; split ; tea.
    now constructor.
  - subst.
    eapply oredalg_str in o as [? [-> ]].
    edestruct IHHred as [? [->]]; [reflexivity|..].
    eexists ; split ; [reflexivity|..].
    now econstructor.
Qed.

(** Derived rules *)

Lemma redalg_app {gr t t' u} : [t ⤳* t'] -> [tApp gr t u ⤳* tApp gr t' u].
Proof.
induction 1.
+ reflexivity.
+ econstructor; [|eassumption].
  now econstructor.
Qed.

Lemma redalg_natElim {gp gq P hs hz t t'} : [t ⤳* t'] -> [tNatElim gp gq P hs hz t ⤳* tNatElim gp gq P hs hz t'].
Proof.
induction 1.
+ reflexivity.
+ econstructor; [|eassumption].
  now econstructor.
Qed.

Lemma redalg_natEmpty {P t t'} : [t ⤳* t'] -> [tEmptyElim P t ⤳* tEmptyElim P t'].
Proof.
induction 1.
+ reflexivity.
+ econstructor; [|eassumption].
  now econstructor.
Qed.

Lemma redalg_fst {gr t t'} : [t ⤳* t'] -> [tFst gr t ⤳* tFst gr t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_snd {gr t t'} : [t ⤳* t'] -> [tSnd gr t ⤳* tSnd gr t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_idElim {A x P hr y t t'} : [t ⤳* t'] -> [tIdElim A x P hr y t ⤳* tIdElim A x P hr y t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_prodRec {r gr C t t' u} : [t ⤳* t'] -> [tProdRec r gr C t u ⤳* tProdRec r gr C t' u].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_listElim {gp gq gr A P hn hc l l'} : [l ⤳* l'] ->
  [tListElim gp gq gr A P hn hc l ⤳* tListElim gp gq gr A P hn hc l'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

(** Stage OB: multi-step congruences of the reduction of [tEq], [tEqTy] and [tCast]. *)

Lemma redalg_eq {A A' a b} : [A ⤳* A'] ->
  [tEq A a b ⤳* tEq A' a b].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqNatL {a a' b} : [a ⤳* a'] ->
  [tEq tNat a b ⤳* tEq tNat a' b].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqNatZeroR {b b'} : [b ⤳* b'] ->
  [tEq tNat tZero b ⤳* tEq tNat tZero b'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqNatSuccR {m b b'} : [b ⤳* b'] ->
  [tEq tNat (tSucc m) b ⤳* tEq tNat (tSucc m) b'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqListL {A a a' b} : [a ⤳* a'] ->
  [tEq (tList A) a b ⤳* tEq (tList A) a' b].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqListNilR {A A0 b b'} : [b ⤳* b'] ->
  [tEq (tList A) (tNil A0) b ⤳* tEq (tList A) (tNil A0) b'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqListConsR {A A0 h t b b'} : [b ⤳* b'] ->
  [tEq (tList A) (tCons A0 h t) b ⤳* tEq (tList A) (tCons A0 h t) b'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqSigWL {gr A B a a' b} : [a ⤳* a'] ->
  [tEq (tSigW gr A B) a b ⤳* tEq (tSigW gr A B) a' b].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqSigWR {gr A B g0 A0 B0 a1 a2 b b'} : [b ⤳* b'] ->
  [tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b ⤳* tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqTyL {A A' B} : [A ⤳* A'] ->
  [tEqTy A B ⤳* tEqTy A' B].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_castL {A A' B e t} : [A ⤳* A'] ->
  [tCast A B e t ⤳* tCast A' B e t].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_castSigW {gr A B A' B' e t t'} : [t ⤳* t'] ->
  [tCast (tSigW gr A B) (tSigW gr A' B') e t ⤳* tCast (tSigW gr A B) (tSigW gr A' B') e t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_castList {A A' e t t'} : [t ⤳* t'] ->
  [tCast (tList A) (tList A') e t ⤳* tCast (tList A) (tList A') e t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_castId {A x y A' x' y' e t t'} : [t ⤳* t'] ->
  [tCast (tId A x y) (tId A' x' y') e t ⤳* tCast (tId A x y) (tId A' x' y') e t'].
Proof.
  induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_eqTyR {A B B'} : isHeadType A -> [B ⤳* B'] -> [tEqTy A B ⤳* tEqTy A B'].
Proof.
  intros hA; induction 1; [reflexivity|].
  econstructor; tea; now constructor.
Qed.

Lemma redalg_castR {A B B' e t} : isType A -> [B ⤳* B'] -> [tCast A B e t ⤳* tCast A B' e t].
Proof.
  intros hA; induction 1; [reflexivity|].
  econstructor; tea.
  destruct hA.
  all: try solve [apply castSubstR; [constructor|tea]].
  now apply castSubstRNe.
Qed.

Lemma redalg_castNe {A B e t t'} : whne A -> isType B -> [t ⤳* t'] ->
  [tCast A B e t ⤳* tCast A B e t'].
Proof.
  intros hA hB; induction 1; [reflexivity|].
  econstructor; tea.
  destruct hB.
  all: try solve [apply castSubstNeH; [tea|constructor|tea]].
  now apply castSubstNeN.
Qed.

Lemma redalg_one_step {t t'} : [t ⤳ t'] -> [t ⤳* t'].
Proof. intros; econstructor;[tea|reflexivity]. Qed.

Lemma eta_expand_beta {gr gr' A t} : [(eta_expand gr (tLambda gr' A t)) ⤳ t].
Proof.
  cbn.
  evar (t' : term).
  replace t with t' at 2 ; subst t'.
  1: econstructor.
  substify.
  now bsimpl.
Qed.

Lemma eta_expand_beta_inv {gr gr' A t t'} :
  [tApp gr (tLambda gr' A t)⟨↑⟩ (tRel 0) ⤳* t'] ->
  whnf t' ->
  [t ⤳* t'].
Proof.
  intros red nf.
  inversion red ; subst ; clear red.
  - exfalso.
    inversion nf ; subst ; clear nf.
    inversion H ; subst ; clear H.
    inversion H1 ; subst ; clear H1.
  - inversion H ; subst.
    2: match goal with H' : [_ ⤳ _] |- _ => solve [inversion H'] end.
    refold.
    replace (_[_]) with t in H0.
    1: now assumption.
    now bsimpl.
Qed.


Lemma eta_expand_fst_inv {gr gr' A B t u t'} :
  [tFst gr' (tPair gr A B t u) ⤳* t'] ->
  whnf t' ->
  [t ⤳* t'].
Proof.
  intros red nf.
  inversion red ; subst ; clear red.
  - exfalso.
    inversion nf ; subst ; clear nf.
    inversion H ; subst ; clear H.
    inversion H1 ; subst ; clear H1.
  - inversion H ; subst.
    1: match goal with H' : [tPair _ _ _ _ _ ⤳ _] |- _ => now inversion H' end.
    eassumption.
Qed.


Lemma eta_expand_snd_inv {gr gr' A B t u u'} :
  [tSnd gr' (tPair gr A B t u) ⤳* u'] ->
  whnf u' ->
  [u ⤳* u'].
Proof.
  intros red nf.
  inversion red ; subst ; clear red.
  - exfalso.
    inversion nf ; subst ; clear nf.
    inversion H ; subst ; clear H.
    inversion H1 ; subst ; clear H1.
  - inversion H ; subst.
    1: match goal with H' : [tPair _ _ _ _ _ ⤳ _] |- _ => now inversion H' end.
    eassumption.
Qed.

(** Stage OB: weakening of the reducts of observational equality, from their renaming lemmas. *)
Section ObsWk.
  Context {Γ Δ : context} (ρ : Δ ≤ Γ).

  Lemma wk_eq A a b : tEq A⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (tEq A a b)⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_prf P : tPrf P⟨ρ⟩ = (tPrf P)⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_eqTransp A a P b e d :
    tEqTransp A⟨ρ⟩ a⟨ρ⟩ P⟨wk_up A ρ⟩ b⟨ρ⟩ e⟨ρ⟩ d⟨ρ⟩ = (tEqTransp A a P b e d)⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_pTrue : pTrue⟨ρ⟩ = pTrue.
  Proof. reflexivity. Qed.
  Lemma wk_pFalse : pFalse⟨ρ⟩ = pFalse.
  Proof. reflexivity. Qed.
  Lemma wk_pAnd P Q : (pAnd P Q)⟨ρ⟩ = pAnd P⟨ρ⟩ Q⟨ρ⟩.
  Proof. exact (pAnd_ren P Q (wk_to_ren ρ.(wk))). Qed.
  Lemma wk_pIff P Q : (pIff P Q)⟨ρ⟩ = pIff P⟨ρ⟩ Q⟨ρ⟩.
  Proof. exact (pIff_ren P Q (wk_to_ren ρ.(wk))). Qed.
  Lemma wk_reflAt A x : (reflAt A x)⟨ρ⟩ = reflAt A⟨ρ⟩ x⟨ρ⟩.
  Proof. reflexivity. Qed.
  Lemma wk_eqTyRed A B : (eqTyRed A B)⟨ρ⟩ = eqTyRed A⟨ρ⟩ B⟨ρ⟩.
  Proof. exact (eqTyRed_ren (wk_to_ren ρ.(wk)) A B). Qed.
  Lemma wk_eqPi gr A B f g : (eqPi gr A B f g)⟨ρ⟩ = eqPi gr A⟨ρ⟩ B⟨wk_up A ρ⟩ f⟨ρ⟩ g⟨ρ⟩.
  Proof. exact (eqPi_ren (wk_to_ren ρ.(wk)) gr A B f g). Qed.
  Lemma wk_eqSigLike A B a b a' b' :
    (eqSigLike A B a b a' b')⟨ρ⟩ = eqSigLike A⟨ρ⟩ B⟨wk_up A ρ⟩ a⟨ρ⟩ b⟨ρ⟩ a'⟨ρ⟩ b'⟨ρ⟩.
  Proof. exact (eqSigLike_ren (wk_to_ren ρ.(wk)) A B a b a' b'). Qed.
  Lemma wk_castPi gr A B A' B' e f :
    (castPi gr A B A' B' e f)⟨ρ⟩ = castPi gr A⟨ρ⟩ B⟨wk_up A ρ⟩ A'⟨ρ⟩ B'⟨wk_up A' ρ⟩ e⟨ρ⟩ f⟨ρ⟩.
  Proof. exact (castPi_ren (wk_to_ren ρ.(wk)) gr A B A' B' e f). Qed.
  Lemma wk_castSig gr A B A' B' e t :
    (castSig gr A B A' B' e t)⟨ρ⟩ = castSig gr A⟨ρ⟩ B⟨wk_up A ρ⟩ A'⟨ρ⟩ B'⟨wk_up A' ρ⟩ e⟨ρ⟩ t⟨ρ⟩.
  Proof. exact (castSig_ren (wk_to_ren ρ.(wk)) gr A B A' B' e t). Qed.
  Lemma wk_castSigW gr A B A' B' e a b :
    (castSigW gr A B A' B' e a b)⟨ρ⟩ =
    castSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩ A'⟨ρ⟩ B'⟨wk_up A' ρ⟩ e⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩.
  Proof. exact (castSigW_ren (wk_to_ren ρ.(wk)) gr A B A' B' e a b). Qed.
  Lemma wk_castIdProof A x y A' x' y' e p :
    (castIdProof A x y A' x' y' e p)⟨ρ⟩ =
    castIdProof A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩ e⟨ρ⟩ p⟨ρ⟩.
  Proof. exact (castIdProof_ren (wk_to_ren ρ.(wk)) A x y A' x' y' e p). Qed.
  Lemma wk_idElimFord A x P hr y A' x' y' p :
    (idElimFord A x P hr y A' x' y' p)⟨ρ⟩ =
    idElimFord A⟨ρ⟩ x⟨ρ⟩ P⟨wk_up (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) (wk_up A ρ)⟩ hr⟨ρ⟩ y⟨ρ⟩
      A'⟨ρ⟩ x'⟨ρ⟩ y'⟨ρ⟩ p⟨ρ⟩.
  Proof. exact (idElimFord_ren (wk_to_ren ρ.(wk)) A x P hr y A' x' y' p). Qed.
  Lemma wk_isHeadType A : isHeadType A -> isHeadType A⟨ρ⟩.
  Proof. exact (isHeadType_ren_fwd (wk_to_ren ρ.(wk)) A). Qed.
  Lemma wk_whne A : whne A -> whne A⟨ρ⟩.
  Proof. exact (whne_ren_fwd (wk_to_ren ρ.(wk)) A). Qed.
End ObsWk.
