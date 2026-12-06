(** * LogRel.AutoSubst.Ast: abstract syntax tree, definitions of renamings, substitutions and many lemmas, generated using AutoSubst. *)

From LogRel.AutoSubst Require Import core unscoped.
From LogRel.Syntax Require Import BasicAst.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive term : Type :=
  | tRel : nat -> term
  | tSort : sort -> term
  | tProd : grade -> term -> term -> term
  | tLambda : grade -> term -> term -> term
  | tApp : grade -> term -> term -> term
  | tNat : term
  | tZero : term
  | tSucc : term -> term
  | tNatElim : grade -> grade -> term -> term -> term -> term -> term
  | tEmpty : term
  | tEmptyElim : term -> term -> term
  | tSig : grade -> term -> term -> term
  | tPair : grade -> term -> term -> term -> term -> term
  | tFst : grade -> term -> term
  | tSnd : grade -> term -> term
  | tId : term -> term -> term -> term
  | tRefl : term -> term -> term -> term -> term
  | tIdElim : term -> term -> term -> term -> term -> term -> term
  | tSigW : grade -> term -> term -> term
  | tPairW : grade -> term -> term -> term -> term -> term
  | tProdRec : grade -> grade -> term -> term -> term -> term
  | tList : term -> term
  | tNil : term -> term
  | tCons : term -> term -> term -> term
  | tListElim : grade -> grade -> grade -> term -> term -> term -> term -> term -> term
  | tProp : term
  | tPrf : term -> term
  | tPall : term -> term -> term
  | tPlam : term -> term -> term
  | tPapp : term -> term -> term
  | tPAbsurd : term -> term -> term
  | tEq : term -> term -> term -> term
  | tEqTy : term -> term -> term
  | tEqRefl : term -> term -> term
  | tEqTyRefl : term -> term
  | tEqTransp : term -> term -> term -> term -> term -> term -> term
  | tCast : term -> term -> term -> term -> term.

Lemma congr_tSort {s0 : sort} {t0 : sort} (H0 : s0 = t0) :
  tSort s0 = tSort t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tSort x) H0)).
Qed.

Lemma congr_tProd {g : grade} {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tProd g s0 s1 = tProd g t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tProd g x s1) H0))
         (ap (fun x => tProd g t0 x) H1)).
Qed.

Lemma congr_tLambda {g : grade} {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tLambda g s0 s1 = tLambda g t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tLambda g x s1) H0))
         (ap (fun x => tLambda g t0 x) H1)).
Qed.

Lemma congr_tApp {g : grade} {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tApp g s0 s1 = tApp g t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tApp g x s1) H0))
         (ap (fun x => tApp g t0 x) H1)).
Qed.

Lemma congr_tNat : tNat = tNat.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tZero : tZero = tZero.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tSucc {s0 : term} {t0 : term} (H0 : s0 = t0) :
  tSucc s0 = tSucc t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tSucc x) H0)).
Qed.

Lemma congr_tNatElim {gp : grade} {gr : grade} {s0 : term} {s1 : term} {s2 : term} {s3 : term}
  {t0 : term} {t1 : term} {t2 : term} {t3 : term} (H0 : s0 = t0)
  (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tNatElim gp gr s0 s1 s2 s3 = tNatElim gp gr t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans eq_refl (ap (fun x => tNatElim gp gr x s1 s2 s3) H0))
               (ap (fun x => tNatElim gp gr t0 x s2 s3) H1))
            (ap (fun x => tNatElim gp gr t0 t1 x s3) H2))
         (ap (fun x => tNatElim gp gr t0 t1 t2 x) H3)).
Qed.

Lemma congr_tEmpty : tEmpty = tEmpty.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tEmptyElim {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tEmptyElim s0 s1 = tEmptyElim t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tEmptyElim x s1) H0))
         (ap (fun x => tEmptyElim t0 x) H1)).
Qed.

Lemma congr_tSig {g : grade} {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tSig g s0 s1 = tSig g t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tSig g x s1) H0))
         (ap (fun x => tSig g t0 x) H1)).
Qed.

Lemma congr_tPair {g : grade} {s0 : term} {s1 : term} {s2 : term} {s3 : term} {t0 : term}
  {t1 : term} {t2 : term} {t3 : term} (H0 : s0 = t0) (H1 : s1 = t1)
  (H2 : s2 = t2) (H3 : s3 = t3) : tPair g s0 s1 s2 s3 = tPair g t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans (eq_trans eq_refl (ap (fun x => tPair g x s1 s2 s3) H0))
               (ap (fun x => tPair g t0 x s2 s3) H1))
            (ap (fun x => tPair g t0 t1 x s3) H2))
         (ap (fun x => tPair g t0 t1 t2 x) H3)).
Qed.

Lemma congr_tFst {g : grade} {s0 : term} {t0 : term} (H0 : s0 = t0) : tFst g s0 = tFst g t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tFst g x) H0)).
Qed.

Lemma congr_tSnd {g : grade} {s0 : term} {t0 : term} (H0 : s0 = t0) : tSnd g s0 = tSnd g t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tSnd g x) H0)).
Qed.

Lemma congr_tId {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term}
  {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tId s0 s1 s2 = tId t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => tId x s1 s2) H0))
            (ap (fun x => tId t0 x s2) H1))
         (ap (fun x => tId t0 t1 x) H2)).
Qed.

Lemma congr_tRefl {s0 : term} {s1 : term} {s2 : term} {s3 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tRefl s0 s1 s2 s3 = tRefl t0 t1 t2 t3.
Proof.
exact (eq_trans (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tRefl x s1 s2 s3) H0)) (ap (fun x => tRefl t0 x s2 s3) H1)) (ap (fun x => tRefl t0 t1 x s3) H2)) (ap (fun x => tRefl t0 t1 t2 x) H3)).
Qed.

Lemma congr_tIdElim {s0 : term} {s1 : term} {s2 : term} {s3 : term}
  {s4 : term} {s5 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term}
  {t4 : term} {t5 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2)
  (H3 : s3 = t3) (H4 : s4 = t4) (H5 : s5 = t5) :
  tIdElim s0 s1 s2 s3 s4 s5 = tIdElim t0 t1 t2 t3 t4 t5.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans
                  (eq_trans
                     (eq_trans eq_refl
                        (ap (fun x => tIdElim x s1 s2 s3 s4 s5) H0))
                     (ap (fun x => tIdElim t0 x s2 s3 s4 s5) H1))
                  (ap (fun x => tIdElim t0 t1 x s3 s4 s5) H2))
               (ap (fun x => tIdElim t0 t1 t2 x s4 s5) H3))
            (ap (fun x => tIdElim t0 t1 t2 t3 x s5) H4))
         (ap (fun x => tIdElim t0 t1 t2 t3 t4 x) H5)).
Qed.

Lemma congr_tSigW {g : grade} {s0 : term} {s1 : term} {t0 : term} {t1 : term} (H0 : s0 = t0) (H1 : s1 = t1) :
  tSigW g s0 s1 = tSigW g t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tSigW g x s1) H0)) (ap (fun x => tSigW g t0 x) H1)).
Qed.

Lemma congr_tPairW {g : grade} {s0 : term} {s1 : term} {s2 : term} {s3 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tPairW g s0 s1 s2 s3 = tPairW g t0 t1 t2 t3.
Proof.
exact (eq_trans (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tPairW g x s1 s2 s3) H0)) (ap (fun x => tPairW g t0 x s2 s3) H1)) (ap (fun x => tPairW g t0 t1 x s3) H2)) (ap (fun x => tPairW g t0 t1 t2 x) H3)).
Qed.

Lemma congr_tProdRec {r : grade} {g : grade} {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term} {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tProdRec r g s0 s1 s2 = tProdRec r g t0 t1 t2.
Proof.
exact (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tProdRec r g x s1 s2) H0)) (ap (fun x => tProdRec r g t0 x s2) H1)) (ap (fun x => tProdRec r g t0 t1 x) H2)).
Qed.

Lemma congr_tList  {s0 : term} {t0 : term} (H0 : s0 = t0) :
  tList  s0 = tList  t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tList  x) H0)).
Qed.

Lemma congr_tNil  {s0 : term} {t0 : term} (H0 : s0 = t0) :
  tNil  s0 = tNil  t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tNil  x) H0)).
Qed.

Lemma congr_tCons  {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term} {t2 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tCons  s0 s1 s2 = tCons  t0 t1 t2.
Proof.
exact (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tCons  x s1 s2) H0)) (ap (fun x => tCons  t0 x s2) H1)) (ap (fun x => tCons  t0 t1 x) H2)).
Qed.

Lemma congr_tListElim {gp : grade} {gq : grade} {gr : grade} {s0 : term} {s1 : term} {s2 : term} {s3 : term} {s4 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term} {t4 : term} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4) :
  tListElim gp gq gr s0 s1 s2 s3 s4 = tListElim gp gq gr t0 t1 t2 t3 t4.
Proof.
exact (eq_trans (eq_trans (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tListElim gp gq gr x s1 s2 s3 s4) H0)) (ap (fun x => tListElim gp gq gr t0 x s2 s3 s4) H1)) (ap (fun x => tListElim gp gq gr t0 t1 x s3 s4) H2)) (ap (fun x => tListElim gp gq gr t0 t1 t2 x s4) H3)) (ap (fun x => tListElim gp gq gr t0 t1 t2 t3 x) H4)).
Qed.

Lemma congr_tProp : tProp = tProp.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tPrf  {s0 : term} {t0 : term} (H0 : s0 = t0) :
  tPrf  s0 = tPrf  t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tPrf  x) H0)).
Qed.

Lemma congr_tPall {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tPall s0 s1 = tPall t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tPall x s1) H0))
         (ap (fun x => tPall t0 x) H1)).
Qed.

Lemma congr_tPlam {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tPlam s0 s1 = tPlam t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tPlam x s1) H0))
         (ap (fun x => tPlam t0 x) H1)).
Qed.

Lemma congr_tPapp {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tPapp s0 s1 = tPapp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tPapp x s1) H0))
         (ap (fun x => tPapp t0 x) H1)).
Qed.

Lemma congr_tPAbsurd {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tPAbsurd s0 s1 = tPAbsurd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tPAbsurd x s1) H0))
         (ap (fun x => tPAbsurd t0 x) H1)).
Qed.

Lemma congr_tEq {s0 : term} {s1 : term} {s2 : term} {t0 : term} {t1 : term} {t2 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  tEq s0 s1 s2 = tEq t0 t1 t2.
Proof.
exact (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tEq x s1 s2) H0)) (ap (fun x => tEq t0 x s2) H1)) (ap (fun x => tEq t0 t1 x) H2)).
Qed.

Lemma congr_tEqTy {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) :
  tEqTy s0 s1 = tEqTy t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tEqTy x s1) H0)) (ap (fun x => tEqTy t0 x) H1)).
Qed.

Lemma congr_tEqRefl {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) :
  tEqRefl s0 s1 = tEqRefl t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tEqRefl x s1) H0)) (ap (fun x => tEqRefl t0 x) H1)).
Qed.

Lemma congr_tEqTyRefl {s0 : term} {t0 : term}
  (H0 : s0 = t0) :
  tEqTyRefl s0 = tEqTyRefl t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tEqTyRefl x) H0)).
Qed.

Lemma congr_tEqTransp {s0 : term} {s1 : term} {s2 : term} {s3 : term} {s4 : term} {s5 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term} {t4 : term} {t5 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) (H4 : s4 = t4) (H5 : s5 = t5) :
  tEqTransp s0 s1 s2 s3 s4 s5 = tEqTransp t0 t1 t2 t3 t4 t5.
Proof.
exact (eq_trans (eq_trans (eq_trans (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tEqTransp x s1 s2 s3 s4 s5) H0)) (ap (fun x => tEqTransp t0 x s2 s3 s4 s5) H1)) (ap (fun x => tEqTransp t0 t1 x s3 s4 s5) H2)) (ap (fun x => tEqTransp t0 t1 t2 x s4 s5) H3)) (ap (fun x => tEqTransp t0 t1 t2 t3 x s5) H4)) (ap (fun x => tEqTransp t0 t1 t2 t3 t4 x) H5)).
Qed.

Lemma congr_tCast {s0 : term} {s1 : term} {s2 : term} {s3 : term} {t0 : term} {t1 : term} {t2 : term} {t3 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) (H3 : s3 = t3) :
  tCast s0 s1 s2 s3 = tCast t0 t1 t2 t3.
Proof.
exact (eq_trans (eq_trans (eq_trans (eq_trans eq_refl (ap (fun x => tCast x s1 s2 s3) H0)) (ap (fun x => tCast t0 x s2 s3) H1)) (ap (fun x => tCast t0 t1 x s3) H2)) (ap (fun x => tCast t0 t1 t2 x) H3)).
Qed.

Lemma upRen_term_term (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_term (xi_term : nat -> nat) (s : term) {struct s} : term :=
  match s with
  | tRel s0 => tRel (xi_term s0)
  | tSort s0 => tSort s0
  | tProd g s0 s1 =>
      tProd g (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tLambda g s0 s1 =>
      tLambda g (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tApp g s0 s1 => tApp g (ren_term xi_term s0) (ren_term xi_term s1)
  | tNat => tNat
  | tZero => tZero
  | tSucc s0 => tSucc (ren_term xi_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      tNatElim gp gr (ren_term (upRen_term_term xi_term) s0) (ren_term xi_term s1)
        (ren_term xi_term s2) (ren_term xi_term s3)
  | tEmpty => tEmpty
  | tEmptyElim s0 s1 =>
      tEmptyElim (ren_term (upRen_term_term xi_term) s0)
        (ren_term xi_term s1)
  | tSig g s0 s1 =>
      tSig g (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tPair g s0 s1 s2 s3 =>
      tPair g (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
        (ren_term xi_term s2) (ren_term xi_term s3)
  | tFst g s0 => tFst g (ren_term xi_term s0)
  | tSnd g s0 => tSnd g (ren_term xi_term s0)
  | tId s0 s1 s2 =>
      tId (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | tRefl s0 s1 s2 s3 =>
      tRefl (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2) (ren_term xi_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      tIdElim (ren_term xi_term s0) (ren_term xi_term s1)
        (ren_term (upRen_term_term (upRen_term_term xi_term)) s2)
        (ren_term xi_term s3) (ren_term xi_term s4) (ren_term xi_term s5)
  | tSigW g s0 s1 =>
      tSigW g (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      tPairW g (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1) (ren_term xi_term s2) (ren_term xi_term s3)
  | tProdRec r g s0 s1 s2 =>
      tProdRec r g (ren_term (upRen_term_term xi_term) s0) (ren_term xi_term s1) (ren_term (upRen_term_term (upRen_term_term xi_term)) s2)
  | tList s0 =>
      tList (ren_term xi_term s0)
  | tNil s0 =>
      tNil (ren_term xi_term s0)
  | tCons s0 s1 s2 =>
      tCons (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      tListElim gp gq gr (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1) (ren_term xi_term s2) (ren_term xi_term s3) (ren_term xi_term s4)
  | tProp => tProp
  | tPrf s0 =>
      tPrf (ren_term xi_term s0)
  | tPall s0 s1 =>
      tPall (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tPlam s0 s1 =>
      tPlam (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tPapp s0 s1 => tPapp (ren_term xi_term s0) (ren_term xi_term s1)
  | tPAbsurd s0 s1 => tPAbsurd (ren_term xi_term s0) (ren_term xi_term s1)
  | tEq s0 s1 s2 =>
      tEq (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2)
  | tEqTy s0 s1 =>
      tEqTy (ren_term xi_term s0) (ren_term xi_term s1)
  | tEqRefl s0 s1 =>
      tEqRefl (ren_term xi_term s0) (ren_term xi_term s1)
  | tEqTyRefl s0 =>
      tEqTyRefl (ren_term xi_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      tEqTransp (ren_term xi_term s0) (ren_term xi_term s1) (ren_term (upRen_term_term xi_term) s2) (ren_term xi_term s3) (ren_term xi_term s4) (ren_term xi_term s5)
  | tCast s0 s1 s2 s3 =>
      tCast (ren_term xi_term s0) (ren_term xi_term s1) (ren_term xi_term s2) (ren_term xi_term s3)
  end.

Lemma up_term_term (sigma : nat -> term) : nat -> term.
Proof.
exact (scons (tRel var_zero) (funcomp (ren_term shift) sigma)).
Defined.

Fixpoint subst_term (sigma_term : nat -> term) (s : term) {struct s} : 
term :=
  match s with
  | tRel s0 => sigma_term s0
  | tSort s0 => tSort s0
  | tProd g s0 s1 =>
      tProd g (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tLambda g s0 s1 =>
      tLambda g (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tApp g s0 s1 => tApp g (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tNat => tNat
  | tZero => tZero
  | tSucc s0 => tSucc (subst_term sigma_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      tNatElim gp gr (subst_term (up_term_term sigma_term) s0)
        (subst_term sigma_term s1) (subst_term sigma_term s2)
        (subst_term sigma_term s3)
  | tEmpty => tEmpty
  | tEmptyElim s0 s1 =>
      tEmptyElim (subst_term (up_term_term sigma_term) s0)
        (subst_term sigma_term s1)
  | tSig g s0 s1 =>
      tSig g (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tPair g s0 s1 s2 s3 =>
      tPair g (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1) (subst_term sigma_term s2)
        (subst_term sigma_term s3)
  | tFst g s0 => tFst g (subst_term sigma_term s0)
  | tSnd g s0 => tSnd g (subst_term sigma_term s0)
  | tId s0 s1 s2 =>
      tId (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term sigma_term s2)
  | tRefl s0 s1 s2 s3 =>
      tRefl (subst_term sigma_term s0) (subst_term sigma_term s1) (subst_term sigma_term s2) (subst_term sigma_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      tIdElim (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term (up_term_term (up_term_term sigma_term)) s2)
        (subst_term sigma_term s3) (subst_term sigma_term s4)
        (subst_term sigma_term s5)
  | tSigW g s0 s1 =>
      tSigW g (subst_term sigma_term s0) (subst_term (up_term_term sigma_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      tPairW g (subst_term sigma_term s0) (subst_term (up_term_term sigma_term) s1) (subst_term sigma_term s2) (subst_term sigma_term s3)
  | tProdRec r g s0 s1 s2 =>
      tProdRec r g (subst_term (up_term_term sigma_term) s0) (subst_term sigma_term s1) (subst_term (up_term_term (up_term_term sigma_term)) s2)
  | tList s0 =>
      tList (subst_term sigma_term s0)
  | tNil s0 =>
      tNil (subst_term sigma_term s0)
  | tCons s0 s1 s2 =>
      tCons (subst_term sigma_term s0) (subst_term sigma_term s1) (subst_term sigma_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      tListElim gp gq gr (subst_term sigma_term s0) (subst_term (up_term_term sigma_term) s1) (subst_term sigma_term s2) (subst_term sigma_term s3) (subst_term sigma_term s4)
  | tProp => tProp
  | tPrf s0 =>
      tPrf (subst_term sigma_term s0)
  | tPall s0 s1 =>
      tPall (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tPlam s0 s1 =>
      tPlam (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tPapp s0 s1 => tPapp (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tPAbsurd s0 s1 => tPAbsurd (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tEq s0 s1 s2 =>
      tEq (subst_term sigma_term s0) (subst_term sigma_term s1) (subst_term sigma_term s2)
  | tEqTy s0 s1 =>
      tEqTy (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tEqRefl s0 s1 =>
      tEqRefl (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tEqTyRefl s0 =>
      tEqTyRefl (subst_term sigma_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      tEqTransp (subst_term sigma_term s0) (subst_term sigma_term s1) (subst_term (up_term_term sigma_term) s2) (subst_term sigma_term s3) (subst_term sigma_term s4) (subst_term sigma_term s5)
  | tCast s0 s1 s2 s3 =>
      tCast (subst_term sigma_term s0) (subst_term sigma_term s1) (subst_term sigma_term s2) (subst_term sigma_term s3)
  end.

Lemma upId_term_term (sigma : nat -> term) (Eq : forall x, sigma x = tRel x)
  : forall x, up_term_term sigma x = tRel x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_term (sigma_term : nat -> term)
(Eq_term : forall x, sigma_term x = tRel x) (s : term) {struct s} :
subst_term sigma_term s = s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (idSubst_term sigma_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
        (idSubst_term sigma_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s0)
        (idSubst_term sigma_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
        (idSubst_term sigma_term Eq_term s2)
        (idSubst_term sigma_term Eq_term s3)
  | tFst g s0 => congr_tFst (idSubst_term sigma_term Eq_term s0)
  | tSnd g s0 => congr_tSnd (idSubst_term sigma_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1) (idSubst_term sigma_term Eq_term s2) (idSubst_term sigma_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term (up_term_term (up_term_term sigma_term))
           (upId_term_term _ (upId_term_term _ Eq_term)) s2)
        (idSubst_term sigma_term Eq_term s3)
        (idSubst_term sigma_term Eq_term s4)
        (idSubst_term sigma_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (idSubst_term sigma_term Eq_term s0) (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (idSubst_term sigma_term Eq_term s0) (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1) (idSubst_term sigma_term Eq_term s2) (idSubst_term sigma_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s0) (idSubst_term sigma_term Eq_term s1) (idSubst_term (up_term_term (up_term_term sigma_term)) (upId_term_term _ (upId_term_term _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (idSubst_term sigma_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (idSubst_term sigma_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1) (idSubst_term sigma_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (idSubst_term sigma_term Eq_term s0) (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1) (idSubst_term sigma_term Eq_term s2) (idSubst_term sigma_term Eq_term s3) (idSubst_term sigma_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (idSubst_term sigma_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1) (idSubst_term sigma_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (idSubst_term sigma_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1) (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s2) (idSubst_term sigma_term Eq_term s3) (idSubst_term sigma_term Eq_term s4) (idSubst_term sigma_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (idSubst_term sigma_term Eq_term s0) (idSubst_term sigma_term Eq_term s1) (idSubst_term sigma_term Eq_term s2) (idSubst_term sigma_term Eq_term s3)
  end.

Lemma upExtRen_term_term (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_term_term xi x = upRen_term_term zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat)
(Eq_term : forall x, xi_term x = zeta_term x) (s : term) {struct s} :
ren_term xi_term s = ren_term zeta_term s :=
  match s with
  | tRel s0 => ap (tRel) (Eq_term s0)
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (extRen_term xi_term zeta_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
        (extRen_term xi_term zeta_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
        (extRen_term xi_term zeta_term Eq_term s2)
        (extRen_term xi_term zeta_term Eq_term s3)
  | tFst g s0 => congr_tFst (extRen_term xi_term zeta_term Eq_term s0)
  | tSnd g s0 => congr_tSnd (extRen_term xi_term zeta_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1) (extRen_term xi_term zeta_term Eq_term s2) (extRen_term xi_term zeta_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term (upRen_term_term (upRen_term_term xi_term))
           (upRen_term_term (upRen_term_term zeta_term))
           (upExtRen_term_term _ _ (upExtRen_term_term _ _ Eq_term)) s2)
        (extRen_term xi_term zeta_term Eq_term s3)
        (extRen_term xi_term zeta_term Eq_term s4)
        (extRen_term xi_term zeta_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (extRen_term xi_term zeta_term Eq_term s0) (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upExtRen_term_term _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (extRen_term xi_term zeta_term Eq_term s0) (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upExtRen_term_term _ _ Eq_term) s1) (extRen_term xi_term zeta_term Eq_term s2) (extRen_term xi_term zeta_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upExtRen_term_term _ _ Eq_term) s0) (extRen_term xi_term zeta_term Eq_term s1) (extRen_term (upRen_term_term (upRen_term_term xi_term)) (upRen_term_term (upRen_term_term zeta_term)) (upExtRen_term_term _ _ (upExtRen_term_term _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (extRen_term xi_term zeta_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (extRen_term xi_term zeta_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1) (extRen_term xi_term zeta_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (extRen_term xi_term zeta_term Eq_term s0) (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upExtRen_term_term _ _ Eq_term) s1) (extRen_term xi_term zeta_term Eq_term s2) (extRen_term xi_term zeta_term Eq_term s3) (extRen_term xi_term zeta_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (extRen_term xi_term zeta_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1) (extRen_term xi_term zeta_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (extRen_term xi_term zeta_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1) (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upExtRen_term_term _ _ Eq_term) s2) (extRen_term xi_term zeta_term Eq_term s3) (extRen_term xi_term zeta_term Eq_term s4) (extRen_term xi_term zeta_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (extRen_term xi_term zeta_term Eq_term s0) (extRen_term xi_term zeta_term Eq_term s1) (extRen_term xi_term zeta_term Eq_term s2) (extRen_term xi_term zeta_term Eq_term s3)
  end.

Lemma upExt_term_term (sigma : nat -> term) (tau : nat -> term)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_term_term sigma x = up_term_term tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_term (sigma_term : nat -> term) (tau_term : nat -> term)
(Eq_term : forall x, sigma_term x = tau_term x) (s : term) {struct s} :
subst_term sigma_term s = subst_term tau_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (ext_term sigma_term tau_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
        (ext_term sigma_term tau_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
        (ext_term sigma_term tau_term Eq_term s2)
        (ext_term sigma_term tau_term Eq_term s3)
  | tFst g s0 => congr_tFst (ext_term sigma_term tau_term Eq_term s0)
  | tSnd g s0 => congr_tSnd (ext_term sigma_term tau_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1) (ext_term sigma_term tau_term Eq_term s2) (ext_term sigma_term tau_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term (up_term_term (up_term_term sigma_term))
           (up_term_term (up_term_term tau_term))
           (upExt_term_term _ _ (upExt_term_term _ _ Eq_term)) s2)
        (ext_term sigma_term tau_term Eq_term s3)
        (ext_term sigma_term tau_term Eq_term s4)
        (ext_term sigma_term tau_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (ext_term sigma_term tau_term Eq_term s0) (ext_term (up_term_term sigma_term) (up_term_term tau_term) (upExt_term_term _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (ext_term sigma_term tau_term Eq_term s0) (ext_term (up_term_term sigma_term) (up_term_term tau_term) (upExt_term_term _ _ Eq_term) s1) (ext_term sigma_term tau_term Eq_term s2) (ext_term sigma_term tau_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (ext_term (up_term_term sigma_term) (up_term_term tau_term) (upExt_term_term _ _ Eq_term) s0) (ext_term sigma_term tau_term Eq_term s1) (ext_term (up_term_term (up_term_term sigma_term)) (up_term_term (up_term_term tau_term)) (upExt_term_term _ _ (upExt_term_term _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (ext_term sigma_term tau_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (ext_term sigma_term tau_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1) (ext_term sigma_term tau_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (ext_term sigma_term tau_term Eq_term s0) (ext_term (up_term_term sigma_term) (up_term_term tau_term) (upExt_term_term _ _ Eq_term) s1) (ext_term sigma_term tau_term Eq_term s2) (ext_term sigma_term tau_term Eq_term s3) (ext_term sigma_term tau_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (ext_term sigma_term tau_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1) (ext_term sigma_term tau_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (ext_term sigma_term tau_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1) (ext_term (up_term_term sigma_term) (up_term_term tau_term) (upExt_term_term _ _ Eq_term) s2) (ext_term sigma_term tau_term Eq_term s3) (ext_term sigma_term tau_term Eq_term s4) (ext_term sigma_term tau_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (ext_term sigma_term tau_term Eq_term s0) (ext_term sigma_term tau_term Eq_term s1) (ext_term sigma_term tau_term Eq_term s2) (ext_term sigma_term tau_term Eq_term s3)
  end.

Lemma up_ren_ren_term_term (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_term_term zeta) (upRen_term_term xi) x =
  upRen_term_term rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat)
(rho_term : nat -> nat)
(Eq_term : forall x, funcomp zeta_term xi_term x = rho_term x) (s : term)
{struct s} : ren_term zeta_term (ren_term xi_term s) = ren_term rho_term s :=
  match s with
  | tRel s0 => ap (tRel) (Eq_term s0)
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 =>
      congr_tSucc (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tFst g s0 =>
      congr_tFst (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tSnd g s0 =>
      congr_tSnd (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1) (compRenRen_term xi_term zeta_term rho_term Eq_term s2) (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term (upRen_term_term (upRen_term_term xi_term))
           (upRen_term_term (upRen_term_term zeta_term))
           (upRen_term_term (upRen_term_term rho_term))
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_term)) s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s4)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s1) (compRenRen_term xi_term zeta_term rho_term Eq_term s2) (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1) (compRenRen_term (upRen_term_term (upRen_term_term xi_term)) (upRen_term_term (upRen_term_term zeta_term)) (upRen_term_term (upRen_term_term rho_term)) (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1) (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s1) (compRenRen_term xi_term zeta_term rho_term Eq_term s2) (compRenRen_term xi_term zeta_term rho_term Eq_term s3) (compRenRen_term xi_term zeta_term rho_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1) (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1) (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term) (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s2) (compRenRen_term xi_term zeta_term rho_term Eq_term s3) (compRenRen_term xi_term zeta_term rho_term Eq_term s4) (compRenRen_term xi_term zeta_term rho_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (compRenRen_term xi_term zeta_term rho_term Eq_term s0) (compRenRen_term xi_term zeta_term rho_term Eq_term s1) (compRenRen_term xi_term zeta_term rho_term Eq_term s2) (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  end.

Lemma up_ren_subst_term_term (xi : nat -> nat) (tau : nat -> term)
  (theta : nat -> term) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_term_term tau) (upRen_term_term xi) x = up_term_term theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_term (xi_term : nat -> nat) (tau_term : nat -> term)
(theta_term : nat -> term)
(Eq_term : forall x, funcomp tau_term xi_term x = theta_term x) (s : term)
{struct s} :
subst_term tau_term (ren_term xi_term s) = subst_term theta_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
  | tLambda g s0 s1 =>
      congr_tLambda
        (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
  | tApp g s0 s1 =>
      congr_tApp (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 =>
      congr_tSucc (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s2)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s2)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s3)
  | tFst g s0 =>
      congr_tFst (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tSnd g s0 =>
      congr_tSnd (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1) (compRenSubst_term xi_term tau_term theta_term Eq_term s2) (compRenSubst_term xi_term tau_term theta_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim
        (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
        (compRenSubst_term (upRen_term_term (upRen_term_term xi_term))
           (up_term_term (up_term_term tau_term))
           (up_term_term (up_term_term theta_term))
           (up_ren_subst_term_term _ _ _
              (up_ren_subst_term_term _ _ _ Eq_term))
           s2)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s3)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s4)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term) (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term) (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term) s1) (compRenSubst_term xi_term tau_term theta_term Eq_term s2) (compRenSubst_term xi_term tau_term theta_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term) (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term) s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1) (compRenSubst_term (upRen_term_term (upRen_term_term xi_term)) (up_term_term (up_term_term tau_term)) (up_term_term (up_term_term theta_term)) (up_ren_subst_term_term _ _ _ (up_ren_subst_term_term _ _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1) (compRenSubst_term xi_term tau_term theta_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term) (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term) s1) (compRenSubst_term xi_term tau_term theta_term Eq_term s2) (compRenSubst_term xi_term tau_term theta_term Eq_term s3) (compRenSubst_term xi_term tau_term theta_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall
        (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
  | tPlam s0 s1 =>
      congr_tPlam
        (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
  | tPapp s0 s1 =>
      congr_tPapp (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1) (compRenSubst_term xi_term tau_term theta_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1) (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term) (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term) s2) (compRenSubst_term xi_term tau_term theta_term Eq_term s3) (compRenSubst_term xi_term tau_term theta_term Eq_term s4) (compRenSubst_term xi_term tau_term theta_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (compRenSubst_term xi_term tau_term theta_term Eq_term s0) (compRenSubst_term xi_term tau_term theta_term Eq_term s1) (compRenSubst_term xi_term tau_term theta_term Eq_term s2) (compRenSubst_term xi_term tau_term theta_term Eq_term s3)
  end.

Lemma up_subst_ren_term_term (sigma : nat -> term) (zeta_term : nat -> nat)
  (theta : nat -> term)
  (Eq : forall x, funcomp (ren_term zeta_term) sigma x = theta x) :
  forall x,
  funcomp (ren_term (upRen_term_term zeta_term)) (up_term_term sigma) x =
  up_term_term theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_term shift (upRen_term_term zeta_term)
                (funcomp shift zeta_term) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_term zeta_term shift (funcomp shift zeta_term)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_term shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_term (sigma_term : nat -> term)
(zeta_term : nat -> nat) (theta_term : nat -> term)
(Eq_term : forall x, funcomp (ren_term zeta_term) sigma_term x = theta_term x)
(s : term) {struct s} :
ren_term zeta_term (subst_term sigma_term s) = subst_term theta_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 =>
      congr_tSucc
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3)
  | tFst g s0 =>
      congr_tFst
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tSnd g s0 =>
      congr_tSnd
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
        (compSubstRen_term (up_term_term (up_term_term sigma_term))
           (upRen_term_term (upRen_term_term zeta_term))
           (up_term_term (up_term_term theta_term))
           (up_subst_ren_term_term _ _ _
              (up_subst_ren_term_term _ _ _ Eq_term))
           s2)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s4)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term (up_term_term sigma_term) (upRen_term_term zeta_term) (up_term_term theta_term) (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term (up_term_term sigma_term) (upRen_term_term zeta_term) (up_term_term theta_term) (up_subst_ren_term_term _ _ _ Eq_term) s1) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (compSubstRen_term (up_term_term sigma_term) (upRen_term_term zeta_term) (up_term_term theta_term) (up_subst_ren_term_term _ _ _ Eq_term) s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1) (compSubstRen_term (up_term_term (up_term_term sigma_term)) (upRen_term_term (upRen_term_term zeta_term)) (up_term_term (up_term_term theta_term)) (up_subst_ren_term_term _ _ _ (up_subst_ren_term_term _ _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term (up_term_term sigma_term) (upRen_term_term zeta_term) (up_term_term theta_term) (up_subst_ren_term_term _ _ _ Eq_term) s1) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1) (compSubstRen_term (up_term_term sigma_term) (upRen_term_term zeta_term) (up_term_term theta_term) (up_subst_ren_term_term _ _ _ Eq_term) s2) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s4) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s2) (compSubstRen_term sigma_term zeta_term theta_term Eq_term s3)
  end.

Lemma up_subst_subst_term_term (sigma : nat -> term) (tau_term : nat -> term)
  (theta : nat -> term)
  (Eq : forall x, funcomp (subst_term tau_term) sigma x = theta x) :
  forall x,
  funcomp (subst_term (up_term_term tau_term)) (up_term_term sigma) x =
  up_term_term theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_term shift (up_term_term tau_term)
                (funcomp (up_term_term tau_term) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_term tau_term shift
                      (funcomp (ren_term shift) tau_term) (fun x => eq_refl)
                      (sigma n')))
                (ap (ren_term shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_term (sigma_term : nat -> term)
(tau_term : nat -> term) (theta_term : nat -> term)
(Eq_term : forall x,
           funcomp (subst_term tau_term) sigma_term x = theta_term x)
(s : term) {struct s} :
subst_term tau_term (subst_term sigma_term s) = subst_term theta_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 =>
      congr_tSucc
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3)
  | tFst g s0 =>
      congr_tFst
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tSnd g s0 =>
      congr_tSnd
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
        (compSubstSubst_term (up_term_term (up_term_term sigma_term))
           (up_term_term (up_term_term tau_term))
           (up_term_term (up_term_term theta_term))
           (up_subst_subst_term_term _ _ _
              (up_subst_subst_term_term _ _ _ Eq_term))
           s2)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s4)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term (up_term_term sigma_term) (up_term_term tau_term) (up_term_term theta_term) (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term (up_term_term sigma_term) (up_term_term tau_term) (up_term_term theta_term) (up_subst_subst_term_term _ _ _ Eq_term) s1) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (compSubstSubst_term (up_term_term sigma_term) (up_term_term tau_term) (up_term_term theta_term) (up_subst_subst_term_term _ _ _ Eq_term) s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1) (compSubstSubst_term (up_term_term (up_term_term sigma_term)) (up_term_term (up_term_term tau_term)) (up_term_term (up_term_term theta_term)) (up_subst_subst_term_term _ _ _ (up_subst_subst_term_term _ _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term (up_term_term sigma_term) (up_term_term tau_term) (up_term_term theta_term) (up_subst_subst_term_term _ _ _ Eq_term) s1) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1) (compSubstSubst_term (up_term_term sigma_term) (up_term_term tau_term) (up_term_term theta_term) (up_subst_subst_term_term _ _ _ Eq_term) s2) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s4) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s2) (compSubstSubst_term sigma_term tau_term theta_term Eq_term s3)
  end.

Lemma renRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat) (s : term)
  :
  ren_term zeta_term (ren_term xi_term s) =
  ren_term (funcomp zeta_term xi_term) s.
Proof.
exact (compRenRen_term xi_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_term_pointwise (xi_term : nat -> nat) (zeta_term : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_term zeta_term) (ren_term xi_term))
    (ren_term (funcomp zeta_term xi_term)).
Proof.
exact (fun s => compRenRen_term xi_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_term (xi_term : nat -> nat) (tau_term : nat -> term)
  (s : term) :
  subst_term tau_term (ren_term xi_term s) =
  subst_term (funcomp tau_term xi_term) s.
Proof.
exact (compRenSubst_term xi_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_term_pointwise (xi_term : nat -> nat) (tau_term : nat -> term)
  :
  pointwise_relation _ eq (funcomp (subst_term tau_term) (ren_term xi_term))
    (subst_term (funcomp tau_term xi_term)).
Proof.
exact (fun s => compRenSubst_term xi_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma substRen_term (sigma_term : nat -> term) (zeta_term : nat -> nat)
  (s : term) :
  ren_term zeta_term (subst_term sigma_term s) =
  subst_term (funcomp (ren_term zeta_term) sigma_term) s.
Proof.
exact (compSubstRen_term sigma_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma substRen_term_pointwise (sigma_term : nat -> term)
  (zeta_term : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_term zeta_term) (subst_term sigma_term))
    (subst_term (funcomp (ren_term zeta_term) sigma_term)).
Proof.
exact (fun s => compSubstRen_term sigma_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_term (sigma_term : nat -> term) (tau_term : nat -> term)
  (s : term) :
  subst_term tau_term (subst_term sigma_term s) =
  subst_term (funcomp (subst_term tau_term) sigma_term) s.
Proof.
exact (compSubstSubst_term sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_term_pointwise (sigma_term : nat -> term)
  (tau_term : nat -> term) :
  pointwise_relation _ eq
    (funcomp (subst_term tau_term) (subst_term sigma_term))
    (subst_term (funcomp (subst_term tau_term) sigma_term)).
Proof.
exact (fun s =>
       compSubstSubst_term sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_term_term (xi : nat -> nat) (sigma : nat -> term)
  (Eq : forall x, funcomp (tRel) xi x = sigma x) :
  forall x, funcomp (tRel) (upRen_term_term xi) x = up_term_term sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_term (xi_term : nat -> nat) (sigma_term : nat -> term)
(Eq_term : forall x, funcomp (tRel) xi_term x = sigma_term x) (s : term)
{struct s} : ren_term xi_term s = subst_term sigma_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd g s0 s1 =>
      congr_tProd (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
  | tLambda g s0 s1 =>
      congr_tLambda (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
  | tApp g s0 s1 =>
      congr_tApp (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tNatElim gp gr s0 s1 s2 s3 =>
      congr_tNatElim
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
        (rinst_inst_term xi_term sigma_term Eq_term s2)
        (rinst_inst_term xi_term sigma_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tSig g s0 s1 =>
      congr_tSig (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
  | tPair g s0 s1 s2 s3 =>
      congr_tPair (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
        (rinst_inst_term xi_term sigma_term Eq_term s2)
        (rinst_inst_term xi_term sigma_term Eq_term s3)
  | tFst g s0 => congr_tFst (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tSnd g s0 => congr_tSnd (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
        (rinst_inst_term xi_term sigma_term Eq_term s2)
  | tRefl s0 s1 s2 s3 =>
      congr_tRefl (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1) (rinst_inst_term xi_term sigma_term Eq_term s2) (rinst_inst_term xi_term sigma_term Eq_term s3)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
        (rinst_inst_term (upRen_term_term (upRen_term_term xi_term))
           (up_term_term (up_term_term sigma_term))
           (rinstInst_up_term_term _ _ (rinstInst_up_term_term _ _ Eq_term))
           s2)
        (rinst_inst_term xi_term sigma_term Eq_term s3)
        (rinst_inst_term xi_term sigma_term Eq_term s4)
        (rinst_inst_term xi_term sigma_term Eq_term s5)
  | tSigW g s0 s1 =>
      congr_tSigW (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term) (rinstInst_up_term_term _ _ Eq_term) s1)
  | tPairW g s0 s1 s2 s3 =>
      congr_tPairW (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term) (rinstInst_up_term_term _ _ Eq_term) s1) (rinst_inst_term xi_term sigma_term Eq_term s2) (rinst_inst_term xi_term sigma_term Eq_term s3)
  | tProdRec r g s0 s1 s2 =>
      congr_tProdRec (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term) (rinstInst_up_term_term _ _ Eq_term) s0) (rinst_inst_term xi_term sigma_term Eq_term s1) (rinst_inst_term (upRen_term_term (upRen_term_term xi_term)) (up_term_term (up_term_term sigma_term)) (rinstInst_up_term_term _ _ (rinstInst_up_term_term _ _ Eq_term)) s2)
  | tList s0 =>
      congr_tList (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tNil s0 =>
      congr_tNil (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tCons s0 s1 s2 =>
      congr_tCons (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1) (rinst_inst_term xi_term sigma_term Eq_term s2)
  | tListElim gp gq gr s0 s1 s2 s3 s4 =>
      congr_tListElim (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term) (rinstInst_up_term_term _ _ Eq_term) s1) (rinst_inst_term xi_term sigma_term Eq_term s2) (rinst_inst_term xi_term sigma_term Eq_term s3) (rinst_inst_term xi_term sigma_term Eq_term s4)
  | tProp => congr_tProp
  | tPrf s0 =>
      congr_tPrf (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tPall s0 s1 =>
      congr_tPall (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
  | tPlam s0 s1 =>
      congr_tPlam (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
  | tPapp s0 s1 =>
      congr_tPapp (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tPAbsurd s0 s1 =>
      congr_tPAbsurd (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tEq s0 s1 s2 =>
      congr_tEq (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1) (rinst_inst_term xi_term sigma_term Eq_term s2)
  | tEqTy s0 s1 =>
      congr_tEqTy (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tEqRefl s0 s1 =>
      congr_tEqRefl (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tEqTyRefl s0 =>
      congr_tEqTyRefl (rinst_inst_term xi_term sigma_term Eq_term s0)
  | tEqTransp s0 s1 s2 s3 s4 s5 =>
      congr_tEqTransp (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1) (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term) (rinstInst_up_term_term _ _ Eq_term) s2) (rinst_inst_term xi_term sigma_term Eq_term s3) (rinst_inst_term xi_term sigma_term Eq_term s4) (rinst_inst_term xi_term sigma_term Eq_term s5)
  | tCast s0 s1 s2 s3 =>
      congr_tCast (rinst_inst_term xi_term sigma_term Eq_term s0) (rinst_inst_term xi_term sigma_term Eq_term s1) (rinst_inst_term xi_term sigma_term Eq_term s2) (rinst_inst_term xi_term sigma_term Eq_term s3)
  end.

Lemma rinstInst'_term (xi_term : nat -> nat) (s : term) :
  ren_term xi_term s = subst_term (funcomp (tRel) xi_term) s.
Proof.
exact (rinst_inst_term xi_term _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_term_pointwise (xi_term : nat -> nat) :
  pointwise_relation _ eq (ren_term xi_term)
    (subst_term (funcomp (tRel) xi_term)).
Proof.
exact (fun s => rinst_inst_term xi_term _ (fun n => eq_refl) s).
Qed.

Lemma instId'_term (s : term) : subst_term (tRel) s = s.
Proof.
exact (idSubst_term (tRel) (fun n => eq_refl) s).
Qed.

Lemma instId'_term_pointwise : pointwise_relation _ eq (subst_term (tRel)) id.
Proof.
exact (fun s => idSubst_term (tRel) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_term (s : term) : ren_term id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_term s) (rinstInst'_term id s)).
Qed.

Lemma rinstId'_term_pointwise : pointwise_relation _ eq (@ren_term id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_term s) (rinstInst'_term id s)).
Qed.

Lemma varL'_term (sigma_term : nat -> term) (x : nat) :
  subst_term sigma_term (tRel x) = sigma_term x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_term_pointwise (sigma_term : nat -> term) :
  pointwise_relation _ eq (funcomp (subst_term sigma_term) (tRel)) sigma_term.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_term (xi_term : nat -> nat) (x : nat) :
  ren_term xi_term (tRel x) = tRel (xi_term x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_term_pointwise (xi_term : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_term xi_term) (tRel))
    (funcomp (tRel) xi_term).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_term X Y :=
    up_term : X -> Y.

#[global] Instance Subst_term : (Subst1 _ _ _) := @subst_term.

#[global] Instance Up_term_term : (Up_term _ _) := @up_term_term.

#[global] Instance Ren_term : (Ren1 _ _ _) := @ren_term.

#[global]
Instance VarInstance_term : (Var _ _) := @tRel.

Notation "s [ sigma_term ]" := (subst_term sigma_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__term" := up_term (only printing)  : subst_scope.

Notation "↑__term" := up_term_term (only printing)  : subst_scope.

Notation "s ⟨ xi_term ⟩" := (ren_term xi_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := tRel ( at level 1, only printing)  : subst_scope.

Notation "x '__term'" := (@ids _ _ VarInstance_term x)
( at level 5, format "x __term", only printing)  : subst_scope.

Notation "x '__term'" := (tRel x) ( at level 5, format "x __term")  :
subst_scope.

#[global]
Instance subst_term_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_term)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => subst_term f_term s = subst_term g_term t')
         (ext_term f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance subst_term_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_term)).
Proof.
exact (fun f_term g_term Eq_term s => ext_term f_term g_term Eq_term s).
Qed.

#[global]
Instance ren_term_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_term)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => ren_term f_term s = ren_term g_term t')
         (extRen_term f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance ren_term_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_term)).
Proof.
exact (fun f_term g_term Eq_term s => extRen_term f_term g_term Eq_term s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                      Up_term_term, Up_term, up_term, Subst_term, Subst1,
                      subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_term, Var, ids,
                                            Ren_term, Ren1, ren1,
                                            Up_term_term, Up_term, up_term,
                                            Subst_term, Subst1, subst1 
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_term_pointwise
                 | progress setoid_rewrite substSubst_term
                 | progress setoid_rewrite substRen_term_pointwise
                 | progress setoid_rewrite substRen_term
                 | progress setoid_rewrite renSubst_term_pointwise
                 | progress setoid_rewrite renSubst_term
                 | progress setoid_rewrite renRen'_term_pointwise
                 | progress setoid_rewrite renRen_term
                 | progress setoid_rewrite varLRen'_term_pointwise
                 | progress setoid_rewrite varLRen'_term
                 | progress setoid_rewrite varL'_term_pointwise
                 | progress setoid_rewrite varL'_term
                 | progress setoid_rewrite rinstId'_term_pointwise
                 | progress setoid_rewrite rinstId'_term
                 | progress setoid_rewrite instId'_term_pointwise
                 | progress setoid_rewrite instId'_term
                 | progress unfold up_term_term, upRen_term_term, up_ren
                 | progress cbn[subst_term ren_term]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                  Up_term_term, Up_term, up_term, Subst_term, Subst1, subst1
                  in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_term_pointwise;
                  try setoid_rewrite rinstInst'_term.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_term_pointwise;
                  try setoid_rewrite_left rinstInst'_term.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_term: rewrite.

#[global] Hint Opaque ren_term: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

