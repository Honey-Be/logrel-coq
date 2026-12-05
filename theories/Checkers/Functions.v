(** * LogRel.Checkers.Functions: conversion and type-checker implementation. *)
From Stdlib Require Import Nat Lia PeanoNat.
From Equations Require Import Equations.
From PartialFun Require Import Monad PartialFun MonadExn.
From LogRel Require Import Utils BasicAst AutoSubst.Extra Context NormalForms.

Import MonadNotations.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Universes.

(** Boilerplate which should go to PartialFun eventually *)

Definition callTypesFactory I (F : I -> Type) (f : forall i, F i) (pfuns : forall (i :I), PFun (f i)) : CallTypes I := {|
  ct_src i := psrc (f i) ;
  ct_tgt i := ptgt (f i) ;
|}.

#[program]
Definition callablePropsFactory I (F : I -> Type) (f : forall i, F i) (pfuns : forall (i :I), PFun (f i))
  : CallableProps (callTypesFactory I F f pfuns) := {|
  cp_graph i := pgraph (f i) ;
  cp_fueled i := pfueled (f i) ;
  cp_def i := pdef (f i)
|}.
Next Obligation. intros. eapply pgraph_fun. all: eassumption. Qed.
Next Obligation. intros; now eapply pfueled_graph. Qed.
Next Obligation. intros; now eapply pdef_graph. Qed.

#[export]Instance CallEmpty : CallTypes False | 5 :=
  callTypesFactory False
        (False_rect _)
        (fun bot => match bot return False_rect _ bot with end)
        (fun bot => match bot return PFun@{Set Set Set} _ with end).

#[export]Instance CallablePropsEmpty : CallableProps CallEmpty | 5 :=
  callablePropsFactory False
    (False_rect _)
    (fun bot => match bot return False_rect _ bot with end)
    (fun bot => match bot return PFun@{Set Set Set} _ with end).

Inductive Sing {F} (f : F) : Set := mkSing.
Inductive Duo {F1 F2} (f1 : F1) (f2 : F2) := mkLeft | mkRight.

Arguments mkLeft {_ _} _ {_}.
Arguments mkRight {_ _} {_} _.

#[global]
Instance callTypesSing {F} (f : F) `{PFun F f} : CallTypes (Sing f) :=
  callTypesFactory _ (fun _ => F) (fun _ => f) (fun _ => _).

#[global]
Instance callablePropsSing {F} (f : F) `{PFun F f} : CallableProps (callTypesSing f) :=
  callablePropsFactory _ (fun _ => F) (fun _ => f) (fun _ => _).

#[global]
Instance callTypesDuo {F1 F2} (f1 : F1) (f2 : F2) `{PFun F1 f1, PFun F2 f2} : CallTypes (Duo f1 f2) :=
  let F := fun x : Duo f1 f2 => match x with mkLeft _ => F1 | mkRight _ => F2 end in
  let f := fun x : Duo f1 f2 => match x as x return F x with
                                | mkLeft _ => f1 | mkRight _ => f2 end in
  let pfun := fun x : Duo f1 f2 => match x as x return PFun (f x) with
                                | mkLeft _ => _ | mkRight _ => _ end in
  callTypesFactory _ F f pfun.

#[global]
Instance callablePropsDuo {F1 F2} (f1 : F1) (f2 : F2) `{PFun F1 f1, PFun F2 f2} : CallableProps (callTypesDuo f1 f2) :=
  let F := fun x : Duo f1 f2 => match x with mkLeft _ => F1 | mkRight _ => F2 end in
  let f := fun x : Duo f1 f2 => match x as x return F x with
                                | mkLeft _ => f1 | mkRight _ => f2 end in
  let pfun := fun x : Duo f1 f2 => match x as x return PFun (f x) with
                                | mkLeft _ => _ | mkRight _ => _ end in
  callablePropsFactory _ F f pfun.

Definition call_single {F}
  (f : F) `{PFun F f} {A B} := ext_call (mkSing f) (A:=A) (B:=B).


(* The combinator rec throws in a return branch with a type 
  necessarily convertible to the exception errors type, but the syntactic 
  mismatch between the 2 types prevents `rec_graph` from `apply`ing.
  This tactic fixes the type in the return branch to what's expected
  syntactically. *)
  Ltac patch_rec_ret :=
    try (unfold rec;
    match goal with 
    | |- orec_graph _ (_rec _ (fun _ : ?Bx => _)) ?hBa => 
      let Ba := type of hBa in change Bx with Ba
    end).




#[global]
Obligation Tactic := idtac.

Definition ok {M} `{Monad M} : M unit := ret tt.

Inductive errors : Type :=
  | variable_not_in_context : errors
  | head_mismatch : errors
  | variable_mismatch : errors
  | destructor_mismatch : errors
  | conv_error : errors
  | type_error : errors.

(** ** Grade comparison (graded fork) *)
(** A separate name, so that proofs can tell grade tests from variable tests. *)
Definition grade_eqb (g g' : grade) : bool := Nat.eqb g g'.

Lemma grade_eqb_true g g' : grade_eqb g g' = true -> g = g'.
Proof. apply PeanoNat.Nat.eqb_eq. Qed.

Lemma grade_eqb_false g g' : grade_eqb g g' = false -> g <> g'.
Proof. apply PeanoNat.Nat.eqb_neq. Qed.

Lemma grade_eqb_refl g : grade_eqb g g = true.
Proof. apply PeanoNat.Nat.eqb_refl. Qed.

Ltac grade_eqs :=
  repeat match goal with
  | H : andb (grade_eqb _ _) (grade_eqb _ _) = true |- _ =>
      apply Bool.andb_true_iff in H as [? ?]
  | H : andb (grade_eqb _ _) (andb _ _) = true |- _ =>
      apply Bool.andb_true_iff in H as [? ?]
  | H : grade_eqb _ _ = true |- _ => apply grade_eqb_true in H; subst
  end.

(** ** Views: various ways to view terms/pairs of terms *)
(** This factors the work of branching on various features of terms, whether they are
types, whnf, pairs of such, etc. *)

Section Views.

  Variant tm_view1 : term -> Type :=
    | tm_view1_type {t} : ty_entry t -> tm_view1 t
    | tm_view1_fun g A t : tm_view1 (tLambda g A t)
    | tm_view1_rel n : tm_view1 (tRel n)
    | tm_view1_nat {t} : nat_entry t -> tm_view1 t
    | tm_view1_sig g A B a b : tm_view1 (tPair g A B a b)
    | tm_view1_id A x : tm_view1 (tRefl A x)
    | tm_view1_sigW g A B a b : tm_view1 (tPairW g A B a b)
    | tm_view1_nil A : tm_view1 (tNil A)
    | tm_view1_cons A hd tl : tm_view1 (tCons A hd tl)
    | tm_view1_pall A B : tm_view1 (tPall A B)
    | tm_view1_plam A t : tm_view1 (tPlam A t)
    | tm_view1_papp f a : tm_view1 (tPapp f a)
    | tm_view1_pabsurd A e : tm_view1 (tPAbsurd A e)
    | tm_view1_dest t (s : dest_entry) : tm_view1 (zip1 t s).

  Definition build_tm_view1 t : tm_view1 t :=
    match t with
    | tRel n => tm_view1_rel n
    | tSort s => tm_view1_type (eSort s)
    | tProd g A B => tm_view1_type (eProd g A B)
    | tLambda g A t => tm_view1_fun g A t
    | tApp g t u => tm_view1_dest t (eApp g u)
    | tNat => tm_view1_type (eNat)
    | tZero => tm_view1_nat (eZero)
    | tSucc t => tm_view1_nat (eSucc t)
    | tNatElim gp gq P hs hz t => tm_view1_dest t (eNatElim gp gq P hs hz)
    | tEmpty => tm_view1_type (eEmpty)
    | tEmptyElim P t => tm_view1_dest t (eEmptyElim P)
    | tSig g A B => tm_view1_type (eSig g A B)
    | tPair g A B a b => tm_view1_sig g A B a b
    | tFst g t => tm_view1_dest t (eFst g)
    | tSnd g t => tm_view1_dest t (eSnd g)
    | tId A x y => tm_view1_type (eId A x y)
    | tRefl A x => tm_view1_id A x
    | tIdElim A x P hr y e => tm_view1_dest e (eIdElim A x P hr y)
    | tSigW g A B => tm_view1_type (eSigW g A B)
    | tPairW g A B a b => tm_view1_sigW g A B a b
    | tProdRec r g C t u => tm_view1_dest t (eProdRec r g C u)
    | tList A => tm_view1_type (eList A)
    | tNil A => tm_view1_nil A
    | tCons A hd tl => tm_view1_cons A hd tl
    | tListElim gp gq gr A P hn hc l => tm_view1_dest l (eListElim gp gq gr A P hn hc)
    | tProp => tm_view1_type eProp
    | tPrf P => tm_view1_type (ePrf P)
    | tPall A B => tm_view1_pall A B
    | tPlam A t => tm_view1_plam A t
    | tPapp f a => tm_view1_papp f a
    | tPAbsurd A e => tm_view1_pabsurd A e
    end.

  Variant ne_view1 : term -> Type :=
    | ne_view1_rel n : ne_view1 (tRel n)
    | ne_view1_pabsurd A e : ne_view1 (tPAbsurd A e)
    | ne_view1_dest t s : ne_view1 (zip1 t s).

  Variant nf_view1 : term -> Type :=
    | nf_view1_type {t} : ty_entry t -> nf_view1 t
    | nf_view1_fun g A t : nf_view1 (tLambda g A t)
    | nf_view1_nat {t} : nat_entry t -> nf_view1 t
    | nf_view1_sig g A B a b : nf_view1 (tPair g A B a b)
    | nf_view1_id A x : nf_view1 (tRefl A x)
    | nf_view1_sigW g A B a b : nf_view1 (tPairW g A B a b)
    | nf_view1_nil A : nf_view1 (tNil A)
    | nf_view1_cons A hd tl : nf_view1 (tCons A hd tl)
    | nf_view1_pall A B : nf_view1 (tPall A B)
    | nf_view1_plam A t : nf_view1 (tPlam A t)
    | nf_view1_papp f a : nf_view1 (tPapp f a)
    | nf_view1_ne {t} : ne_view1 t -> nf_view1 t.

  Definition build_nf_view1 t : nf_view1 t :=
    match t with
    | tRel n => nf_view1_ne (ne_view1_rel n)
    | tSort s => nf_view1_type (eSort s)
    | tProd g A B => nf_view1_type (eProd g A B)
    | tLambda g A t => nf_view1_fun g A t
    | tApp g t u => nf_view1_ne (ne_view1_dest t (eApp g u))
    | tNat => nf_view1_type (eNat)
    | tZero => nf_view1_nat (eZero)
    | tSucc t => nf_view1_nat (eSucc t)
    | tNatElim gp gq P hs hz t => nf_view1_ne (ne_view1_dest t (eNatElim gp gq P hs hz))
    | tEmpty => nf_view1_type (eEmpty)
    | tEmptyElim P t => nf_view1_ne (ne_view1_dest t (eEmptyElim P))
    | tSig g A B => nf_view1_type (eSig g A B)
    | tPair g A B a b => nf_view1_sig g A B a b
    | tFst g t => nf_view1_ne (ne_view1_dest t (eFst g))
    | tSnd g t => nf_view1_ne (ne_view1_dest t (eSnd g))
    | tId A x y => nf_view1_type (eId A x y)
    | tRefl A x => nf_view1_id A x
    | tIdElim A x P hr y e => nf_view1_ne (ne_view1_dest e (eIdElim A x P hr y))
    | tSigW g A B => nf_view1_type (eSigW g A B)
    | tPairW g A B a b => nf_view1_sigW g A B a b
    | tProdRec r g C t u => nf_view1_ne (ne_view1_dest t (eProdRec r g C u))
    | tList A => nf_view1_type (eList A)
    | tNil A => nf_view1_nil A
    | tCons A hd tl => nf_view1_cons A hd tl
    | tListElim gp gq gr A P hn hc l => nf_view1_ne (ne_view1_dest l (eListElim gp gq gr A P hn hc))
    | tProp => nf_view1_type eProp
    | tPrf P => nf_view1_type (ePrf P)
    | tPall A B => nf_view1_pall A B
    | tPlam A t => nf_view1_plam A t
    | tPapp f a => nf_view1_papp f a
    | tPAbsurd A e => nf_view1_ne (ne_view1_pabsurd A e)
    end.

  (** Stage J: is a proof neutral? Neutral proofs are checked against themselves
    (definitional proof irrelevance keeps their self-conversion as a premise). *)
  Definition is_ne_view (t : term) : bool :=
    match build_nf_view1 t with
    | nf_view1_ne _ => true
    | _ => false
    end.

  Variant ty_view1 : term -> Type :=
    | ty_view1_ty {t} : ty_entry t -> ty_view1 t
    | ty_view1_small {t} : ne_view1 t -> ty_view1 t
    | ty_view1_anomaly {t} : ty_view1 t.

  Definition build_ty_view1 t : ty_view1 t :=
    match (build_nf_view1 t) with
    | nf_view1_type e => ty_view1_ty e
    | nf_view1_ne s => ty_view1_small s
    | nf_view1_fun _ _ _
    | nf_view1_nat _ 
    | nf_view1_sig _ _ _ _ _
    | nf_view1_id _ _
    | nf_view1_sigW _ _ _ _ _
    | nf_view1_nil _
    | nf_view1_cons _ _ _
    | nf_view1_pall _ _
    | nf_view1_plam _ _
    | nf_view1_papp _ _ => ty_view1_anomaly
    end.

    (** Comparison of two types in weak-head normal forms, which either have the same
      head constructor or are mismatched. *)

    Inductive nf_ty_view2 : term -> term -> Type :=
    | ty_sorts (s1 s2 : sort) : nf_ty_view2 (tSort s1) (tSort s2)
    | ty_prods (g g' : grade) (A A' B B' : term) :
        nf_ty_view2 (tProd g A B) (tProd g' A' B')
    | ty_nats : nf_ty_view2 tNat tNat
    | ty_emptys : nf_ty_view2 tEmpty tEmpty
    | ty_sigs (g g' : grade) (A A' B B' : term) : nf_ty_view2 (tSig g A B) (tSig g' A' B')
    | ty_ids A A' x x' y y' : nf_ty_view2 (tId A x y) (tId A' x' y')
    | ty_sigWs (g g' : grade) (A A' B B' : term) : nf_ty_view2 (tSigW g A B) (tSigW g' A' B')
    | ty_lists (A A' : term) : nf_ty_view2 (tList A) (tList A')
    | ty_props : nf_ty_view2 tProp tProp
    | ty_prfs (P P' : term) : nf_ty_view2 (tPrf P) (tPrf P')
    | ty_neutrals (n n' : term) : nf_ty_view2 n n'
    | ty_mismatch (t u : term) : nf_ty_view2 t u
    | ty_anomaly (t u : term) : nf_ty_view2 t u.

  Equations build_nf_ty_view2 (A A' : term) : nf_ty_view2 A A' :=
    build_nf_ty_view2 A A' with (build_ty_view1 A), (build_ty_view1 A') := {
      (** Matching types *)
      | ty_view1_ty (eSort s1), ty_view1_ty (eSort s2) :=
          ty_sorts s1 s2 ;
      | ty_view1_ty (eProd g A B), ty_view1_ty (eProd g' A' B') :=
          ty_prods g g' A A' B B' ;
      | ty_view1_ty eNat, ty_view1_ty eNat :=
          ty_nats;
      | ty_view1_ty eEmpty, ty_view1_ty eEmpty :=
          ty_emptys;
      | ty_view1_ty (eSig g A B), ty_view1_ty (eSig g' A' B') :=
          ty_sigs g g' A A' B B'
      | ty_view1_ty (eId A x y), ty_view1_ty (eId A' x' y') :=
          ty_ids A A' x x' y y'
      | ty_view1_ty (eSigW g A B), ty_view1_ty (eSigW g' A' B') :=
          ty_sigWs g g' A A' B B'
      | ty_view1_ty (eList A), ty_view1_ty (eList A') :=
          ty_lists A A'
      | ty_view1_ty eProp, ty_view1_ty eProp :=
          ty_props
      | ty_view1_ty (ePrf P), ty_view1_ty (ePrf P') :=
          ty_prfs P P'
      | ty_view1_small _, ty_view1_small _ :=
          ty_neutrals _ _ ;
      (** Mismatching sorts *)
      | ty_view1_ty _, ty_view1_ty _ :=
          ty_mismatch _ _ ;
      | ty_view1_small _, ty_view1_ty _ :=
          ty_mismatch _ _ ;
      | ty_view1_ty _, ty_view1_small _ :=
          ty_mismatch _ _ ;
      (** Anomaly *)
      | ty_view1_anomaly,_ := ty_anomaly _ _ ;
      | _, ty_view1_anomaly := ty_anomaly _ _;
    }.

  (** Comparison of a type and two terms in weak-head normal form, for typed conversion.
  We have three possibilities:
  - the type is negative
  - the type is positive, and the terms have the same head constructor (or are both neutral)
  - the type is positive, and the terms are mismatched *)

  Inductive nf_view3 : term -> term -> term -> Type :=
  | types {A A'} (s : sort) : nf_ty_view2 A A' -> nf_view3 (tSort s) A A'
  | functions g A B t t' : nf_view3 (tProd g A B) t t'
  | zeros : nf_view3 tNat tZero tZero
  | succs t t' : nf_view3 tNat (tSucc t) (tSucc t')
  | pairs g A B t t' : nf_view3 (tSig g A B) t t'
  | refls A x y A' x' A'' x'' : nf_view3 (tId A x y) (tRefl A' x') (tRefl A'' x'')
  | pairWs g A B g' A' B' a b g'' A'' B'' a' b' :
      nf_view3 (tSigW g A B) (tPairW g' A' B' a b) (tPairW g'' A'' B'' a' b')
  | nils A A' A'' : nf_view3 (tList A) (tNil A') (tNil A'')
  | conss A A' hd tl A'' hd' tl' : nf_view3 (tList A) (tCons A' hd tl) (tCons A'' hd' tl')
  | palls A B A' B' : nf_view3 tProp (tPall A B) (tPall A' B')
  (** Definitional proof irrelevance: any two proofs of a proposition are convertible. *)
  | proofs P t t' : nf_view3 (tPrf P) t t'
  | neutrals (A n n' : term) : nf_view3 A n n'
  | mismatch (A t u : term) : nf_view3 A t u
  | anomaly (A t u : term) : nf_view3 A t u.

  Equations build_nf_view3 T t t' : nf_view3 T t t' :=
    build_nf_view3 T t t' with (build_ty_view1 T) := {
    (** Matching typed *)
    | ty_view1_ty (eSort s) := types s (build_nf_ty_view2 t t') ;
    (** Functions *)
    | ty_view1_ty (eProd g A B) := functions g A B _ _ ;
    (** Naturals *)
    | ty_view1_ty eNat with (build_nf_view1 t), (build_nf_view1 t') :=
      {
        | nf_view1_nat eZero, nf_view1_nat eZero :=
          zeros ;
        | nf_view1_nat (eSucc u), nf_view1_nat (eSucc u') :=
          succs u u' ;
        | nf_view1_ne _, nf_view1_ne _ := neutrals _ _ _ ;
        | nf_view1_nat _, nf_view1_nat _ :=
            mismatch _ _ _ ;
        | nf_view1_ne _, nf_view1_nat _ :=
            mismatch _ _ _ ;
        | nf_view1_nat _, nf_view1_ne _ :=
            mismatch _ _ _ ;
        | _, _ := anomaly _ _ _ ;
      } ;
    (** Inhabitants of the empty type must be neutrals *)
    | ty_view1_ty eEmpty with (build_nf_view1 t), (build_nf_view1 t') :=
    {
      | nf_view1_ne _, nf_view1_ne _ := 
        neutrals _ _ _ ;
      | _, _ := anomaly _ _ _ ;
    }
    (** Pairs *)
    | ty_view1_ty (eSig g A B) := pairs g A B _ _ ;
    (** Identity witnesses *)
    | ty_view1_ty (eId A x y) with (build_nf_view1 t), (build_nf_view1 t') :=
      {
        | nf_view1_id A' x', nf_view1_id A'' x'' := refls A x y A' x' A'' x'' ;
        | nf_view1_ne _, nf_view1_ne _ := neutrals _ _ _ ;
        | nf_view1_ne _, nf_view1_id _ _ :=
            mismatch _ _ _ ;
        | nf_view1_id _ _, nf_view1_ne _ :=
            mismatch _ _ _ ;
        | _, _ := anomaly _ _ _ ;
      }
    (** Weak pairs: no η, compared componentwise *)
    | ty_view1_ty (eSigW g A B) with (build_nf_view1 t), (build_nf_view1 t') :=
      {
        | nf_view1_sigW g' A' B' a b, nf_view1_sigW g'' A'' B'' a' b' :=
            pairWs g A B g' A' B' a b g'' A'' B'' a' b' ;
        | nf_view1_ne _, nf_view1_ne _ := neutrals _ _ _ ;
        | nf_view1_ne _, nf_view1_sigW _ _ _ _ _ :=
            mismatch _ _ _ ;
        | nf_view1_sigW _ _ _ _ _, nf_view1_ne _ :=
            mismatch _ _ _ ;
        | _, _ := anomaly _ _ _ ;
      }
    (** Lists: no η, compared componentwise *)
    | ty_view1_ty (eList A) with (build_nf_view1 t), (build_nf_view1 t') :=
      {
        | nf_view1_nil A', nf_view1_nil A'' := nils A A' A'' ;
        | nf_view1_cons A' hd tl, nf_view1_cons A'' hd' tl' := conss A A' hd tl A'' hd' tl' ;
        | nf_view1_ne _, nf_view1_ne _ := neutrals _ _ _ ;
        | nf_view1_nil _, nf_view1_cons _ _ _ := mismatch _ _ _ ;
        | nf_view1_cons _ _ _, nf_view1_nil _ := mismatch _ _ _ ;
        | nf_view1_ne _, nf_view1_nil _ := mismatch _ _ _ ;
        | nf_view1_ne _, nf_view1_cons _ _ _ := mismatch _ _ _ ;
        | nf_view1_nil _, nf_view1_ne _ := mismatch _ _ _ ;
        | nf_view1_cons _ _ _, nf_view1_ne _ := mismatch _ _ _ ;
        | _, _ := anomaly _ _ _ ;
      }
    (** Propositions: quantifications or neutrals *)
    | ty_view1_ty eProp with (build_nf_view1 t), (build_nf_view1 t') :=
      {
        | nf_view1_pall A B, nf_view1_pall A' B' := palls A B A' B' ;
        | nf_view1_ne _, nf_view1_ne _ := neutrals _ _ _ ;
        | nf_view1_ne _, nf_view1_pall _ _ := mismatch _ _ _ ;
        | nf_view1_pall _ _, nf_view1_ne _ := mismatch _ _ _ ;
        | _, _ := anomaly _ _ _ ;
      }
    (** Proofs *)
    | ty_view1_ty (ePrf P) := proofs P _ _ ;
    (** Neutral type *)
    | ty_view1_small _ with (build_nf_view1 t), (build_nf_view1 t') :=
      {
        | nf_view1_ne _, nf_view1_ne _ := neutrals _ _ _ ;
        | _, _ := anomaly _ _ _ ;
      }
    (** The type is not a type *)
    | ty_view1_anomaly := anomaly _ _ _ ;
    }.


  (** Comparison of two neutrals in weak-head normal form, for neutral comparison. *)

  Inductive ne_view2 : term -> term -> Type :=
    | ne_rels (n n' : nat) : ne_view2 (tRel n) (tRel n')
    | ne_apps g f u g' f' u' : ne_view2 (tApp g f u) (tApp g' f' u')
    | ne_nats gp gq n P hz hs gp' gq' n' P' hz' hs' : ne_view2 (tNatElim gp gq P hz hs n) (tNatElim gp' gq' P' hz' hs' n')
    | ne_emptys n P n' P' : ne_view2 (tEmptyElim P n) (tEmptyElim P' n')
    | ne_fsts g p g' p' : ne_view2 (tFst g p) (tFst g' p')
    | ne_snds g p g' p' : ne_view2 (tSnd g p) (tSnd g' p')
    | ne_ids A x P hr y e A' x' P' hr' y' e' : ne_view2 (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e')
    | ne_prodRecs r g C n u r' g' C' n' u' : ne_view2 (tProdRec r g C n u) (tProdRec r' g' C' n' u')
    | ne_listElims gp gq gr A P hn hc n gp' gq' gr' A' P' hn' hc' n' :
        ne_view2 (tListElim gp gq gr A P hn hc n) (tListElim gp' gq' gr' A' P' hn' hc' n')
    | ne_pabsurds A e A' e' : ne_view2 (tPAbsurd A e) (tPAbsurd A' e')
    | ne_mismatch (t u : term) : ne_view2 t u
    | ne_anomaly (t u : term) : ne_view2 t u.

  Equations build_ne_view2 (t t' : term) : ne_view2 t t' :=
    build_ne_view2 t t' with (build_nf_view1 t), (build_nf_view1 t') := {
      | nf_view1_ne v, nf_view1_ne v' with v, v' := {
          | ne_view1_rel n, ne_view1_rel n' := ne_rels n n' ;
          | ne_view1_dest f (eApp g u), ne_view1_dest f' (eApp g' u') := ne_apps g f u g' f' u' ;
          | ne_view1_dest n (eNatElim gp gq P hz hs), ne_view1_dest n' (eNatElim gp' gq' P' hz' hs') :=
              ne_nats gp gq n P hz hs gp' gq' n' P' hz' hs' ;
          | ne_view1_dest n (eEmptyElim P), ne_view1_dest n' (eEmptyElim P') :=
              ne_emptys n P n' P' ;
          | ne_view1_dest p (eFst g), ne_view1_dest p' (eFst g') :=
              ne_fsts g p g' p' ;
          | ne_view1_dest p (eSnd g), ne_view1_dest p' (eSnd g') :=
              ne_snds g p g' p' ;
          | ne_view1_dest e (eIdElim A x P hr y), ne_view1_dest e' (eIdElim A' x' P' hr' y') :=
              ne_ids A x P hr y e A' x' P' hr' y' e' ;
          | ne_view1_dest n (eProdRec r g C u), ne_view1_dest n' (eProdRec r' g' C' u') :=
              ne_prodRecs r g C n u r' g' C' n' u' ;
          | ne_view1_dest n (eListElim gp gq gr A P hn hc), ne_view1_dest n' (eListElim gp' gq' gr' A' P' hn' hc') :=
              ne_listElims gp gq gr A P hn hc n gp' gq' gr' A' P' hn' hc' n' ;
          | ne_view1_pabsurd A e, ne_view1_pabsurd A' e' := ne_pabsurds A e A' e' ;
          | _, _ := ne_mismatch _ _ ;
      }
      | _, _ := ne_anomaly _ _
    }.

  (** Comparison of two terms in weak-head normal form, for untyped conversion. *)

  Inductive nf_view2 : term -> term -> Type :=
    | sorts2 (s1 s2 : sort) : nf_view2 (tSort s1) (tSort s2)
    | prods2 (g g' : grade) (A A' B B' : term) :
        nf_view2 (tProd g A B) (tProd g' A' B')
    | nats2 : nf_view2 tNat tNat
    | emptys2 : nf_view2 tEmpty tEmpty
    | sigs2 (g g' : grade) (A A' B B' : term) : nf_view2 (tSig g A B) (tSig g' A' B')
    | ids2 A A' x x' y y' : nf_view2 (tId A x y) (tId A' x' y')
    | lams2 g g' A A' t t' : nf_view2 (tLambda g A t) (tLambda g' A' t')
    | lam_ne2 g A t n' : nf_view2 (tLambda g A t) n'
    | ne_lam2 n g' A' t' : nf_view2 n (tLambda g' A' t')
    | zeros2 : nf_view2 tZero tZero
    | succs2 t t' : nf_view2 (tSucc t) (tSucc t')
    | pairs2 g g' A A' B B' t t' u u' :
        nf_view2 (tPair g A B t u) (tPair g' A' B' t' u')
    | pair_ne2 g A B t u n' :
        nf_view2 (tPair g A B t u) n'
    | ne_pair2 n g' A' B' t' u' :
        nf_view2 n (tPair g' A' B' t' u')
    | refls2 A A' x x' : nf_view2 (tRefl A x) (tRefl A' x')
    | sigWs2 (g g' : grade) (A A' B B' : term) : nf_view2 (tSigW g A B) (tSigW g' A' B')
    | pairWs2 g g' A A' B B' a a' b b' :
        nf_view2 (tPairW g A B a b) (tPairW g' A' B' a' b')
    | lists2 (A A' : term) : nf_view2 (tList A) (tList A')
    | nils2 A A' : nf_view2 (tNil A) (tNil A')
    | conss2 A A' hd hd' tl tl' : nf_view2 (tCons A hd tl) (tCons A' hd' tl')
    | props2 : nf_view2 tProp tProp
    | prfs2 (P P' : term) : nf_view2 (tPrf P) (tPrf P')
    | palls2 A A' B B' : nf_view2 (tPall A B) (tPall A' B')
    (** Two canonical proofs (proof abstractions or applications) *)
    | prfheads2 (t t' : term) : nf_view2 t t'
    | neutrals2 (n n' : term) : nf_view2 n n'
    | mismatch2 (t u : term) : nf_view2 t u
    | anomaly2 (t u : term) : nf_view2 t u.
    
  Equations build_nf_view2 (t t' : term) : nf_view2 t t' :=
    build_nf_view2 t t' with (build_nf_view1 t) := {
    | nf_view1_type (eSort s) with (build_nf_view1 t') := {
      | nf_view1_type (eSort s') := sorts2 s s' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type (eProd g A B) with (build_nf_view1 t') := {
      | nf_view1_type (eProd g' A' B') := prods2 g g' A A' B B' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type eNat with (build_nf_view1 t') := {
      | nf_view1_type eNat := nats2 ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type eEmpty with (build_nf_view1 t') := {
      | nf_view1_type eEmpty := emptys2 ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ; 
      | _ := anomaly2 _ _ } ;
    | nf_view1_type (eSig g A B) with (build_nf_view1 t') := {
      | nf_view1_type (eSig g' A' B') := sigs2 g g' A A' B B' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type (eId A x y) with (build_nf_view1 t') := {
      | nf_view1_type (eId A' x' y') := ids2 A A' x x' y y' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type (eSigW g A B) with (build_nf_view1 t') := {
      | nf_view1_type (eSigW g' A' B') := sigWs2 g g' A A' B B' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_sigW g A B a b with (build_nf_view1 t') := {
      | nf_view1_sigW g' A' B' a' b' := pairWs2 g g' A A' B B' a a' b b' ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type (eList A) with (build_nf_view1 t') := {
      | nf_view1_type (eList A') := lists2 A A' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_nil A with (build_nf_view1 t') := {
      | nf_view1_nil A' := nils2 A A' ;
      | nf_view1_cons _ _ _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_cons A hd tl with (build_nf_view1 t') := {
      | nf_view1_cons A' hd' tl' := conss2 A A' hd hd' tl tl' ;
      | nf_view1_nil _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type eProp with (build_nf_view1 t') := {
      | nf_view1_type eProp := props2 ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_type (ePrf P) with (build_nf_view1 t') := {
      | nf_view1_type (ePrf P') := prfs2 P P' ;
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_pall A B with (build_nf_view1 t') := {
      | nf_view1_pall A' B' := palls2 A A' B B' ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_plam _ _ with (build_nf_view1 t') := {
      | nf_view1_plam _ _ := prfheads2 _ _ ;
      | nf_view1_papp _ _ := prfheads2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_papp _ _ with (build_nf_view1 t') := {
      | nf_view1_plam _ _ := prfheads2 _ _ ;
      | nf_view1_papp _ _ := prfheads2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_fun g A t with (build_nf_view1 t') := {
      | nf_view1_fun g' A' t' := lams2 g g' A A' t t' ;
      | nf_view1_ne _ := lam_ne2 g A t _ ; 
      | _ := anomaly2 _ _ } ;
    | nf_view1_nat eZero with (build_nf_view1 t') := {
      | nf_view1_nat eZero := zeros2 ;
      | nf_view1_nat (eSucc _) := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ; 
      | _ := anomaly2 _ _ } ;
    | nf_view1_nat (eSucc u) with (build_nf_view1 t') := {
      | nf_view1_nat (eSucc u') := succs2 u u' ;
      | nf_view1_nat eZero := mismatch2 _ _ ;
      | nf_view1_ne _ := mismatch2 _ _ ; 
      | _ := anomaly2 _ _ } ;
    | nf_view1_sig g A B t u with (build_nf_view1 t') := {
      | nf_view1_sig g' A' B' t' u' := pairs2 g g' A A' B B' t t' u u' ;
      | nf_view1_ne _ := pair_ne2 g A B t u _ ; 
      | _ := anomaly2 _ _ } ;
    | nf_view1_id A x with (build_nf_view1 t') := {
      | nf_view1_id A' x' := refls2 A A' x x' ;
      | nf_view1_ne _ := mismatch2 _ _ ;
      | _ := anomaly2 _ _ } ;
    | nf_view1_ne _ with (build_nf_view1 t') := {
      | nf_view1_type _ := mismatch2 _ _ ;
      | nf_view1_fun g' A' t' := ne_lam2 _ g' A' t' ;
      | nf_view1_nat _ := mismatch2 _ _ ;
      | nf_view1_sig g' A' B' t' u' := ne_pair2 _ g' A' B' t' u' ;
      | nf_view1_id _ _ := mismatch2 _ _ ;
      | nf_view1_sigW _ _ _ _ _ := mismatch2 _ _ ;
      | nf_view1_nil _ := mismatch2 _ _ ;
      | nf_view1_cons _ _ _ := mismatch2 _ _ ;
      | nf_view1_pall _ _ := mismatch2 _ _ ;
      | nf_view1_plam _ _ := mismatch2 _ _ ;
      | nf_view1_papp _ _ := mismatch2 _ _ ;
      | nf_view1_ne _ := neutrals2 _ _ ;
    }
  }.

End Views.

#[export]Existing Instance OrecEffectExn.
#[export]Existing Instance MonadExn | 1.
#[export]Existing Instance MonadRaiseExn.

(** ** Context access *)

Equations ctx_access (Γ : context) (n : nat) : exn errors term :=
  ctx_access ε _ := raise variable_not_in_context ; (** The context does not contain the variable! *)
  ctx_access (_,,d) 0 := ret (d⟨↑⟩) ;
  ctx_access (Γ,,_) (S n') := d ← (ctx_access Γ n') ;; ret d⟨↑⟩.

(** ** Equality of sorts *)

Definition eq_sort (s s' : sort) : exn errors unit := ok.

(** ** Weak-head reduction machine *)
(** This is the workhorse of the definition of reduction, an abstract machine acting on
 pairs of a stack π and a term t, representing the term zip t π "focused" on t. *)

Equations wh_red_stack : ∇(_ : term × stack), [False]⇒ term :=
  wh_red_stack (t,π) with (build_tm_view1 t) :=
  wh_red_stack (?(tRel n)       ,π)                           (tm_view1_rel n) := ret (zip (tRel n) π) ;
  wh_red_stack (?(zip1 t s)     ,π)                           (tm_view1_dest t s) := rec (t,cons s π) ;
  wh_red_stack (?(tLambda g A t)  ,nil)                       (tm_view1_fun g A t) := ret (tLambda g A t) ;
  wh_red_stack (?(tLambda g A t)  ,cons (eApp _ u) π)         (tm_view1_fun g A t) := rec (t[u..], π) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_fun _ _ _) := undefined ;
  wh_red_stack (t               ,nil)                         (tm_view1_nat _) := ret t ;
  wh_red_stack (?(tZero)        ,cons (eNatElim _ _ _ hz _) π)    (tm_view1_nat eZero) := rec (hz,π) ;
  wh_red_stack (?(tSucc t)      ,cons (eNatElim gp gq P hz hs) π)   (tm_view1_nat (eSucc t)) := rec (hs ,cons (eApp gp t) (cons (eApp gq (tNatElim gp gq P hz hs t)) π)) ;
  wh_red_stack (t               ,cons _ _)                    (tm_view1_nat _) := undefined ;
  wh_red_stack (?(tPair g A B a b),nil)                       (tm_view1_sig g A B a b) := ret (tPair g A B a b) ;
  wh_red_stack (?(tPair g A B a b),cons (eFst _) π)           (tm_view1_sig g A B a b) := rec (a , π) ;
  wh_red_stack (?(tPair g A B a b),cons (eSnd _) π)           (tm_view1_sig g A B a b) := rec (b , π) ;
  wh_red_stack (?(tPair g A B a b),cons _ π)                  (tm_view1_sig g A B a b) := undefined ;
  wh_red_stack (?(tRefl A x)    ,nil)                         (tm_view1_id A x) := ret (tRefl A x) ;
  wh_red_stack (?(tRefl A x)    ,cons (eIdElim _ _ _ hr _) π) (tm_view1_id A x) := rec (hr, π) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_id _ _) := undefined ;
  wh_red_stack (?(tPairW g A B a b),nil)                      (tm_view1_sigW g A B a b) := ret (tPairW g A B a b) ;
  wh_red_stack (?(tPairW g A B a b),cons (eProdRec _ _ _ u) π) (tm_view1_sigW g A B a b) := rec (u[b .: a..], π) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_sigW _ _ _ _ _) := undefined ;
  wh_red_stack (?(tNil A)       ,nil)                         (tm_view1_nil A) := ret (tNil A) ;
  wh_red_stack (?(tNil A)       ,cons (eListElim _ _ _ _ _ hn _) π) (tm_view1_nil A) := rec (hn, π) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_nil _) := undefined ;
  wh_red_stack (?(tCons A hd tl),nil)                         (tm_view1_cons A hd tl) := ret (tCons A hd tl) ;
  wh_red_stack (?(tCons A hd tl),cons (eListElim gp gq gr A0 P hn hc) π) (tm_view1_cons A hd tl) :=
    rec (hc, cons (eApp gp hd) (cons (eApp gq tl) (cons (eApp gr (tListElim gp gq gr A0 P hn hc tl)) π))) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_cons _ _ _) := undefined ;
  wh_red_stack (t               ,nil)                         (tm_view1_type _) := ret t ;
  wh_red_stack (t               ,cons s _)                    (tm_view1_type _) := undefined ;
  wh_red_stack (?(tPAbsurd A e) ,π)                           (tm_view1_pabsurd A e) := ret (zip (tPAbsurd A e) π) ;
  wh_red_stack (?(tPall A B)    ,nil)                         (tm_view1_pall A B) := ret (tPall A B) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_pall _ _) := undefined ;
  wh_red_stack (?(tPlam A u)    ,nil)                         (tm_view1_plam A u) := ret (tPlam A u) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_plam _ _) := undefined ;
  wh_red_stack (?(tPapp f a)    ,nil)                         (tm_view1_papp f a) := ret (tPapp f a) ;
  wh_red_stack (_               ,cons _ _)                    (tm_view1_papp _ _) := undefined.


#[export] Instance: PFun wh_red_stack := pfun_gen _ _ wh_red_stack.

(** Weak-head reduction is then obtained by initializing with the empty stack. *)

Definition wh_red : ∇(t : term), [Sing wh_red_stack]⇒ term :=
  fun t => call_single wh_red_stack (t,nil).

#[export] Instance: PFun wh_red := pfun_gen _ _ wh_red.


(** ** Typed conversion *)

(** We use these states to implement the mutually recursive functions *)
Variant conv_state : Type :=
  | ty_state (** Conversion of arbitrary types *)
  | ty_red_state (** Comparison of types in weak-head normal forms *)
  | tm_state (** Conversion of arbitrary terms *)
  | tm_red_state (** Comparison of terms if weak-head normal forms *)
  | ne_state (** Comparison of neutrals *)
  | ne_red_state. (** Comparison of neutrals with a reduced type *)

(** To each state corresponds some extra input data on top of the context, a type
  for the "checking" procedures, nothing otherwise *)
Definition cstate_input (c : conv_state) : Set :=
  match c with
  | tm_state | tm_red_state => term
  | ty_state | ty_red_state | ne_state | ne_red_state => unit
  end.

(** … and an output, a type for the "inferring" procedures, nothing otherwise. *)
Definition cstate_output (c : conv_state) : Set :=
  match c with
  | ty_state | ty_red_state | tm_state | tm_red_state => unit
  | ne_state | ne_red_state => term
  end.

#[export]Existing Instance combined_monad.
#[export]Existing Instance OrecEffectExnRaise.


Section Conversion.

Definition conv_dom (c : conv_state) :=
  ∑ (_ : context) (_ : cstate_input c) (_ : term), term.
Definition conv_full_dom := ∑ (c : conv_state), conv_dom c.
Definition conv_cod (c : conv_state) := exn errors (cstate_output c).
Definition conv_full_cod (x : conv_full_dom) := conv_cod (x.π1).

#[local]
Notation M0 := (orec (Sing wh_red) (conv_full_dom) (conv_full_cod)).
#[local]
Notation M := (combined_orec (exn errors) (Sing wh_red) conv_full_dom conv_full_cod).

Definition conv_stmt (c : conv_state) :=
  forall x0 : conv_dom c, M (cstate_output c).


(** Because we are doing open recursion, we are free to independently define
  the different mutual pieces, and only put them together at the end. *)

Equations conv_ty : conv_stmt ty_state :=
  | (Γ;inp;T;V) :=
    T' ← call_single wh_red T ;;[M0]
    V' ← call_single wh_red V ;;[M0]
    r ← rec (ty_red_state;Γ;tt;T';V') ;;[M]
    ret (A:= unit) r.

Equations conv_ty_red : conv_stmt ty_red_state :=
  | (Γ;inp;T;T') with (build_nf_ty_view2 T T') :=
  {
    | ty_sorts s s' := ret (M:=M0) (eq_sort s s') ;
    | ty_prods g g' A A' B B' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (ty_state;Γ;tt;A;A') ;;
        rec (ty_state;(Γ,,A);tt;B;B') } ;
    | ty_nats := ok ;
    | ty_emptys := ok ;
    | ty_sigs g g' A A' B B' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (ty_state;Γ;tt;A;A') ;;
        rec (ty_state;(Γ,,A);tt;B;B') } ;
      | ty_neutrals _ _ :=
          rec (ne_state;Γ;tt;T;T') ;; ok ;
    | ty_ids A A' x x' y y' :=
      rec (ty_state;Γ;tt;A;A') ;;
      rec (tm_state;Γ;A;x;x') ;;
      rec (tm_state;Γ;A;y;y')
    | ty_sigWs g g' A A' B B' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (ty_state;Γ;tt;A;A') ;;
        rec (ty_state;(Γ,,A);tt;B;B') } ;
    | ty_lists A A' :=
        rec (ty_state;Γ;tt;A;A') ;
    | ty_props := ok ;
    | ty_prfs P P' :=
        rec (tm_state;Γ;tProp;P;P') ;
    | ty_mismatch _ _ := raise (head_mismatch) ;
    | ty_anomaly _ _ := undefined ;
  }.

Equations conv_tm : conv_stmt tm_state :=
  | (Γ;A;t;u) :=
    A' ← call_single wh_red A ;;[M0]
    t' ← call_single wh_red t ;;[M0]
    u' ← call_single wh_red u ;;[M0]
    map (M:=M) (@id (cstate_output tm_state)) (rec (tm_red_state;Γ;A';t';u')).

Equations conv_tm_red : conv_stmt tm_red_state :=
  | (Γ;A;t;u) with (build_nf_view3 A t u) :=
  {
    | types s (ty_sorts s1 s2) := undefined ;
    | types s (ty_prods g g' A A' B B') with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
      rec (tm_state;Γ;tSort s;A;A') ;;
      rec (tm_state;Γ,,A;tSort s;B;B') } ;
    | types _ ty_nats := ok ;
    | types _ ty_emptys := ok ;
    | types s (ty_sigs g g' A A' B B') with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state;Γ;tSort s;A;A') ;;
        rec (tm_state;Γ,,A;tSort s;B;B') } ;
    | types s (ty_ids A A' x x' y y') :=
        rec (tm_state;Γ;tSort s;A;A') ;;
        rec (tm_state;Γ;A;x;x') ;;
        rec (tm_state;Γ;A;y;y')
    | types s (ty_sigWs g g' A A' B B') with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state;Γ;tSort s;A;A') ;;
        rec (tm_state;Γ,,A;tSort s;B;B') } ;
    | types s (ty_lists A A') :=
        rec (tm_state;Γ;tSort s;A;A') ;
    | types _ ty_props := undefined ;
    | types s (ty_prfs P P') :=
        rec (tm_state;Γ;tProp;P;P') ;
    | types _ (ty_neutrals _ _) :=
        rec (ne_state;Γ;tt;t;u) ;; ok ;
    | types s (ty_mismatch _ _) := raise head_mismatch ;
    | types _ (ty_anomaly _ _) := undefined ;
    | functions g A B t u :=
        rec (tm_state;Γ,,A;B;eta_expand g t;eta_expand g u) ;
    | zeros := ok ;
    | succs t' u' :=
        rec (tm_state;Γ;tNat;t';u') ;
    | pairs g A B t u :=
        rec (tm_state;Γ;A;tFst g t; tFst g u) ;;
        rec (tm_state;Γ; B[(tFst g t)..]; tSnd g t; tSnd g u) ;
    | refls A x y A' x' A'' x'' := ok ;
    | pairWs g A B g' A' B' a b g'' A'' B'' a' b' with andb (grade_eqb g g') (grade_eqb g g'') := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state;Γ;A;a;a') ;;
        rec (tm_state;Γ;B[a..];b;b') } ;
    | nils A A' A'' := ok ;
    | conss A A' hd tl A'' hd' tl' :=
        rec (tm_state;Γ;A;hd;hd') ;;
        rec (tm_state;Γ;tList A;tl;tl') ;
    | palls A B A' B' :=
        rec (ty_state;Γ;tt;A;A') ;;
        rec (tm_state;Γ,,A;tProp;B;B') ;
    | proofs _ _ _ :=
        (if is_ne_view t then rec (ne_state;Γ;tt;t;t) ;; ok else ok) ;;
        (if is_ne_view u then rec (ne_state;Γ;tt;u;u) ;; ok else ok) ;
    | neutrals _ _ _ :=
      rec (ne_state;Γ;tt;t;u) ;; ok ;
    | mismatch _ _ _ := raise head_mismatch ;
    | anomaly _ _ _ := undefined ;
  }.

Equations conv_ne : conv_stmt ne_state :=
  | (Γ;inp; t; t') with (build_ne_view2 t t') :=
  {
    | ne_rels n n' with n =? n' :=
    { | false := raise variable_mismatch ;
      | true with (ctx_access Γ n) := 
        {
        | exception e => undefined ;
        | success d => ret d
        }
    } ;
    | ne_apps g n t g' n' t' with grade_eqb g g' := {
      | false := raise destructor_mismatch ;
      | true :=
      T ← rec (ne_red_state;Γ;tt;n;n') ;;
      match T with
      | tProd g0 A B =>
        if grade_eqb g0 g then
          rec (tm_state;Γ;A;t;t') ;; ret B[t..]
        else undefined (** the grade of the inferred Π type is the grade of the application *)
      |  _ => undefined (** the whnf of the type of an applied neutral must be a Π type!*)
      end } ;
    | ne_nats gp gq n P hz hs gp' gq' n' P' hz' hs' with andb (grade_eqb gp gp') (grade_eqb gq gq') := {
      | false := raise destructor_mismatch ;
      | true :=
      rn ← rec (ne_red_state;Γ;tt;n;n') ;;
      match rn with
      | tNat =>
          rec (ty_state;(Γ,,tNat);tt;P;P') ;;
          rec (tm_state;Γ;P[tZero..];hz;hz') ;;
          rec (tm_state;Γ;elimSuccHypTy gp gq P;hs;hs') ;;
          ret P[n..]
      | _ => undefined
      end } ;
    | ne_emptys n P n' P' =>
      rn ← rec (ne_red_state;Γ;tt;n;n') ;;
      match rn with
      | tEmpty =>
          rec (ty_state;(Γ,,tEmpty);tt;P;P') ;;
          ret P[n..]
      | _ => undefined
      end ;
    | ne_fsts g n g' n' with grade_eqb g g' := {
      | false := raise destructor_mismatch ;
      | true :=
      T ← rec (ne_red_state;Γ;tt;n;n') ;;
      match T with
      | tSig g0 A B =>
        if grade_eqb g0 g then ret A
        else undefined (** the grade of the inferred Σ type is the grade of the projection *)
      | _ => undefined (** the whnf of the type of a projected neutral must be a Σ type!*)
      end } ;
    | ne_snds g n g' n' with grade_eqb g g' := {
      | false := raise destructor_mismatch ;
      | true :=
      T ← rec (ne_red_state;Γ;tt;n;n') ;;
      match T with
      | tSig g0 A B =>
        if grade_eqb g0 g then ret B[(tFst g n)..]
        else undefined (** the grade of the inferred Σ type is the grade of the projection *)
      | _ => undefined (** the whnf of the type of a projected neutral must be a Σ type!*)
      end } ;
    | ne_ids A x P hr y n A' x' P' hr' y' n' =>
      T ← rec (ne_red_state;Γ;tt;n;n') ;;
      match T with
      | tId _ _ _ =>
        rec (ty_state;Γ,,A,,tId A⟨↑⟩ x⟨↑⟩ (tRel 0);tt;P;P') ;;
        rec (tm_state;Γ;P[tRefl A x.: x..];hr;hr') ;;
        ret P[n .: y..]
      | _ => undefined
      end ;
    | ne_prodRecs r g C n u r' g' C' n' u' with andb (grade_eqb r r') (grade_eqb g g') := {
      | false := raise destructor_mismatch ;
      | true :=
      T ← rec (ne_red_state;Γ;tt;n;n') ;;
      match T with
      | tSigW g0 A B =>
        if grade_eqb g0 g then
          rec (ty_state;Γ,,tSigW g0 A B;tt;C;C') ;;
          rec (tm_state;Γ,,A,,B;prodRecMotive g A B C;u;u') ;;
          ret C[n..]
        else undefined (** the grade of the inferred weak Σ type is the grade of the eliminator *)
      | _ => undefined (** the whnf of the type of an eliminated neutral must be a weak Σ type *)
      end } ;
    | ne_listElims gp gq gr A P hn hc n gp' gq' gr' A' P' hn' hc' n'
        with andb (grade_eqb gp gp') (andb (grade_eqb gq gq') (grade_eqb gr gr')) := {
      | false := raise destructor_mismatch ;
      | true :=
      T ← rec (ne_red_state;Γ;tt;n;n') ;;
      match T with
      | tList _ =>
          rec (ty_state;Γ,,tList A;tt;P;P') ;;
          rec (tm_state;Γ;P[(tNil A)..];hn;hn') ;;
          rec (tm_state;Γ;elimConsHypTy gp gq gr A P;hc;hc') ;;
          ret P[n..]
      | _ => undefined (** the whnf of the type of an eliminated neutral must be a list type *)
      end } ;
    | ne_pabsurds A e A' e' =>
      rec (ty_state;Γ;tt;A;A') ;;
      ret A ;
    | ne_mismatch _ _ => raise destructor_mismatch ;
    | ne_anomaly _ _ => undefined
  }.


Equations conv_ne_red : conv_stmt ne_red_state :=
  | (Γ;inp;t;u) :=
    Ainf ← rec (ne_state;Γ;tt;t;u) ;;[M]
    r ← call_single wh_red Ainf ;;[M0]
    ret (M:=M) r.

(** The toplevel function simply case-splits on the state, and uses the relevant
  function in the mutual block. *)

Equations _conv : ∇(x : conv_full_dom), [Sing wh_red]⇒[exn errors] cstate_output x.π1 :=
  | (ty_state; Γ ; inp ; T; V) := conv_ty (Γ; inp; T; V);
  | (ty_red_state; Γ ; inp ; T; V) := conv_ty_red (Γ; inp; T; V);
  | (tm_state; Γ ; inp ; T; V) := conv_tm (Γ; inp; T; V);
  | (tm_red_state; Γ ; inp ; T; V) := conv_tm_red (Γ; inp; T; V);
  | (ne_state; Γ ; inp ; T; V) := conv_ne (Γ; inp; T; V);
  | (ne_red_state; Γ ; inp ; T; V) := conv_ne_red (Γ; inp; T; V).

#[local] Instance: PFun _conv := pfun_gen _ _ _conv.

(** The only function we need to expose to typing: conversion of types. *)
Equations tconv : (context × term × term) ⇀ exn errors unit :=
  tconv (Γ,T,V) := call _conv (ty_state;Γ;tt;T;V).

End Conversion.

#[export] Instance: PFun tconv := pfun_gen _ _ tconv.


(** ** Untyped conversion *)

Section Conversion.

Definition uconv_dom := conv_state × term × term.
Definition uconv_cod (_ : uconv_dom) := exn errors unit.

#[local]
Notation M0 := (orec (Sing wh_red) (uconv_dom) (uconv_cod)).
#[local]
Notation M := (combined_orec (exn errors) (Sing wh_red) uconv_dom uconv_cod).

Equations uconv_tm : (term × term) -> M unit :=
  | (t,u) :=
    t' ← call_single wh_red t ;;[M0]
    u' ← call_single wh_red u ;;[M0]
    rec (tm_red_state,t',u').
    
Equations uconv_tm_red : (term × term) -> M unit :=
  | (t,t') with (build_nf_view2 t t') :=
  {
    | sorts2 s s' :=
        ret (eq_sort s s') ;
    | prods2 g g' A A' B B' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state,A,A') ;;
        rec (tm_state,B,B') } ;
    | nats2 := ok ;
    | emptys2 := ok ;
    | sigs2 g g' A A' B B' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state,A,A') ;;
        rec (tm_state,B,B') } ;
    | ids2 A A' x x' y y' :=
        rec (tm_state,A,A') ;;
        rec (tm_state,x,x') ;;
        rec (tm_state,y,y') ;
    | lams2 g g' _ _ t t' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true := rec (tm_state,t,t') } ;
    | lam_ne2 g _ t t' :=
        rec (tm_state,t,eta_expand g t') ;
    | ne_lam2 t g _ t' :=
        rec (tm_state,eta_expand g t,t') ;
    | zeros2 := ok ;
    | succs2 t t' :=
        rec (tm_state,t,t') ;
    | pairs2 g g' _ _ _ _ t t' u u' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state,t,t') ;;
        rec (tm_state,u,u') } ;
    | pair_ne2 g _ _ t u t' :=
        rec (tm_state,t,tFst g t') ;;
        rec (tm_state,u,tSnd g t') ;
    | ne_pair2 t g _ _ t' u' :=
        rec (tm_state,tFst g t, t') ;;
        rec (tm_state,tSnd g t,u') ;
    | refls2 A A' x x' := 
      ok ;
    | sigWs2 g g' A A' B B' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state,A,A') ;;
        rec (tm_state,B,B') } ;
    | pairWs2 g g' _ _ _ _ a a' b b' with grade_eqb g g' := {
      | false := raise head_mismatch ;
      | true :=
        rec (tm_state,a,a') ;;
        rec (tm_state,b,b') } ;
    | lists2 A A' :=
        rec (tm_state,A,A') ;
    | nils2 _ _ := ok ;
    | conss2 _ _ hd hd' tl tl' :=
        rec (tm_state,hd,hd') ;;
        rec (tm_state,tl,tl') ;
    | props2 := ok ;
    | prfs2 P P' :=
        rec (tm_state,P,P') ;
    | palls2 A A' B B' :=
        rec (tm_state,A,A') ;;
        rec (tm_state,B,B') ;
    | prfheads2 _ _ := ok ;
    | neutrals2 _ _ :=
      rec (ne_state,t,t') ;
    | mismatch2 _ _ := raise head_mismatch ;
    | anomaly2 _ _ := undefined ;
  }.

Equations uconv_ne : (term × term) -> M unit :=
  uconv_ne (t,t') with build_ne_view2 t t' :=
  {
  | ne_rels n n' with n =? n' :=
    { | false := raise variable_mismatch ;
      | true := ok ;
    } ;
      
  | ne_apps g n t g' n' t' with grade_eqb g g' := {
    | false := raise destructor_mismatch ;
    | true :=
    rec (ne_state,n,n') ;;
    rec (tm_state,t,t') } ;

  | ne_nats gp gq n P hz hs gp' gq' n' P' hz' hs' with andb (grade_eqb gp gp') (grade_eqb gq gq') := {
    | false := raise destructor_mismatch ;
    | true :=
    rec (ne_state,n,n') ;;
    rec (tm_state,P,P') ;;
    rec (tm_state,hz,hz') ;;
    rec (tm_state,hs,hs') }

  | ne_emptys n P n' P' :=
    rec (ne_state,n,n') ;;
    rec (tm_state,P,P')

  | ne_fsts g n g' n' with grade_eqb g g' := {
    | false := raise destructor_mismatch ;
    | true := rec (ne_state,n,n') }

  | ne_snds g n g' n' with grade_eqb g g' := {
    | false := raise destructor_mismatch ;
    | true := rec (ne_state,n,n') }

  | ne_ids A x P hr y n A' x' P' hr' y' n' :=
      rec (ne_state,n,n') ;;
      rec (tm_state,P,P') ;;
      rec (tm_state,hr,hr') ;

  | ne_prodRecs r g C n u r' g' C' n' u' with andb (grade_eqb r r') (grade_eqb g g') := {
    | false := raise destructor_mismatch ;
    | true :=
      rec (ne_state,n,n') ;;
      rec (tm_state,C,C') ;;
      rec (tm_state,u,u') }

  | ne_listElims gp gq gr A P hn hc n gp' gq' gr' A' P' hn' hc' n'
      with andb (grade_eqb gp gp') (andb (grade_eqb gq gq') (grade_eqb gr gr')) := {
    | false := raise destructor_mismatch ;
    | true :=
      rec (ne_state,n,n') ;;
      rec (tm_state,P,P') ;;
      rec (tm_state,hn,hn') ;;
      rec (tm_state,hc,hc') }

  | ne_pabsurds A _ A' _ :=
      rec (tm_state,A,A')

  | ne_mismatch _ _ => raise destructor_mismatch ;
  | ne_anomaly _ _ => undefined
}.

Equations _uconv : ∇ _ : conv_state × term × term, [Sing wh_red]⇒[exn errors] unit :=
  | (tm_state,t,u) := uconv_tm (t,u) ;
  | (tm_red_state,t,u) := uconv_tm_red (t,u);
  | (ne_state,t,u) := uconv_ne (t,u) ;
  | (_,t,u) := undefined.

  #[local] Instance: PFun _uconv := pfun_gen _ _ _uconv.

  Equations uconv : (context × term × term) ⇀ exn errors unit :=
    uconv (Γ,T,V) := call _uconv (tm_state,T,V).
  
End Conversion.

#[export] Instance: PFun uconv := pfun_gen _ _ uconv.


(** ** Typing *)

Section Typing.

(** Parameterised by an arbitrary notion of conversion. *)
Variable conv : (context × term × term) ⇀ exn errors unit.

#[local] Instance: PFun conv := pfun_gen _ _ conv.

(** As for conversion, we have multiple states, a function for each state,
  and combine all of them at the end. *)
Variant typing_state : Type :=
  | inf_state (** inference *)
  | check_state (** checking *)
  | inf_red_state (** inference of a type reduced to whnf *)
  | wf_ty_state. (** checking well-formation of a type *)

(** Again, as for conversion, depending on the state the inputs/outputs are different. *)
Definition tstate_input (s : typing_state) : Type :=
  match s with
  | inf_state | inf_red_state | wf_ty_state => unit
  | check_state => term
  end.

Definition tstate_output (s : typing_state) : Type :=
  match s with
  | inf_state | inf_red_state => term
  | wf_ty_state | check_state => unit
  end.

Definition typing_dom (c : typing_state) :=
  ∑ (_ : context) (_ : tstate_input c), term.
Definition typing_full_dom := ∑ (c : typing_state), typing_dom c.
Definition typing_cod (c : typing_state) := exn errors (tstate_output c).
Definition typing_full_cod (x : typing_full_dom) := typing_cod (x.π1).

#[local]Definition ϕ := Duo wh_red conv.

#[local]
Notation M0 := (orec ϕ (typing_full_dom) (typing_full_cod)).
#[local]
Notation M := (combined_orec (exn errors) ϕ (typing_full_dom) (typing_full_cod)).

Definition typing_stmt (c : typing_state) :=
  forall x0 : typing_dom c, M (tstate_output c).

Equations typing_wf_ty : typing_stmt wf_ty_state :=
  typing_wf_ty (Γ;_;T) with (build_ty_view1 T) :=
  {
    | ty_view1_ty (eSort s) := ok ;
    | ty_view1_ty (eProd _ A B) :=
        rec (wf_ty_state;Γ;tt;A) ;;[M]
        rec (wf_ty_state;Γ,,A;tt;B) ;
    | ty_view1_ty (eNat) := ok ;
    | ty_view1_ty (eEmpty) := ok ;
    | ty_view1_ty (eSig _ A B) :=
        rA ← rec (wf_ty_state;Γ;tt;A) ;;
        rec (wf_ty_state;Γ,,A;tt;B) ;
    | ty_view1_ty (eId A x y) :=
        rA ← rec (wf_ty_state;Γ;tt;A) ;;
        rec (check_state;Γ;A;x) ;;
        rec (check_state;Γ;A;y)
    | ty_view1_ty (eSigW _ A B) :=
        rA ← rec (wf_ty_state;Γ;tt;A) ;;
        rec (wf_ty_state;Γ,,A;tt;B) ;
    | ty_view1_ty (eList A) :=
        rec (wf_ty_state;Γ;tt;A) ;
    | ty_view1_ty eProp := ok ;
    | ty_view1_ty (ePrf P) :=
        rec (check_state;Γ;tProp;P) ;
    | ty_view1_small _ :=
        r ← rec (inf_red_state;Γ;tt;T) ;;[M]
        match r with
        | tSort _ => ok
        | _ => raise type_error
        end
    | ty_view1_anomaly := raise type_error ;
  }.

  Equations typing_inf : typing_stmt inf_state :=
  | (Γ;_;t) with t := {
    | tRel n with (ctx_access Γ n) :=
        {
          | exception _ := raise variable_not_in_context ;
          | success d := ret d
        } ;
    | tSort s := raise type_error ;
    | tProd g A B :=
        rA ← rec (inf_red_state;Γ;tt;A) ;;
        match rA with
        | tSort sA =>
            rB ← rec (inf_red_state;Γ,,A;tt;B) ;;
            match rB with
            | tSort sB => ret (tSort (sort_of_product sA sB))
            | _ => raise type_error
            end
        | _ => raise type_error
        end ;
    | tLambda g A u :=
        rec (wf_ty_state;Γ;tt;A) ;;[M]
        B ← rec (inf_state;Γ,,A;tt;u) ;;
        ret (tProd g A B) ;
    | tApp g f u :=
      rf ← rec (inf_red_state;Γ;tt;f) ;;
      match rf with
      | tProd g' A B =>
          if grade_eqb g g' then
          rec (check_state;Γ;A;u) ;;
          ret B[u..]
          else raise type_error
      | _ => raise type_error
      end ;
    | tNat := ret U ;
    | tZero := ret tNat ;
    | tSucc u :=
        ru ← rec (inf_red_state;Γ;tt;u) ;;
        match ru with
        | tNat => ret tNat
        | _ => raise type_error
        end ;
    | tNatElim gp gq P hz hs n :=
      rn ← rec (inf_red_state;Γ;tt;n) ;;
      match rn with
      | tNat =>
          rec (wf_ty_state;(Γ,,tNat);tt;P) ;;
          rec (check_state;Γ;P[tZero..];hz) ;;
          rec (check_state;Γ;elimSuccHypTy gp gq P;hs) ;;
          ret P[n..]
      | _ => raise type_error
      end ;
    | tEmpty := ret U ;
    | tEmptyElim P e :=
        re ← rec (inf_red_state;Γ;tt;e) ;;
        match re with
        | tEmpty =>
            rec (wf_ty_state;(Γ,,tEmpty);tt;P) ;;
            ret P[e..]
        | _ => raise type_error
        end ;
    | tSig g A B :=
      rA ← rec (inf_red_state;Γ;tt;A) ;;
      match rA with
      | tSort sA =>
          rB ← rec (inf_red_state;Γ,,A;tt;B) ;;
          match rB with
          | tSort sB => ret (tSort (sort_of_product sA sB))
          | _ => raise type_error
          end
      | _ => raise type_error
      end ;
    | tPair g A B a b :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (wf_ty_state;Γ,,A;tt;B) ;;
      rec (check_state;Γ;A; a) ;;
      rec (check_state;Γ;B[a..]; b) ;;
      ret (tSig g A B) ;
    | tFst g u :=
      rt ← rec (inf_red_state; Γ; tt; u) ;;
      match rt with
      | tSig g' A B => if grade_eqb g g' then ret A else raise type_error
      | _ => raise type_error
      end ;
    | tSnd g u :=
      rt ← rec (inf_red_state; Γ; tt; u) ;;
      match rt with
      | tSig g' A B => if grade_eqb g g' then ret (B[(tFst g u)..]) else raise type_error
      | _ => raise type_error
      end ;
    | tId A x y :=
      rA ← rec (inf_red_state;Γ;tt;A) ;;
      match rA with
      | tSort sA =>
        rec (check_state;Γ;A;x) ;;
        rec (check_state;Γ;A;y) ;;
        ret (tSort sA)
      | _ => raise type_error
      end ;
    | tRefl A x :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (check_state;Γ;A;x) ;;
      ret (tId A x x) ;
    | tIdElim A x P hr y e :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (check_state;Γ;A;x) ;;
      rec (wf_ty_state;Γ,,A,,tId A⟨↑⟩ x⟨↑⟩ (tRel 0);tt;P) ;;
      rec (check_state;Γ;P[tRefl A x.: x..];hr) ;;
      rec (check_state;Γ;A;y) ;;
      rec (check_state;Γ;tId A x y;e) ;;
      ret P[e.:y..] ;
    | tSigW g A B :=
      rA ← rec (inf_red_state;Γ;tt;A) ;;
      match rA with
      | tSort sA =>
          rB ← rec (inf_red_state;Γ,,A;tt;B) ;;
          match rB with
          | tSort sB => ret (tSort (sort_of_product sA sB))
          | _ => raise type_error
          end
      | _ => raise type_error
      end ;
    | tPairW g A B a b :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (wf_ty_state;Γ,,A;tt;B) ;;
      rec (check_state;Γ;A; a) ;;
      rec (check_state;Γ;B[a..]; b) ;;
      ret (tSigW g A B) ;
    | tProdRec r g C n u :=
      rn ← rec (inf_red_state;Γ;tt;n) ;;
      match rn with
      | tSigW g' A B =>
          if grade_eqb g g' then
          rec (wf_ty_state;Γ,,tSigW g' A B;tt;C) ;;
          rec (check_state;Γ,,A,,B;prodRecMotive g A B C;u) ;;
          ret C[n..]
          else raise type_error
      | _ => raise type_error
      end ;
    | tList A :=
      rA ← rec (inf_red_state;Γ;tt;A) ;;
      match rA with
      | tSort _ => ret U
      | _ => raise type_error
      end ;
    | tNil A :=
      rec (wf_ty_state;Γ;tt;A) ;;
      ret (tList A) ;
    | tCons A hd tl :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (check_state;Γ;A;hd) ;;
      rec (check_state;Γ;tList A;tl) ;;
      ret (tList A) ;
    | tListElim gp gq gr A P hn hc l :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (wf_ty_state;Γ,,tList A;tt;P) ;;
      rec (check_state;Γ;P[(tNil A)..];hn) ;;
      rec (check_state;Γ;elimConsHypTy gp gq gr A P;hc) ;;
      rec (check_state;Γ;tList A;l) ;;
      ret P[l..] ;
    | tProp := raise type_error ;
    | tPrf P :=
      rec (check_state;Γ;tProp;P) ;;
      ret U ;
    | tPall A B :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (check_state;Γ,,A;tProp;B) ;;
      ret tProp ;
    | tPlam A u :=
      rec (wf_ty_state;Γ;tt;A) ;;
      ru ← rec (inf_red_state;Γ,,A;tt;u) ;;
      match ru with
      | tPrf B => ret (tPrf (tPall A B))
      | _ => raise type_error
      end ;
    | tPapp f a :=
      rf ← rec (inf_red_state;Γ;tt;f) ;;
      match rf with
      | tPrf P =>
        rP ← ext_call (mkLeft wh_red (f2:=conv)) P ;;[M0]
        match (rP : term) with
        | tPall A B =>
          rec (check_state;Γ;A;a) ;;[M]
          ret (M:=M) (tPrf B[a..])
        | _ => raise (M:=M) type_error
        end
      | _ => raise type_error
      end ;
    | tPAbsurd A e :=
      rec (wf_ty_state;Γ;tt;A) ;;
      rec (check_state;Γ;tPrf pFalse;e) ;;
      ret A ;
  }.

  Equations typing_inf_red : typing_stmt inf_red_state :=
  | (Γ;_;t) :=
    T ← rec (inf_state;Γ;_;t) ;;[M]
    r ← ext_call (mkLeft wh_red (f2:=conv)) T ;;[M0]
    ret (M:=M) r.

  Equations typing_check : typing_stmt check_state :=
  | (Γ;T;t) :=
    T' ← rec (inf_state;Γ;tt;t) ;;[M]
    ext_call (I:=ϕ) (mkRight conv) (Γ,T',T).

  Equations typing : ∇ (x : typing_full_dom), [ϕ]⇒[exn errors] tstate_output x.π1 :=
  | (wf_ty_state; Γ; inp; T) := typing_wf_ty (Γ;inp;T)
  | (inf_state; Γ; inp; t) := typing_inf (Γ;inp;t)
  | (inf_red_state; Γ; inp; t) := typing_inf_red (Γ;inp;t)
  | (check_state; Γ; inp; t) := typing_check (Γ;inp;t).

End Typing.

#[export] Instance: forall conv : (context × term × term) ⇀ exn errors unit, PFun (typing conv).
Proof.
  intros conv.
  eapply pfun_gen, callablePropsDuo.
Defined.

Section CtxTyping.

Variable conv : (context × term × term) ⇀ exn errors unit.

  Equations check_ctx : ∇ (Γ : context), [Sing (typing conv)]⇒[exn errors] unit :=
    check_ctx ε := ret tt ;
    check_ctx (Γ,,A) :=
      rec Γ ;;[combined_orec (exn _) _ _ _]
      call_single (typing conv) (wf_ty_state;Γ;tt;A).

End CtxTyping.