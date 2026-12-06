(** * LogRel.Syntax.NormalForms: definition of normal and neutral forms, and properties. *)
From Stdlib Require Import ssrbool.
From Equations Require Import Equations. (* for depelim *)
From LogRel Require Import AutoSubst.Extra Utils.
From LogRel.Syntax Require Import BasicAst Context.

(** ** Weak-head normal forms and neutrals. *)

(** Stage OB: the type formers, as heads.  [tEqTy] and [tCast] compute once both of their types
    have such a head; [head_eqb] says whether the heads (with their grades) agree. *)
Inductive isHeadType : term -> Type :=
  | HeadSort {s} : isHeadType (tSort s)
  | HeadProd {gr A B} : isHeadType (tProd gr A B)
  | HeadNat : isHeadType tNat
  | HeadEmpty : isHeadType tEmpty
  | HeadSig {gr A B} : isHeadType (tSig gr A B)
  | HeadId {A x y} : isHeadType (tId A x y)
  | HeadSigW {gr A B} : isHeadType (tSigW gr A B)
  | HeadList {A} : isHeadType (tList A)
  | HeadProp : isHeadType tProp
  | HeadPrf {P} : isHeadType (tPrf P).

Definition head_eqb (A B : term) : bool :=
  match A, B with
  | tSort _, tSort _ => true
  | tProd g _ _, tProd g' _ _ => Nat.eqb g g'
  | tNat, tNat => true
  | tEmpty, tEmpty => true
  | tSig g _ _, tSig g' _ _ => Nat.eqb g g'
  | tId _ _ _, tId _ _ _ => true
  | tSigW g _ _, tSigW g' _ _ => Nat.eqb g g'
  | tList _, tList _ => true
  | tProp, tProp => true
  | tPrf _, tPrf _ => true
  | _, _ => false
  end.


Inductive whnf : term -> Type :=
  | whnf_tSort {s} : whnf (tSort s)
  | whnf_tProd {gr A B} : whnf (tProd gr A B)
  | whnf_tLambda {gr A t} : whnf (tLambda gr A t)
  | whnf_tNat : whnf tNat
  | whnf_tZero : whnf tZero
  | whnf_tSucc {n} : whnf (tSucc n)
  | whnf_tEmpty : whnf tEmpty
  | whnf_tSig {gr A B} : whnf (tSig gr A B)
  | whnf_tPair {gr A B a b} : whnf (tPair gr A B a b)
  | whnf_tId {A x y} : whnf (tId A x y)
  | whnf_tRefl {A x y p} : whnf (tRefl A x y p)
  | whnf_tSigW {gr A B} : whnf (tSigW gr A B)
  | whnf_tPairW {gr A B a b} : whnf (tPairW gr A B a b)
  | whnf_tList {A} : whnf (tList A)
  | whnf_tNil {A} : whnf (tNil A)
  | whnf_tCons {A hd tl} : whnf (tCons A hd tl)
  | whnf_tProp : whnf tProp
  | whnf_tPrf {P} : whnf (tPrf P)
  | whnf_tPall {A B} : whnf (tPall A B)
  | whnf_tPlam {A t} : whnf (tPlam A t)
  (** Stage J: proof applications never reduce (proofs are not computed with, by definitional
      proof irrelevance); they are weak-head normal but not neutral, like proof abstractions,
      so that closed neutrals still have a variable or a proof of ⊥ at their head. *)
  | whnf_tPapp {t u} : whnf (tPapp t u)
  (** Stage OB: the proofs of observational equalities, like the other proofs, do not reduce. *)
  | whnf_tEqRefl {A a} : whnf (tEqRefl A a)
  | whnf_tEqTyRefl {A} : whnf (tEqTyRefl A)
  | whnf_tEqTransp {A a P b e d} : whnf (tEqTransp A a P b e d)
  | whnf_whne {n} : whne n -> whnf n
with whne : term -> Type :=
  | whne_tRel {v} : whne (tRel v)
  | whne_tApp {gr n t} : whne n -> whne (tApp gr n t)
  | whne_tNatElim {gp gq P hz hs n} : whne n -> whne (tNatElim gp gq P hz hs n)
  | whne_tEmptyElim {P e} : whne e -> whne (tEmptyElim P e)
  | whne_tFst {gr p} : whne p -> whne (tFst gr p)
  | whne_tSnd {gr p} : whne p -> whne (tSnd gr p)
  | whne_tIdElim {A x P hr y e} : whne e -> whne (tIdElim A x P hr y e)
  | whne_tProdRec {r gr C t u} : whne t -> whne (tProdRec r gr C t u)
  | whne_tListElim {gp gq gr A P hn hc l} : whne l -> whne (tListElim gp gq gr A P hn hc l)
  (** Stage J: the elimination of a proof of ⊥ into any type never reduces, whatever the proof. *)
  | whne_tPAbsurd {A e} : whne (tPAbsurd A e)
  (** Stage OB: [tEq A a b] reduces on the head of [A], and at ℕ, lists and weak Σ on the heads of
      [a] then [b]; it is neutral when the head it waits for is neutral. *)
  | whne_tEq {A a b} : whne A -> whne (tEq A a b)
  | whne_tEqNatL {a b} : whne a -> whne (tEq tNat a b)
  | whne_tEqNatZeroR {b} : whne b -> whne (tEq tNat tZero b)
  | whne_tEqNatSuccR {m b} : whne b -> whne (tEq tNat (tSucc m) b)
  | whne_tEqListL {A a b} : whne a -> whne (tEq (tList A) a b)
  | whne_tEqListNilR {A A' b} : whne b -> whne (tEq (tList A) (tNil A') b)
  | whne_tEqListConsR {A A' h t b} : whne b -> whne (tEq (tList A) (tCons A' h t) b)
  | whne_tEqSigWL {gr A B a b} : whne a -> whne (tEq (tSigW gr A B) a b)
  | whne_tEqSigWR {gr A B gr' A' B' a1 a2 b} :
      whne b -> whne (tEq (tSigW gr A B) (tPairW gr' A' B' a1 a2) b)
  (** [tEqTy A B] and [tCast A B e t] reduce on the head of [A], then of [B]. *)
  | whne_tEqTyL {A B} : whne A -> whne (tEqTy A B)
  | whne_tEqTyR {A B} : isHeadType A -> whne B -> whne (tEqTy A B)
  (** A cast between a neutral type and a type in weak-head normal form reduces its argument
      (so that Cast-Refl on neutrals compares neutral arguments); it is stuck once that is neutral. *)
  | whne_tCastLH {A B e t} : whne A -> isHeadType B -> whne t -> whne (tCast A B e t)
  | whne_tCastLN {A B e t} : whne A -> whne B -> whne t -> whne (tCast A B e t)
  | whne_tCastR {A B e t} : isHeadType A -> whne B -> whne (tCast A B e t)
  (** A cast between different heads only exists in an inconsistent context, like [tPAbsurd]. *)
  | whne_tCastHead {A B e t} :
      isHeadType A -> isHeadType B -> head_eqb A B = false -> whne (tCast A B e t)
  (** Casts between weak Σ types, lists and identity types reduce on the constructor of [t]. *)
  | whne_tCastSigW {gr gr' A B A' B' e t} :
      Nat.eqb gr gr' = true -> whne t -> whne (tCast (tSigW gr A B) (tSigW gr' A' B') e t)
  | whne_tCastList {A A' e t} : whne t -> whne (tCast (tList A) (tList A') e t)
  | whne_tCastId {A x y A' x' y' e t} : whne t -> whne (tCast (tId A x y) (tId A' x' y') e t).

#[global] Hint Constructors whne whnf : gen_typing.

Equations Derive Signature for whne.

Ltac inv_whne :=
  repeat lazymatch goal with
    | H : whne _ |- _ =>
    try solve [inversion H] ; block H
  end; unblock.

Lemma neSort s : whne (tSort s) -> False.
Proof.
  inversion 1.
Qed.

Lemma nePi gr A B : whne (tProd gr A B) -> False.
Proof.
  inversion 1.
Qed.

Lemma neLambda gr A t : whne (tLambda gr A t) -> False.
Proof.
  inversion 1.
Qed.

#[global] Hint Resolve neSort nePi neLambda : gen_typing.

(** ** Restricted classes of normal forms *)

Inductive isType : term -> Type :=
  | UnivType {s} : isType (tSort s)
  | ProdType {gr A B} : isType (tProd gr A B)
  | NatType : isType tNat
  | EmptyType : isType tEmpty
  | SigType {gr A B} : isType (tSig gr A B)
  | IdType {A x y} : isType (tId A x y)
  | SigWType {gr A B} : isType (tSigW gr A B)
  | ListType {A} : isType (tList A)
  | PropSortType : isType tProp
  | PrfType {P} : isType (tPrf P)
  | NeType {A}  : whne A -> isType A.

Inductive isPosType : term -> Type :=
  | UnivPos {s} : isPosType (tSort s)
  | NatPos : isPosType tNat
  | EmptyPos : isPosType tEmpty
  | IdPos {A x y} : isPosType (tId A x y)
  | SigWPos {gr A B} : isPosType (tSigW gr A B)
  | ListPos {A} : isPosType (tList A)
  | PropSortPos : isPosType tProp
  | NePos {A}  : whne A -> isPosType A.

Inductive isFun : term -> Type :=
  | LamFun {gr A t} : isFun (tLambda gr A t)
  | NeFun  {f} : whne f -> isFun f.

Inductive isNat : term -> Type :=
  | ZeroNat : isNat tZero
  | SuccNat {t} : isNat (tSucc t)
  | NeNat {n} : whne n -> isNat n.

Inductive isPair : term -> Type :=
  | PairPair {gr A B a b} : isPair (tPair gr A B a b)
  | NePair {p} : whne p -> isPair p.

Inductive isId : term -> Type :=
  | ReflId {A x y p} : isId (tRefl A x y p)
  | NeId {n} : whne n -> isId n.

Inductive isPairW : term -> Type :=
  | PairWPairW {gr A B a b} : isPairW (tPairW gr A B a b)
  | NePairW {n} : whne n -> isPairW n.

Inductive isList : term -> Type :=
  | NilList {A} : isList (tNil A)
  | ConsList {A hd tl} : isList (tCons A hd tl)
  | NeList {n} : whne n -> isList n.

(** Stage J: weak-head normal propositions. *)
Inductive isProp : term -> Type :=
  | PallProp {A B} : isProp (tPall A B)
  | NeProp {n} : whne n -> isProp n.

Definition isPosType_isType t (i : isPosType t) : isType t.
Proof. destruct i; now constructor. Defined.

Coercion isPosType_isType : isPosType >-> isType.

Definition isType_whnf t (i : isType t) : whnf t.
Proof. destruct i; now constructor. Defined.

Coercion isType_whnf : isType >-> whnf.

Definition isFun_whnf t (i : isFun t) : whnf t.
Proof. destruct i; now constructor. Defined.

Coercion isFun_whnf : isFun >-> whnf.

Definition isPair_whnf t (i : isPair t) : whnf t.
Proof. destruct i; now constructor. Defined.

Coercion isPair_whnf : isPair >-> whnf.

Definition isNat_whnf t (i : isNat t) : whnf t :=
  match i with
  | ZeroNat => whnf_tZero
  | SuccNat => whnf_tSucc
  | NeNat n => whnf_whne n
  end.

Definition isId_whnf t (i : isId t) : whnf t :=
  match i with
  | ReflId => whnf_tRefl
  | NeId n => whnf_whne n
  end.

Definition isPairW_whnf t (i : isPairW t) : whnf t :=
  match i with
  | PairWPairW => whnf_tPairW
  | NePairW n => whnf_whne n
  end.

Definition isList_whnf t (i : isList t) : whnf t :=
  match i with
  | NilList => whnf_tNil
  | ConsList => whnf_tCons
  | NeList n => whnf_whne n
  end.

Definition isProp_whnf t (i : isProp t) : whnf t :=
  match i with
  | PallProp => whnf_tPall
  | NeProp n => whnf_whne n
  end.

#[global] Hint Resolve isPosType_isType isType_whnf isFun_whnf isNat_whnf isPair_whnf isId_whnf isPairW_whnf isList_whnf isProp_whnf : gen_typing.
#[global] Hint Constructors isPosType isType isFun isNat isId isPairW isList isProp : gen_typing.

Equations Derive Signature for isNat.

Lemma isNat_zero (n : isNat tZero) : n = ZeroNat.
Proof.
  depelim n.
  1: easy.
  inversion w.
Qed.

Lemma isNat_succ t (n : isNat (tSucc t)) : n = SuccNat.
Proof.
  depelim n.
  1: easy.
  inversion w.
Qed.

Lemma isNat_ne t (n : isNat t) : whne t -> ∑ w, n = NeNat w.
Proof.
  intros w.
  depelim n.
  1-2: now inversion w.
  now eexists.
Qed.

Derive Signature for isId.

Lemma isId_refl A x y p (n : isId (tRefl A x y p)) : n = ReflId.
Proof.
  depelim n.
  1: reflexivity.
  inversion w ; cbn ; easy.
Qed.

Lemma isId_ne t (n : isId t) : whne t -> ∑ w, n = NeId w.
Proof.
  intros w.
  dependent inversion n ; subst.
  1: inversion w.
  now eexists.
Qed.

Derive Signature for isPairW.

Lemma isPairW_pair gr A B a b (n : isPairW (tPairW gr A B a b)) : n = PairWPairW.
Proof.
  depelim n.
  1: reflexivity.
  inversion w ; cbn ; easy.
Qed.

Lemma isPairW_ne t (n : isPairW t) : whne t -> ∑ w, n = NePairW w.
Proof.
  intros w.
  dependent inversion n ; subst.
  1: inversion w.
  now eexists.
Qed.

Derive Signature for isList.

Lemma isList_ne t (n : isList t) : whne t -> ∑ w, n = NeList w.
Proof.
  intros w.
  dependent inversion n ; subst.
  1,2: inversion w.
  now eexists.
Qed.

Derive Signature for isProp.

Lemma isProp_ne t (n : isProp t) : whne t -> ∑ w, n = NeProp w.
Proof.
  intros w.
  dependent inversion n ; subst.
  1: inversion w.
  now eexists.
Qed.

(** * Unicity of witnesses *)

Derive Signature for isHeadType.

Lemma isHeadType_uniq {A} (h1 h2 : isHeadType A) : h1 = h2.
Proof. destruct h1; depelim h2; reflexivity. Qed.

Lemma isHeadType_whne {A} : isHeadType A -> whne A -> False.
Proof. intros []; inversion 1. Qed.

Definition whne_uniq {t} (w1 w2 : whne t) : w1 = w2.
Proof.
  induction w1; depelim w2; f_equal; eauto using isHeadType_uniq.
  all: try solve [exfalso; eauto using isHeadType_whne].
  all: try solve [exfalso; match goal with H : whne _ |- _ => solve [inversion H] end].
  all: try solve [exfalso; cbn in *; rewrite ?PeanoNat.Nat.eqb_refl in *; discriminate].
  all: apply Eqdep_dec.UIP_dec, Bool.bool_dec.
Qed.

Derive Signature for isType.

Definition isType_uniq {A} (w1 w2 : isType A) : w1 = w2.
Proof.
  destruct w1; depelim w2; try reflexivity; try solve [inv_whne].
  f_equal; now eapply whne_uniq.
Qed.

Lemma isNat_uniq {t} (p q : isNat t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isId_uniq {t} (p q : isId t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isPairW_uniq {t} (p q : isPairW t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isList_uniq {t} (p q : isList t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.

Lemma isProp_uniq {t} (p q : isProp t) : p = q.
Proof.
  destruct p; depind q; try easy; try now inversion w.
  f_equal; eapply whne_uniq.
Qed.


(** ** Canonical forms *)

Inductive isCanonical : term -> Type :=
  | can_tSort {s} : isCanonical (tSort s)
  | can_tProd {gr A B} : isCanonical (tProd gr A B)
  | can_tLambda {gr A t} : isCanonical (tLambda gr A t)
  | can_tNat : isCanonical tNat
  | can_tZero : isCanonical tZero
  | can_tSucc {n} : isCanonical (tSucc n)
  | can_tEmpty : isCanonical tEmpty
  | can_tSig {gr A B} : isCanonical (tSig gr A B)
  | can_tPair {gr A B a b}: isCanonical (tPair gr A B a b)
  | can_tId {A x y}: isCanonical (tId A x y)
  | can_tRefl {A x y p}: isCanonical (tRefl A x y p)
  | can_tSigW {gr A B} : isCanonical (tSigW gr A B)
  | can_tPairW {gr A B a b}: isCanonical (tPairW gr A B a b)
  | can_tList {A} : isCanonical (tList A)
  | can_tNil {A} : isCanonical (tNil A)
  | can_tCons {A hd tl} : isCanonical (tCons A hd tl)
  | can_tProp : isCanonical tProp
  | can_tPrf {P} : isCanonical (tPrf P)
  | can_tPall {A B} : isCanonical (tPall A B)
  | can_tPlam {A t} : isCanonical (tPlam A t)
  | can_tPapp {t u} : isCanonical (tPapp t u)
  | can_tEqRefl {A a} : isCanonical (tEqRefl A a)
  | can_tEqTyRefl {A} : isCanonical (tEqTyRefl A)
  | can_tEqTransp {A a P b e d} : isCanonical (tEqTransp A a P b e d).

#[global] Hint Constructors isCanonical : gen_typing.

Lemma can_whne_exclusive t : isCanonical t -> whne t -> False.
Proof.
  intros Hcan Hne.
  inversion Hcan ; subst ; inversion Hne.
Qed.

Lemma whnf_can_whne t : whnf t <~> isCanonical t + whne t.
Proof.
  split.
  - intros [].
    all: try solve [left ; now constructor | now right].
  - intros [c|w]; [destruct c; now constructor | now apply whnf_whne].
Qed.

Lemma not_can_whne t : whnf t -> ¬ isCanonical t -> whne t.
Proof.
  intros []%whnf_can_whne ; eauto.
  now intros [].
Qed.

Lemma not_whne_can t : whnf t -> ¬ whne t -> isCanonical t.
Proof.
  intros []%whnf_can_whne ; eauto.
  now intros [].
Qed.

(** ** Stacks *)
(** A representation of evaluation contexts as lists of destructors with a hole.
  A neutral is exactly a variable in an evaluation context. *)

Variant dest_entry : Type :=
| eEmptyElim (P : term)
| eNatElim (gp gq : grade) (P : term) (hs hz : term)
| eApp (gr : grade) (u : term)
| eFst (gr : grade)
| eSnd (gr : grade)
| eIdElim (A x P hr y : term)
| eProdRec (r gr : grade) (C u : term)
| eListElim (gp gq gr : grade) (A P hn hc : term).

Definition zip1 (t : term) (e : dest_entry) : term :=
match e with
  | eEmptyElim P => (tEmptyElim P t)
  | eNatElim gp gq P hs hz => (tNatElim gp gq P hs hz t)
  | eApp gr u => (tApp gr t u)
  | eFst gr => tFst gr t
  | eSnd gr => tSnd gr t
  | eIdElim A x P hr y => tIdElim A x P hr y t
  | eProdRec r gr C u => tProdRec r gr C t u
  | eListElim gp gq gr A P hn hc => tListElim gp gq gr A P hn hc t
end.

Definition stack := list dest_entry.

Fixpoint zip t (π : stack) :=
match π with
| nil => t
| cons s π => zip (zip1 t s) π
end.

Variant ty_entry : term -> Type :=
| eSort s : ty_entry (tSort s)
| eProd gr A B : ty_entry (tProd gr A B)
| eNat : ty_entry tNat
| eEmpty : ty_entry tEmpty
| eSig gr A B : ty_entry (tSig gr A B)
| eId A x y : ty_entry (tId A x y)
| eSigW gr A B : ty_entry (tSigW gr A B)
| eList A : ty_entry (tList A)
| eProp : ty_entry tProp
| ePrf P : ty_entry (tPrf P).

Variant nat_entry : term -> Type :=
| eZero : nat_entry tZero
| eSucc t : nat_entry (tSucc t).

(** ** Normal and neutral forms are stable by renaming *)

Section RenWhnf.

  #[local] Ltac push_renaming :=
  repeat match goal with
  | eq : _ = ?t⟨_⟩ |- _ =>
      destruct t ; cbn in * ; try solve [congruence] ;
      inversion eq ; subst ; clear eq
  end.

  Variable (ρ : nat -> nat).

  Lemma isHeadType_ren A : isHeadType (A⟨ρ⟩) <~> isHeadType A.
  Proof.
    split; destruct A; cbn; inversion 1; constructor.
  Qed.

  Lemma head_eqb_ren A B : head_eqb A⟨ρ⟩ B⟨ρ⟩ = head_eqb A B.
  Proof.
    destruct A, B; reflexivity.
  Qed.

  Lemma whne_ren t : whne (t⟨ρ⟩) <~> whne t.
  Proof.
    split.
    - remember t⟨ρ⟩ as t'.
      intros Hne.
      induction Hne in t, Heqt' |- * ; cbn.
      all: push_renaming.
      all: first [ solve [econstructor ; eauto]
                 | solve [econstructor ; eauto; now eapply isHeadType_ren]
                 | solve [eapply whne_tCastHead; try (now eapply isHeadType_ren);
                          now rewrite <- head_eqb_ren] ].
    - induction 1 ; cbn.
      all: first [ solve [econstructor ; eauto]
                 | solve [econstructor ; eauto; now eapply isHeadType_ren]
                 | solve [eapply whne_tCastHead; try (now eapply isHeadType_ren);
                          now rewrite head_eqb_ren] ].
  Qed.

  Lemma whnf_ren t : whnf (t⟨ρ⟩) <~> whnf t.
  Proof.
    split.
    - remember t⟨ρ⟩ as t'.
      intros Hnf.
      induction Hnf in t, Heqt' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isType_ren A : isType (A⟨ρ⟩) <~> isType A.
  Proof.
    split.
    - remember A⟨ρ⟩ as A'.
      intros Hty.
      induction Hty in A, HeqA' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isPosType_ren A : isPosType (A⟨ρ⟩) <~> isPosType A.
  Proof.
    split.
    - remember A⟨ρ⟩ as A'.
      intros Hty.
      induction Hty in A, HeqA' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isFun_ren f : isFun (f⟨ρ⟩) <~> isFun f.
  Proof.
    split.
    - remember f⟨ρ⟩ as f'.
      intros Hfun.
      induction Hfun in f, Heqf' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.


  Lemma isPair_ren p : isPair (p⟨ρ⟩) <~> isPair p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hpair.
      induction Hpair in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isId_ren p : isId (p⟨ρ⟩) <~> isId p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hid.
      induction Hid in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isPairW_ren p : isPairW (p⟨ρ⟩) <~> isPairW p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hid.
      induction Hid in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isList_ren p : isList (p⟨ρ⟩) <~> isList p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hid.
      induction Hid in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isProp_ren p : isProp (p⟨ρ⟩) <~> isProp p.
  Proof.
    split.
    - remember p⟨ρ⟩ as p'.
      intros Hid.
      induction Hid in p, Heqp' |- * ; cbn.
      all: push_renaming ; econstructor ; eauto.
      all: now eapply whne_ren ; cbn.
    - induction 1 ; cbn.
      all: econstructor.
      now eapply whne_ren.
  Qed.

  Lemma isCanonical_ren t : isCanonical (t⟨ρ⟩) <~> isCanonical t.
  Proof.
    split.
    all: destruct t ; cbn ; inversion 1.
    all: now econstructor.
  Qed.

End RenWhnf.

#[global] Hint Resolve whne_ren whnf_ren isType_ren isPosType_ren isFun_ren isId_ren isPairW_ren isList_ren isCanonical_ren : gen_typing.