(** * Stage J8 / OB5: η-long normal forms — the relation, its generic properties, and an
    executable normaliser

    Every well-typed term has an η-long normal form, computed by a type-directed relation that
    follows the typed algorithmic conversion of the fork: at a Π type a term is normalised by
    η-expansion, at a Σ type through its projections, at [Prf P] every proof has the same normal
    form [nProof] (definitional proof irrelevance), and elsewhere the term is reduced to a
    weak-head normal form whose subterms are normalised.  Normal forms are written in an
    annotation-free syntax [nf]: like algorithmic conversion, they forget the type annotations of
    [λ], [refl] (with its Forded indices and proof), weak pairs, [nil], [cons], and the
    annotations of the eliminators of [Id] and [List] that the scrutinee's type fixes.

    Stage OB (observational equality) adds the stuck equalities [tEq], [tEqTy] and the stuck
    casts [tCast].  A stuck cast between types with the same normal form is identified with its
    argument (Cast-Refl): the rule [nfNeCastRefl] gives it the normal form of its argument.  The
    other cast rules record the normal forms of both types, and ask for them to differ, so that
    normal forms stay unique.  Since Cast-Refl is a conversion rule, the Refl rule also asks for
    an evidence [RC Γ A B] that the two types are convertible: the relation is a family indexed
    by [RC].  The executable normaliser of this file computes the relation with [RC] trivial
    ([rcU]); the theorems of [EtaLong] use the relation with [RC] declarative conversion. *)
From Stdlib Require Import Lia PeanoNat.
From LogRel Require Import Utils Syntax.All GenericTyping AlgorithmicJudgments.

(** ** Normal forms *)

Inductive nf : Set :=
  (** types and codes of types *)
  | nU | nNat | nEmpty | nProp
  | nProd (g : grade) (A B : nf) | nSig (g : grade) (A B : nf) | nSigW (g : grade) (A B : nf)
  | nId (A x y : nf) | nList (A : nf) | nPrf (P : nf) | nPall (A B : nf)
  (** introduction forms; [nLam] and [nPair] are the η-long forms at Π and Σ *)
  | nZero | nSucc (t : nf) | nLam (t : nf) | nPair (a b : nf) | nRefl | nPairW (a b : nf)
  | nNil | nCons (hd tl : nf)
  (** every proof *)
  | nProof
  (** neutrals *)
  | nRel (n : nat) | nApp (g : grade) (m t : nf)
  | nNatElim (gp gq : grade) (P hz hs m : nf) | nEmptyElim (P m : nf)
  | nFst (g : grade) (m : nf) | nSnd (g : grade) (m : nf)
  | nIdElim (P hr m : nf) | nProdRec (r g : grade) (C m u : nf)
  | nListElim (gp gq gr : grade) (P hn hc m : nf) | nPAbsurd (A : nf)
  (** Stage OB: stuck equalities and casts *)
  | nEq (A a b : nf) | nEqTy (A B : nf) | nCast (A B t : nf).

Definition nf_eq_dec (v w : nf) : {v = w} + {v <> w}.
Proof. decide equality; apply grade_eq_dec. Defined.

(** The neutral normal forms. *)
Definition ne_nf (v : nf) : Prop :=
  match v with
  | nRel _ | nApp _ _ _ | nNatElim _ _ _ _ _ _ | nEmptyElim _ _ | nFst _ _ | nSnd _ _
  | nIdElim _ _ _ | nProdRec _ _ _ _ _ | nListElim _ _ _ _ _ _ _ | nPAbsurd _
  | nEq _ _ _ | nEqTy _ _ | nCast _ _ _ => True
  | _ => False
  end.

(** The heads of the normal forms of types, as [head_eqb] for terms. *)
Definition nf_head_eqb (v w : nf) : bool :=
  match v, w with
  | nU, nU | nNat, nNat | nEmpty, nEmpty | nProp, nProp => true
  | nProd g _ _, nProd g' _ _ | nSig g _ _, nSig g' _ _ | nSigW g _ _, nSigW g' _ _ => Nat.eqb g g'
  | nId _ _ _, nId _ _ _ | nList _, nList _ | nPrf _, nPrf _ => true
  | _, _ => false
  end.

(** ** The normalisation relation *)

(** [NfTy RC Γ A v]: the type [A] has normal form [v]; [NfNe RC Γ T m v]: the neutral [m] has
    normal form [v] and inferred type [T]; [NfTm RC Γ A t v]: the term [t] at type [A] has
    normal form [v].  The [Red] variants take weak-head normal inputs.  [RC Γ A B] is the
    evidence asked by Cast-Refl that [A] and [B] are convertible. *)
Section NfRel.
Context {RC : context -> term -> term -> Type}.

Inductive NfTy : context -> term -> nf -> Type :=
  | nfTy {Γ A A' v} : [A ⤳* A'] -> NfTyRed Γ A' v -> NfTy Γ A v
with NfTyRed : context -> term -> nf -> Type :=
  | nfTyPi {Γ gr A B a b} : NfTy Γ A a -> NfTy (Γ,,A) B b -> NfTyRed Γ (tProd gr A B) (nProd gr a b)
  | nfTyU {Γ} : NfTyRed Γ U nU
  | nfTyNat {Γ} : NfTyRed Γ tNat nNat
  | nfTyEmpty {Γ} : NfTyRed Γ tEmpty nEmpty
  | nfTySig {Γ gr A B a b} : NfTy Γ A a -> NfTy (Γ,,A) B b -> NfTyRed Γ (tSig gr A B) (nSig gr a b)
  | nfTyId {Γ A x y a vx vy} : NfTy Γ A a -> NfTm Γ A x vx -> NfTm Γ A y vy ->
      NfTyRed Γ (tId A x y) (nId a vx vy)
  | nfTySigW {Γ gr A B a b} : NfTy Γ A a -> NfTy (Γ,,A) B b -> NfTyRed Γ (tSigW gr A B) (nSigW gr a b)
  | nfTyList {Γ A a} : NfTy Γ A a -> NfTyRed Γ (tList A) (nList a)
  | nfTyNeu {Γ M T v} : whne M -> NfNe Γ T M v -> NfTyRed Γ M v
  | nfTyProp {Γ} : NfTyRed Γ tProp nProp
  | nfTyPrf {Γ P v} : NfTm Γ tProp P v -> NfTyRed Γ (tPrf P) (nPrf v)
with NfNe : context -> term -> term -> nf -> Type :=
  | nfNeVar {Γ n decl} : in_ctx Γ n decl -> NfNe Γ decl (tRel n) (nRel n)
  | nfNeApp {Γ gr m t A B vm vt} : NfNeRed Γ (tProd gr A B) m vm -> NfTm Γ A t vt ->
      NfNe Γ B[t..] (tApp gr m t) (nApp gr vm vt)
  | nfNeNatElim {Γ gp gq n P hz hs vn vP vz vs} : NfNeRed Γ tNat n vn -> NfTy (Γ,,tNat) P vP ->
      NfTm Γ P[tZero..] hz vz -> NfTm Γ (elimSuccHypTy gp gq P) hs vs ->
      NfNe Γ P[n..] (tNatElim gp gq P hz hs n) (nNatElim gp gq vP vz vs vn)
  | nfNeEmptyElim {Γ P e vP ve} : NfNeRed Γ tEmpty e ve -> NfTy (Γ,,tEmpty) P vP ->
      NfNe Γ P[e..] (tEmptyElim P e) (nEmptyElim vP ve)
  | nfNeFst {Γ gr m A B vm} : NfNeRed Γ (tSig gr A B) m vm -> NfNe Γ A (tFst gr m) (nFst gr vm)
  | nfNeSnd {Γ gr m A B vm} : NfNeRed Γ (tSig gr A B) m vm ->
      NfNe Γ B[(tFst gr m)..] (tSnd gr m) (nSnd gr vm)
  | nfNeIdElim {Γ A A'' x x'' P hr y y'' e ve vP vr} : NfNeRed Γ (tId A'' x'' y'') e ve ->
      NfTy (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P vP ->
      NfTm Γ P[(reflAt A x) .: x..] hr vr ->
      NfNe Γ P[e .: y..] (tIdElim A x P hr y e) (nIdElim vP vr ve)
  | nfNeProdRec {Γ r gr A B C n u vn vC vu} : NfNeRed Γ (tSigW gr A B) n vn ->
      NfTy (Γ,, tSigW gr A B) C vC -> NfTm (Γ,, A,, B) (prodRecMotive gr A B C) u vu ->
      NfNe Γ C[n..] (tProdRec r gr C n u) (nProdRec r gr vC vn vu)
  | nfNeListElim {Γ gp gq gr A A'' P hn hc n vn vP vhn vhc} : NfNeRed Γ (tList A'') n vn ->
      NfTy (Γ,, tList A) P vP -> NfTm Γ P[(tNil A)..] hn vhn -> NfTm Γ (elimConsHypTy gp gq gr A P) hc vhc ->
      NfNe Γ P[n..] (tListElim gp gq gr A P hn hc n) (nListElim gp gq gr vP vhn vhc vn)
  | nfNePAbsurd {Γ A e vA} : NfTy Γ A vA -> NfNe Γ A (tPAbsurd A e) (nPAbsurd vA)
  (** Stage OB: stuck equalities, one rule per algorithmic neutral rule. *)
  | nfNeEq {Γ A a b vA va vb} : whne A -> NfNeRed Γ U A vA -> NfTm Γ A a va -> NfTm Γ A b vb ->
      NfNe Γ tProp (tEq A a b) (nEq vA va vb)
  | nfNeEqNatL {Γ a b va vb} : NfNeRed Γ tNat a va -> NfTm Γ tNat b vb ->
      NfNe Γ tProp (tEq tNat a b) (nEq nNat va vb)
  | nfNeEqNatZeroR {Γ b vb} : NfNeRed Γ tNat b vb ->
      NfNe Γ tProp (tEq tNat tZero b) (nEq nNat nZero vb)
  | nfNeEqNatSuccR {Γ m b vm vb} : NfTm Γ tNat m vm -> NfNeRed Γ tNat b vb ->
      NfNe Γ tProp (tEq tNat (tSucc m) b) (nEq nNat (nSucc vm) vb)
  | nfNeEqListL {Γ A A'' a b vA va vb} : NfTy Γ A vA -> NfNeRed Γ (tList A'') a va ->
      NfTm Γ (tList A) b vb -> NfNe Γ tProp (tEq (tList A) a b) (nEq (nList vA) va vb)
  | nfNeEqListNilR {Γ A A'' A0 b vA vb} : NfTy Γ A vA -> NfNeRed Γ (tList A'') b vb ->
      NfNe Γ tProp (tEq (tList A) (tNil A0) b) (nEq (nList vA) nNil vb)
  | nfNeEqListConsR {Γ A A'' A0 h t b vA vh vt vb} : NfTy Γ A vA -> NfTm Γ A h vh ->
      NfTm Γ (tList A) t vt -> NfNeRed Γ (tList A'') b vb ->
      NfNe Γ tProp (tEq (tList A) (tCons A0 h t) b) (nEq (nList vA) (nCons vh vt) vb)
  | nfNeEqSigWL {Γ gr A B T a b vA vB va vb} : NfTy Γ A vA -> NfTy (Γ,,A) B vB ->
      NfNeRed Γ T a va -> NfTm Γ (tSigW gr A B) b vb ->
      NfNe Γ tProp (tEq (tSigW gr A B) a b) (nEq (nSigW gr vA vB) va vb)
  | nfNeEqSigWR {Γ gr A B T g0 A0 B0 a1 a2 b vA vB va1 va2 vb} : NfTy Γ A vA ->
      NfTy (Γ,,A) B vB -> NfTm Γ A a1 va1 -> NfTm Γ B[a1..] a2 va2 -> NfNeRed Γ T b vb ->
      NfNe Γ tProp (tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b)
        (nEq (nSigW gr vA vB) (nPairW va1 va2) vb)
  | nfNeEqTyL {Γ A B vA vB} : whne A -> NfNeRed Γ U A vA -> NfTy Γ B vB ->
      NfNe Γ tProp (tEqTy A B) (nEqTy vA vB)
  | nfNeEqTyR {Γ A B vA vB} : isHeadType A -> NfTy Γ A vA -> whne B -> NfNeRed Γ U B vB ->
      NfNe Γ tProp (tEqTy A B) (nEqTy vA vB)
  (** Stage OB: stuck casts between types with different normal forms, one rule per algorithmic
      neutral rule. *)
  | nfNeCastL {Γ A B T e t vA vB vt} : whne (tCast A B e t) -> whne A -> NfNeRed Γ U A vA ->
      NfTy Γ B vB -> NfNeRed Γ T t vt -> vA <> vB -> NfNe Γ B (tCast A B e t) (nCast vA vB vt)
  | nfNeCastR {Γ A B e t vA vB vt} : isHeadType A -> NfTy Γ A vA -> whne B -> NfNeRed Γ U B vB ->
      NfTm Γ A t vt -> vA <> vB -> NfNe Γ B (tCast A B e t) (nCast vA vB vt)
  | nfNeCastHead {Γ A B e t vA vB vt} : isHeadType A -> isHeadType B -> head_eqb A B = false ->
      NfTy Γ A vA -> NfTy Γ B vB -> NfTm Γ A t vt -> vA <> vB ->
      NfNe Γ B (tCast A B e t) (nCast vA vB vt)
  | nfNeCastSigW {Γ gr A B C D T e t vS vT vt} : NfTy Γ (tSigW gr A B) vS ->
      NfTy Γ (tSigW gr C D) vT -> NfNeRed Γ T t vt -> vS <> vT ->
      NfNe Γ (tSigW gr C D) (tCast (tSigW gr A B) (tSigW gr C D) e t) (nCast vS vT vt)
  | nfNeCastList {Γ A C T e t vS vT vt} : NfTy Γ (tList A) vS -> NfTy Γ (tList C) vT ->
      NfNeRed Γ T t vt -> vS <> vT ->
      NfNe Γ (tList C) (tCast (tList A) (tList C) e t) (nCast vS vT vt)
  | nfNeCastId {Γ A x y C u v T e t vS vT vt} : NfTy Γ (tId A x y) vS -> NfTy Γ (tId C u v) vT ->
      NfNeRed Γ T t vt -> vS <> vT ->
      NfNe Γ (tId C u v) (tCast (tId A x y) (tId C u v) e t) (nCast vS vT vt)
  (** Cast-Refl: a stuck cast between types with the same normal form, convertible by [RC],
      has the normal form of its argument. *)
  | nfNeCastRefl {Γ A B T e t a v} : whne (tCast A B e t) -> NfTy Γ A a -> NfTy Γ B a ->
      RC Γ A B -> NfNe Γ T t v -> NfNe Γ B (tCast A B e t) v
with NfNeRed : context -> term -> term -> nf -> Type :=
  | nfNeRed {Γ m A A' v} : NfNe Γ A m v -> [A ⤳* A'] -> whnf A' -> NfNeRed Γ A' m v
with NfTm : context -> term -> term -> nf -> Type :=
  | nfTm {Γ t t' A A' v} : [A ⤳* A'] -> [t ⤳* t'] -> NfTmRed Γ A' t' v -> NfTm Γ A t v
with NfTmRed : context -> term -> term -> nf -> Type :=
  | nfTmPi {Γ gr A B a b} : NfTm Γ U A a -> NfTm (Γ,,A) U B b ->
      NfTmRed Γ U (tProd gr A B) (nProd gr a b)
  | nfTmNat {Γ} : NfTmRed Γ U tNat nNat
  | nfTmZero {Γ} : NfTmRed Γ tNat tZero nZero
  | nfTmSucc {Γ t v} : NfTm Γ tNat t v -> NfTmRed Γ tNat (tSucc t) (nSucc v)
  | nfTmEmpty {Γ} : NfTmRed Γ U tEmpty nEmpty
  | nfTmFun {Γ gr f A B v} : whnf f -> NfTm (Γ,,A) B (eta_expand gr f) v ->
      NfTmRed Γ (tProd gr A B) f (nLam v)
  | nfTmSig {Γ gr A B a b} : NfTm Γ U A a -> NfTm (Γ,,A) U B b ->
      NfTmRed Γ U (tSig gr A B) (nSig gr a b)
  | nfTmPair {Γ gr p A B va vb} : whnf p -> NfTm Γ A (tFst gr p) va ->
      NfTm Γ B[(tFst gr p)..] (tSnd gr p) vb -> NfTmRed Γ (tSig gr A B) p (nPair va vb)
  | nfTmId {Γ A x y a vx vy} : NfTm Γ U A a -> NfTm Γ A x vx -> NfTm Γ A y vy ->
      NfTmRed Γ U (tId A x y) (nId a vx vy)
  | nfTmRefl {Γ A A' x x' y y' p} : NfTmRed Γ (tId A' x' y') (tRefl A x y p) nRefl
  | nfTmSigW {Γ gr A B a b} : NfTm Γ U A a -> NfTm (Γ,,A) U B b ->
      NfTmRed Γ U (tSigW gr A B) (nSigW gr a b)
  | nfTmPairW {Γ gr A B A' B' a b va vb} : NfTm Γ A a va -> NfTm Γ B[a..] b vb ->
      NfTmRed Γ (tSigW gr A B) (tPairW gr A' B' a b) (nPairW va vb)
  | nfTmList {Γ A a} : NfTm Γ U A a -> NfTmRed Γ U (tList A) (nList a)
  | nfTmNil {Γ A A'} : NfTmRed Γ (tList A) (tNil A') nNil
  | nfTmCons {Γ A A' hd tl vh vt} : NfTm Γ A hd vh -> NfTm Γ (tList A) tl vt ->
      NfTmRed Γ (tList A) (tCons A' hd tl) (nCons vh vt)
  | nfTmNeu {Γ m T P v} : NfNe Γ T m v -> isPosType P -> NfTmRed Γ P m v
  | nfTmPrfTy {Γ P v} : NfTm Γ tProp P v -> NfTmRed Γ U (tPrf P) (nPrf v)
  | nfTmPall {Γ A B a b} : NfTy Γ A a -> NfTm (Γ,,A) tProp B b -> NfTmRed Γ tProp (tPall A B) (nPall a b)
  | nfTmPrf {Γ P t T v} : whnf t -> (whne t -> NfNe Γ T t v) -> NfTmRed Γ (tPrf P) t nProof.

Scheme
  Minimality for NfTy Sort Type with
  Minimality for NfTyRed Sort Type with
  Minimality for NfNe Sort Type with
  Minimality for NfNeRed Sort Type with
  Minimality for NfTm Sort Type with
  Minimality for NfTmRed Sort Type.

Combined Scheme NfInd from NfTy_rect_nodep, NfTyRed_rect_nodep, NfNe_rect_nodep,
  NfNeRed_rect_nodep, NfTm_rect_nodep, NfTmRed_rect_nodep.

Definition NfIndConcl (PTy PTyRed : context -> term -> nf -> Type)
  (PNe PNeRed PTm PTmRed : context -> term -> term -> nf -> Type) : Type :=
  Datatypes.prod (forall Γ A v, NfTy Γ A v -> PTy Γ A v) (Datatypes.prod (forall Γ A v, NfTyRed Γ A v -> PTyRed Γ A v)
  (Datatypes.prod (forall Γ T m v, NfNe Γ T m v -> PNe Γ T m v) (Datatypes.prod (forall Γ T m v, NfNeRed Γ T m v -> PNeRed Γ T m v)
  (Datatypes.prod (forall Γ A t v, NfTm Γ A t v -> PTm Γ A t v) (forall Γ A t v, NfTmRed Γ A t v -> PTmRed Γ A t v))))).

End NfRel.

Arguments NfTy : clear implicits.
Arguments NfTyRed : clear implicits.
Arguments NfNe : clear implicits.
Arguments NfNeRed : clear implicits.
Arguments NfTm : clear implicits.
Arguments NfTmRed : clear implicits.
Arguments NfIndConcl : clear implicits.

(** The two instances: no evidence (the executable normaliser), and declarative conversion
    (the theorems of [EtaLong]). *)
Definition rcU : context -> term -> term -> Type := fun _ _ _ => unit.

(** ** Weak-head shape *)

Lemma head_whnf {A} : isHeadType A -> whnf A.
Proof. destruct 1; constructor. Qed.

Section Generic.
Context {RC : context -> term -> term -> Type}.

Lemma nf_wh : NfIndConcl RC (fun _ _ _ => unit) (fun _ A _ => isType A)
  (fun _ _ m _ => whne m) (fun _ T m _ => whne m × whnf T)
  (fun _ _ _ _ => unit) (fun _ A t _ => isType A × whnf t).
Proof.
  apply NfInd.
  all: intros; prod_splitter; prod_hyp_splitter.
  all: try solve [now constructor | eauto using isPosType_isType | econstructor; eauto using Nat.eqb_refl].
Qed.

Lemma nf_ne_whne {Γ T m v} : NfNe RC Γ T m v -> whne m.
Proof. destruct nf_wh as (_&_&h&_); apply h. Qed.

Lemma nf_ner_wh {Γ T m v} : NfNeRed RC Γ T m v -> whne m × whnf T.
Proof. destruct nf_wh as (_&_&_&h&_); apply h. Qed.

Lemma nf_tyr_wh {Γ A v} : NfTyRed RC Γ A v -> isType A.
Proof. destruct nf_wh as (_&h&_); apply h. Qed.

Lemma nf_tmr_wh {Γ A t v} : NfTmRed RC Γ A t v -> isType A × whnf t.
Proof. destruct nf_wh as (_&_&_&_&_&h); apply h. Qed.

(** The normal form of a neutral is a neutral normal form. *)
Lemma nf_ne_out_all : NfIndConcl RC (fun _ _ _ => unit) (fun _ _ _ => unit)
  (fun _ _ _ v => ne_nf v) (fun _ _ _ v => ne_nf v) (fun _ _ _ _ => unit) (fun _ _ _ _ => unit).
Proof. apply NfInd; intros; first [exact tt | exact I | assumption]. Qed.

Lemma nf_ne_out {Γ T m v} : NfNe RC Γ T m v -> ne_nf v.
Proof. destruct nf_ne_out_all as (_&_&h&_); apply h. Qed.

Lemma nf_ner_out {Γ T m v} : NfNeRed RC Γ T m v -> ne_nf v.
Proof. destruct nf_ne_out_all as (_&_&_&h&_); apply h. Qed.

(** Inversions of the reduction steps. *)

Lemma nfTy_inv {Γ A v} : NfTy RC Γ A v -> ∑ A', [A ⤳* A'] × NfTyRed RC Γ A' v.
Proof. intros h; destruct h; eexists; split; eassumption. Qed.

Lemma nfNeRed_inv {Γ T m v} : NfNeRed RC Γ T m v -> ∑ T0, [× NfNe RC Γ T0 m v, [T0 ⤳* T] & whnf T].
Proof. intros h; destruct h; eexists; split; eassumption. Qed.

Lemma nfTm_inv {Γ A t v} : NfTm RC Γ A t v -> ∑ A' t', [× [A ⤳* A'], [t ⤳* t'] & NfTmRed RC Γ A' t' v].
Proof. intros h; destruct h; do 2 eexists; split; eassumption. Qed.

Lemma nf_ty_whnf {Γ A v} : whnf A -> NfTy RC Γ A v -> NfTyRed RC Γ A v.
Proof. intros w h; destruct (nfTy_inv h) as [A' [r h']]; now rewrite (red_whnf _ _ r w). Qed.

(** A neutral type's normal form is the normal form of the neutral. *)
Lemma ne_to_ty {Γ T A v} : NfNeRed RC Γ T A v -> NfTy RC Γ A v.
Proof.
  intros h; destruct (nfNeRed_inv h) as [T0 [h0 _ _]].
  econstructor; [reflexivity|]; econstructor; [now eapply nf_ne_whne|exact h0].
Qed.

Lemma nf_ty_ne_inv {Γ A v} : whne A -> NfTy RC Γ A v -> ∑ T, NfNe RC Γ T A v.
Proof.
  intros w h; eapply nf_ty_whnf in h; [|now constructor].
  inversion h; subst; try solve [inversion w]; eexists; eassumption.
Qed.

(** ** Heads of the normal forms of types *)

Lemma nf_ty_head_not_ne {Γ A v} : isHeadType A -> NfTy RC Γ A v -> ~ ne_nf v.
Proof.
  intros hd h; eapply nf_ty_whnf in h; [|now eapply head_whnf].
  destruct hd; inversion h; subst; try solve [intros []];
  match goal with w : whne _ |- _ => exfalso; inversion w end.
Qed.

Lemma nf_ty_whne_ne {Γ A v} : whne A -> NfTy RC Γ A v -> ne_nf v.
Proof. intros w h; destruct (nf_ty_ne_inv w h) as [T h']; now eapply nf_ne_out. Qed.

Lemma nf_head_eqb_spec {Γ Δ A B a b} : isHeadType A -> isHeadType B ->
  NfTy RC Γ A a -> NfTy RC Δ B b -> nf_head_eqb a b = head_eqb A B.
Proof.
  intros hA hB ha hb.
  eapply nf_ty_whnf in ha; [|now eapply head_whnf].
  eapply nf_ty_whnf in hb; [|now eapply head_whnf].
  destruct hA; inversion ha; subst; try (match goal with w : whne _ |- _ => exfalso; inversion w end);
  destruct hB; inversion hb; subst; try (match goal with w : whne _ |- _ => exfalso; inversion w end);
  reflexivity.
Qed.

Lemma nf_ty_head_neq {Γ Δ A B a b} : isHeadType A -> isHeadType B -> head_eqb A B = false ->
  NfTy RC Γ A a -> NfTy RC Δ B b -> a <> b.
Proof.
  intros hA hB e ha hb ->.
  pose proof (nf_head_eqb_spec hA hB ha hb) as e1.
  pose proof (nf_head_eqb_spec hA hA ha ha) as e2.
  rewrite e1 in e2; rewrite e in e2.
  destruct hA; cbn in e2; rewrite ?Nat.eqb_refl in e2; discriminate.
Qed.

(** The normal forms of a head type and a neutral type differ. *)
Lemma nf_ty_head_ne_neq {Γ Δ A B a b} : isHeadType A -> whne B ->
  NfTy RC Γ A a -> NfTy RC Δ B b -> a <> b.
Proof.
  intros hA wB ha hb ->.
  eapply nf_ty_head_not_ne; [exact hA|exact ha|].
  eapply nf_ty_whne_ne; eassumption.
Qed.

End Generic.

(** ** Determinism *)

Ltac nf_refute :=
  match goal with
  | h : NfNe _ _ _ ?t _ |- _ => let w := fresh "w" in pose proof (nf_ne_whne h) as w; solve [inversion w]
  | h : NfNeRed _ _ _ ?t _ |- _ => let w := fresh "w" in pose proof (fst (nf_ner_wh h)) as w; solve [inversion w]
  | h : whne _ |- _ => solve [inversion h]
  | h : isPosType _ |- _ => solve [inversion h; subst; match goal with w : whne _ |- _ => inversion w end]
  | h1 : isHeadType ?A, h2 : whne ?A |- _ => exfalso; exact (isHeadType_whne h1 h2)
  | h : head_eqb _ _ = false |- _ => solve [cbn in h; rewrite ?Nat.eqb_refl in h; discriminate h]
  end.

Ltac nf_red_det :=
  repeat match goal with
  | r1 : [?A ⤳* ?A1], r2 : [?A ⤳* ?A2], h1 : NfTyRed _ _ ?A1 _, h2 : NfTyRed _ _ ?A2 _ |- _ =>
      assert (A1 = A2) by (eapply whred_det; tea; eapply isType_whnf, nf_tyr_wh; eassumption);
      subst A2; clear r2
  | r1 : [?A ⤳* ?A1], r2 : [?A ⤳* ?A2], h1 : NfTmRed _ _ ?A1 _ _, h2 : NfTmRed _ _ ?A2 _ _ |- _ =>
      assert (A1 = A2) by (eapply whred_det; tea; eapply isType_whnf, (fun h => fst (nf_tmr_wh h)); eassumption);
      subst A2; clear r2
  | r1 : [?t ⤳* ?t1], r2 : [?t ⤳* ?t2], h1 : NfTmRed _ _ _ ?t1 _, h2 : NfTmRed _ _ _ ?t2 _ |- _ =>
      assert (t1 = t2) by (eapply whred_det; tea; eapply (fun h => snd (nf_tmr_wh h)); eassumption);
      subst t2; clear r2
  end.

Ltac nf_use_ih :=
  repeat match goal with
  | ih : forall w, NfTy _ ?Γ ?A w -> _ = w, h : NfTy _ ?Γ ?A _ |- _ => apply ih in h; subst
  | ih : forall w, NfTy _ ?Γ ?A w -> _ = w, h : NfNeRed _ ?Γ _ ?A _ |- _ => apply ne_to_ty, ih in h; subst
  | ih : forall w, NfTyRed _ ?Γ ?A w -> _ = w, h : NfTyRed _ ?Γ ?A _ |- _ => apply ih in h; subst
  | ih : forall w, NfTm _ ?Γ ?A ?t w -> _ = w, h : NfTm _ ?Γ ?A ?t _ |- _ => apply ih in h; subst
  | ih : forall w, NfTmRed _ ?Γ ?A ?t w -> _ = w, h : NfTmRed _ ?Γ ?A ?t _ |- _ => apply ih in h; subst
  | ih : forall T' w, NfNe _ ?Γ T' ?m w -> _ = w, h : NfNe _ ?Γ _ ?m _ |- _ => apply ih in h; subst
  | ih : forall T' w, NfNe _ ?Γ T' ?m w -> _ = w, h : NfTy _ ?Γ ?m _, wm : whne ?m |- _ =>
      let T := fresh "T" in let h' := fresh "h" in
      destruct (nf_ty_ne_inv wm h) as [T h']; clear h; apply ih in h'; subst
  | ih : forall T' w, NfNe _ ?Γ T' ?m w -> _, h : NfNe _ ?Γ _ ?m _ |- _ =>
      apply ih in h as [? ?]; subst
  | ih : forall T' w, NfNeRed _ ?Γ T' ?m w -> _, h : NfNeRed _ ?Γ _ ?m _ |- _ =>
      apply ih in h as [? ?]; subst
  | e : tProd _ _ _ = tProd _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tSig _ _ _ = tSig _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tSigW _ _ _ = tSigW _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tId _ _ _ = tId _ _ _ |- _ => injection e; clear e; intros; subst
  | e : tList _ = tList _ |- _ => injection e; clear e; intros; subst
  end.

Section Det.
Context {RC : context -> term -> term -> Type}.

Lemma nf_det : NfIndConcl RC
  (fun Γ A v => forall w, NfTy RC Γ A w -> v = w)
  (fun Γ A v => forall w, NfTyRed RC Γ A w -> v = w)
  (fun Γ T m v => forall T' w, NfNe RC Γ T' m w -> T = T' × v = w)
  (fun Γ T m v => (forall T' w, NfNeRed RC Γ T' m w -> T = T' × v = w) ×
                  (forall T' w, NfNe RC Γ T' m w -> v = w))
  (fun Γ A t v => forall w, NfTm RC Γ A t w -> v = w)
  (fun Γ A t v => forall w, NfTmRed RC Γ A t w -> v = w).
Proof.
  apply NfInd.
  all: intros.
  all: lazymatch goal with
  | |- prod (forall _ _, NfNeRed _ _ _ _ _ -> _) _ =>
      match goal with ih : forall T' w, NfNe _ _ T' _ w -> _ |- _ =>
        split; intros T'' w' h';
        [ inversion h'; subst;
          match goal with h0 : NfNe _ _ _ _ w' |- _ => destruct (ih _ _ h0) as [e1 e2] end;
          subst; split; [eapply whred_det; eassumption|reflexivity]
        | now destruct (ih _ _ h') ] end
  | |- _ => match goal with h : _ |- _ => inversion h; subst end
  end.
  all: try nf_refute.
  all: repeat match goal with h : prod _ _ |- _ => destruct h end.
  all: nf_red_det.
  all: nf_use_ih.
  all: try solve [easy | split; reflexivity | f_equal; eauto | exfalso; eauto].
  all: try (split; [|reflexivity]; eapply in_ctx_inj; eassumption).
Qed.

Corollary nf_ty_det {Γ A v w} : NfTy RC Γ A v -> NfTy RC Γ A w -> v = w.
Proof. intros h1 h2; destruct nf_det as (H&_); exact (H _ _ _ h1 _ h2). Qed.

Corollary nf_tyr_det {Γ A v w} : NfTyRed RC Γ A v -> NfTyRed RC Γ A w -> v = w.
Proof. intros h1 h2; destruct nf_det as (_&H&_); exact (H _ _ _ h1 _ h2). Qed.

Corollary nf_ne_det {Γ T T' m v w} : NfNe RC Γ T m v -> NfNe RC Γ T' m w -> T = T' × v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&H&_); exact (H _ _ _ _ h1 _ _ h2). Qed.

Corollary nf_ner_det {Γ T T' m v w} : NfNeRed RC Γ T m v -> NfNeRed RC Γ T' m w -> T = T' × v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&_&H&_); exact (fst (H _ _ _ _ h1) _ _ h2). Qed.

Corollary nf_tm_det {Γ A t v w} : NfTm RC Γ A t v -> NfTm RC Γ A t w -> v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&_&_&H&_); exact (H _ _ _ _ h1 _ h2). Qed.

Corollary nf_tmr_det {Γ A t v w} : NfTmRed RC Γ A t v -> NfTmRed RC Γ A t w -> v = w.
Proof. intros h1 h2; destruct nf_det as (_&_&_&_&_&H); exact (H _ _ _ _ h1 _ h2). Qed.

End Det.

(** ** A normal form derivation is an algorithmic self-conversion

    When the evidence of Cast-Refl is an algorithmic conversion (or implies one). *)
Section Self.
Context {RC : context -> term -> term -> Type}
  (HRC : forall Γ A B, RC Γ A B -> ConvTypeAlg Γ A B).

Lemma nf_self : NfIndConcl RC
  (fun Γ A _ => ConvTypeAlg Γ A A) (fun Γ A _ => ConvTypeRedAlg Γ A A)
  (fun Γ T m _ => ConvNeuAlg Γ T m m) (fun Γ T m _ => ConvNeuRedAlg Γ T m m)
  (fun Γ A t _ => ConvTermAlg Γ A t t) (fun Γ A t _ => ConvTermRedAlg Γ A t t).
Proof.
  apply NfInd.
  all: intros.
  all: try solve [econstructor; eauto].
  (* Cast-Refl: through the argument on both sides *)
  eapply neuCastReflLAlg; [assumption|now eapply HRC|].
  eapply neuCastReflRAlg; [assumption|now eapply HRC|eassumption].
Qed.

End Self.

(** ** Shapes of normal forms *)

Section Shapes.
Context {RC : context -> term -> term -> Type}.

Lemma nf_ty_sigW_shape {Γ g A B v} : NfTy RC Γ (tSigW g A B) v -> ∑ a b, v = nSigW g a b.
Proof. intros h; eapply nf_ty_whnf in h; [|constructor]; inversion h; subst; try nf_refute; now do 2 eexists. Qed.

Lemma nf_ty_list_shape {Γ A v} : NfTy RC Γ (tList A) v -> ∑ a, v = nList a.
Proof. intros h; eapply nf_ty_whnf in h; [|constructor]; inversion h; subst; try nf_refute; now eexists. Qed.

Lemma nf_ty_id_shape {Γ A x y v} : NfTy RC Γ (tId A x y) v -> ∑ a vx vy, v = nId a vx vy.
Proof. intros h; eapply nf_ty_whnf in h; [|constructor]; inversion h; subst; try nf_refute; now do 3 eexists. Qed.

(** A stuck cast whose top rule is Cast-Refl. *)
Definition refl_shape (Γ : context) (T o : term) (v : nf) : Type :=
  ∑ X Y ep o0 x T0, [× o = tCast X Y ep o0, T = Y, whne o, NfTy RC Γ X x, NfTy RC Γ Y x, RC Γ X Y
    & NfNe RC Γ T0 o0 v].

Definition notReflTop (Γ : context) (o : term) (v : nf) : Type := forall T, refl_shape Γ T o v -> False.

End Shapes.

Arguments refl_shape : clear implicits.
Arguments notReflTop : clear implicits.

Ltac ne_out_refute :=
  match goal with
  | o : ne_nf _ |- _ => solve [cbn in o; destruct o]
  | h : NfNe _ _ _ _ _ |- _ => let o := fresh "o" in pose proof (nf_ne_out h) as o; solve [cbn in o; destruct o]
  | h : NfNeRed _ _ _ _ _ |- _ => let o := fresh "o" in pose proof (nf_ner_out h) as o; solve [cbn in o; destruct o]
  | n : ~ ne_nf _ |- _ => solve [exfalso; apply n; exact I]
  | n : ~ ne_nf ?v, h : NfNeRed _ _ _ _ ?v |- _ => solve [exfalso; exact (n (nf_ner_out h))]
  | n : ~ ne_nf ?v, h : NfNe _ _ _ _ ?v |- _ => solve [exfalso; exact (n (nf_ne_out h))]
  | o : ne_nf ?v, h : NfTy _ _ ?A ?v |- _ =>
      solve [exfalso; refine (nf_ty_head_not_ne _ h o); first [assumption | constructor]]
  end.

Ltac refl_refute :=
  match goal with nr : notReflTop _ _ _ _ |- _ =>
    solve [exfalso; eapply nr; do 6 eexists; split;
      first [reflexivity | eassumption]] end.

Ltac head_refute :=
  match goal with
  | e : nf_head_eqb ?a ?b = false, ha : NfTy _ _ ?A ?a, hb : NfTy _ _ ?B ?b |- _ =>
      solve [exfalso; rewrite (nf_head_eqb_spec (A := A) (B := B) ltac:(constructor) ltac:(constructor) ha hb) in e;
        cbn in e; rewrite ?Nat.eqb_refl in e; discriminate e]
  | e : head_eqb ?A ?B = false, hA : isHeadType ?A, hB : isHeadType ?B,
    ha : NfTy _ _ ?A ?a, hb : NfTy _ _ ?B ?b |- _ =>
      solve [exfalso; rewrite <- (nf_head_eqb_spec hA hB ha hb) in e;
        cbn in e; rewrite ?Nat.eqb_refl in e; discriminate e]
  | h : NfTy _ _ ?A ?v |- _ =>
      let e := fresh "e" in
      solve [first [destruct (nf_ty_list_shape h) as [? e] | destruct (nf_ty_sigW_shape h) as [? [? e]]
        | destruct (nf_ty_id_shape h) as [? [? [? e]]]]; discriminate e]
  end.

Ltac nf_inv_tac h :=
  inversion h; subst; try ne_out_refute; try nf_refute; try refl_refute; try head_refute;
  repeat match goal with
  | |- sigT _ => eexists
  | |- prod _ _ => split
  | |- and3 _ _ _ => split
  | |- and4 _ _ _ _ => split
  | |- and5 _ _ _ _ _ => split
  | |- and6 _ _ _ _ _ _ => split
  | |- and7 _ _ _ _ _ _ _ => split
  | |- and8 _ _ _ _ _ _ _ _ => split
  end;
  lazymatch goal with |- _ = _ => first [reflexivity | eassumption] | |- _ => eassumption end.

(** ** Inversions of normal form derivations with a given normal form *)

Section NfInv.
  Context {RC : context -> term -> term -> Type} {Γ : context}.

  Lemma tyr_pi_inv {C g a b} : NfTyRed RC Γ C (nProd g a b) ->
    ∑ A2 B2, [× C = tProd g A2 B2, NfTy RC Γ A2 a & NfTy RC (Γ,, A2) B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_sig_inv {C g a b} : NfTyRed RC Γ C (nSig g a b) ->
    ∑ A2 B2, [× C = tSig g A2 B2, NfTy RC Γ A2 a & NfTy RC (Γ,, A2) B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_sigW_inv {C g a b} : NfTyRed RC Γ C (nSigW g a b) ->
    ∑ A2 B2, [× C = tSigW g A2 B2, NfTy RC Γ A2 a & NfTy RC (Γ,, A2) B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_id_inv {C a vx vy} : NfTyRed RC Γ C (nId a vx vy) ->
    ∑ A2 x2 y2, [× C = tId A2 x2 y2, NfTy RC Γ A2 a, NfTm RC Γ A2 x2 vx & NfTm RC Γ A2 y2 vy].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_list_inv {C a} : NfTyRed RC Γ C (nList a) -> ∑ A2, C = tList A2 × NfTy RC Γ A2 a.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_prf_inv {C vp} : NfTyRed RC Γ C (nPrf vp) -> ∑ Q, C = tPrf Q × NfTm RC Γ tProp Q vp.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_U_inv {C} : NfTyRed RC Γ C nU -> C = U.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_nat_inv {C} : NfTyRed RC Γ C nNat -> C = tNat.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_empty_inv {C} : NfTyRed RC Γ C nEmpty -> C = tEmpty.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_prop_inv {C} : NfTyRed RC Γ C nProp -> C = tProp.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tyr_ne_inv {C v} : ne_nf v -> NfTyRed RC Γ C v -> whne C × ∑ T, NfNe RC Γ T C v.
  Proof. intros o h; nf_inv_tac h. Qed.

  Lemma ne_rel_inv {T u k} : NfNe RC Γ T u (nRel k) -> notReflTop RC Γ u (nRel k) ->
    u = tRel k × in_ctx Γ k T.
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_app_inv {T u g vm vt} : NfNe RC Γ T u (nApp g vm vt) -> notReflTop RC Γ u (nApp g vm vt) ->
    ∑ n2 u2 A2 B2, [× u = tApp g n2 u2, T = B2[u2..], NfNeRed RC Γ (tProd g A2 B2) n2 vm & NfTm RC Γ A2 u2 vt].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_natElim_inv {T u gp gq vP vz vs vn} : NfNe RC Γ T u (nNatElim gp gq vP vz vs vn) ->
    notReflTop RC Γ u (nNatElim gp gq vP vz vs vn) ->
    ∑ P2 hz2 hs2 n2, [× u = tNatElim gp gq P2 hz2 hs2 n2, T = P2[n2..], NfNeRed RC Γ tNat n2 vn,
      NfTy RC (Γ,, tNat) P2 vP, NfTm RC Γ P2[tZero..] hz2 vz & NfTm RC Γ (elimSuccHypTy gp gq P2) hs2 vs].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_emptyElim_inv {T u vP ve} : NfNe RC Γ T u (nEmptyElim vP ve) ->
    notReflTop RC Γ u (nEmptyElim vP ve) ->
    ∑ P2 e2, [× u = tEmptyElim P2 e2, T = P2[e2..], NfNeRed RC Γ tEmpty e2 ve & NfTy RC (Γ,, tEmpty) P2 vP].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_fst_inv {T u g vm} : NfNe RC Γ T u (nFst g vm) -> notReflTop RC Γ u (nFst g vm) ->
    ∑ n2 A2 B2, [× u = tFst g n2, T = A2 & NfNeRed RC Γ (tSig g A2 B2) n2 vm].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_snd_inv {T u g vm} : NfNe RC Γ T u (nSnd g vm) -> notReflTop RC Γ u (nSnd g vm) ->
    ∑ n2 A2 B2, [× u = tSnd g n2, T = B2[(tFst g n2)..] & NfNeRed RC Γ (tSig g A2 B2) n2 vm].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_idElim_inv {T u vP vr ve} : NfNe RC Γ T u (nIdElim vP vr ve) ->
    notReflTop RC Γ u (nIdElim vP vr ve) ->
    ∑ A2 x2 P2 hr2 y2 e2 A3 x3 y3, [× u = tIdElim A2 x2 P2 hr2 y2 e2, T = P2[e2 .: y2..],
      NfNeRed RC Γ (tId A3 x3 y3) e2 ve,
      NfTy RC (Γ,, A2,, tId A2⟨@wk1 Γ A2⟩ x2⟨@wk1 Γ A2⟩ (tRel 0)) P2 vP
      & NfTm RC Γ P2[(reflAt A2 x2) .: x2..] hr2 vr].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_prodRec_inv {T u r g vC vn vu} : NfNe RC Γ T u (nProdRec r g vC vn vu) ->
    notReflTop RC Γ u (nProdRec r g vC vn vu) ->
    ∑ C2 n2 u2 A2 B2, [× u = tProdRec r g C2 n2 u2, T = C2[n2..], NfNeRed RC Γ (tSigW g A2 B2) n2 vn,
      NfTy RC (Γ,, tSigW g A2 B2) C2 vC & NfTm RC (Γ,, A2,, B2) (prodRecMotive g A2 B2 C2) u2 vu].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_listElim_inv {T u gp gq gr vP vhn vhc vn} : NfNe RC Γ T u (nListElim gp gq gr vP vhn vhc vn) ->
    notReflTop RC Γ u (nListElim gp gq gr vP vhn vhc vn) ->
    ∑ A2 P2 hn2 hc2 n2 A3, [× u = tListElim gp gq gr A2 P2 hn2 hc2 n2, T = P2[n2..],
      NfNeRed RC Γ (tList A3) n2 vn, NfTy RC (Γ,, tList A2) P2 vP, NfTm RC Γ P2[(tNil A2)..] hn2 vhn
      & NfTm RC Γ (elimConsHypTy gp gq gr A2 P2) hc2 vhc].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_pAbsurd_inv {T u vA} : NfNe RC Γ T u (nPAbsurd vA) -> notReflTop RC Γ u (nPAbsurd vA) ->
    ∑ A2 e2, [× u = tPAbsurd A2 e2, T = A2 & NfTy RC Γ A2 vA].
  Proof. intros h nr; nf_inv_tac h. Qed.

  (** Stage OB: the stuck equalities. *)
  Lemma ne_eq_ne_inv {T u vA va vb} : ne_nf vA -> NfNe RC Γ T u (nEq vA va vb) ->
    notReflTop RC Γ u (nEq vA va vb) ->
    ∑ A2 a2 b2, [× u = tEq A2 a2 b2, T = tProp, whne A2, NfNeRed RC Γ U A2 vA,
      NfTm RC Γ A2 a2 va & NfTm RC Γ A2 b2 vb].
  Proof. intros o h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_natL_inv {T u va vb} : ne_nf va -> NfNe RC Γ T u (nEq nNat va vb) ->
    notReflTop RC Γ u (nEq nNat va vb) ->
    ∑ a2 b2, [× u = tEq tNat a2 b2, T = tProp, NfNeRed RC Γ tNat a2 va & NfTm RC Γ tNat b2 vb].
  Proof. intros o h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_natZ_inv {T u vb} : NfNe RC Γ T u (nEq nNat nZero vb) ->
    notReflTop RC Γ u (nEq nNat nZero vb) ->
    ∑ b2, [× u = tEq tNat tZero b2, T = tProp & NfNeRed RC Γ tNat b2 vb].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_natS_inv {T u vm vb} : NfNe RC Γ T u (nEq nNat (nSucc vm) vb) ->
    notReflTop RC Γ u (nEq nNat (nSucc vm) vb) ->
    ∑ m2 b2, [× u = tEq tNat (tSucc m2) b2, T = tProp, NfTm RC Γ tNat m2 vm & NfNeRed RC Γ tNat b2 vb].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_listL_inv {T u vA va vb} : ne_nf va -> NfNe RC Γ T u (nEq (nList vA) va vb) ->
    notReflTop RC Γ u (nEq (nList vA) va vb) ->
    ∑ A2 A3 a2 b2, [× u = tEq (tList A2) a2 b2, T = tProp, NfTy RC Γ A2 vA,
      NfNeRed RC Γ (tList A3) a2 va & NfTm RC Γ (tList A2) b2 vb].
  Proof. intros o h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_listN_inv {T u vA vb} : NfNe RC Γ T u (nEq (nList vA) nNil vb) ->
    notReflTop RC Γ u (nEq (nList vA) nNil vb) ->
    ∑ A2 A3 A0 b2, [× u = tEq (tList A2) (tNil A0) b2, T = tProp, NfTy RC Γ A2 vA
      & NfNeRed RC Γ (tList A3) b2 vb].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_listC_inv {T u vA vh vt vb} : NfNe RC Γ T u (nEq (nList vA) (nCons vh vt) vb) ->
    notReflTop RC Γ u (nEq (nList vA) (nCons vh vt) vb) ->
    ∑ A2 A3 A0 h2 t2 b2, [× u = tEq (tList A2) (tCons A0 h2 t2) b2, T = tProp, NfTy RC Γ A2 vA,
      NfTm RC Γ A2 h2 vh, NfTm RC Γ (tList A2) t2 vt & NfNeRed RC Γ (tList A3) b2 vb].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_sigWL_inv {T u g vA vB va vb} : ne_nf va -> NfNe RC Γ T u (nEq (nSigW g vA vB) va vb) ->
    notReflTop RC Γ u (nEq (nSigW g vA vB) va vb) ->
    ∑ A2 B2 T2 a2 b2, [× u = tEq (tSigW g A2 B2) a2 b2, T = tProp, NfTy RC Γ A2 vA,
      NfTy RC (Γ,, A2) B2 vB, NfNeRed RC Γ T2 a2 va & NfTm RC Γ (tSigW g A2 B2) b2 vb].
  Proof. intros o h nr; nf_inv_tac h. Qed.
  Lemma ne_eq_sigWR_inv {T u g vA vB va1 va2 vb} :
    NfNe RC Γ T u (nEq (nSigW g vA vB) (nPairW va1 va2) vb) ->
    notReflTop RC Γ u (nEq (nSigW g vA vB) (nPairW va1 va2) vb) ->
    ∑ A2 B2 T2 g0 A0 B0 a1 a2 b2, [× u = tEq (tSigW g A2 B2) (tPairW g0 A0 B0 a1 a2) b2, T = tProp,
      NfTy RC Γ A2 vA, NfTy RC (Γ,, A2) B2 vB, NfTm RC Γ A2 a1 va1, NfTm RC Γ B2[a1..] a2 va2
      & NfNeRed RC Γ T2 b2 vb].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_eqTy_L_inv {T u vA vB} : ne_nf vA -> NfNe RC Γ T u (nEqTy vA vB) ->
    notReflTop RC Γ u (nEqTy vA vB) ->
    ∑ A2 B2, [× u = tEqTy A2 B2, T = tProp, whne A2, NfNeRed RC Γ U A2 vA & NfTy RC Γ B2 vB].
  Proof. intros o h nr; nf_inv_tac h. Qed.
  Lemma ne_eqTy_R_inv {T u vA vB} : ~ ne_nf vA -> NfNe RC Γ T u (nEqTy vA vB) ->
    notReflTop RC Γ u (nEqTy vA vB) ->
    ∑ A2 B2, [× u = tEqTy A2 B2, T = tProp, isHeadType A2, NfTy RC Γ A2 vA, whne B2
      & NfNeRed RC Γ U B2 vB].
  Proof. intros o h nr; nf_inv_tac h. Qed.

  (** Stage OB: the stuck casts that are not Cast-Refl. *)
  Lemma ne_cast_L_inv {T u vA vB vt} : ne_nf vA -> NfNe RC Γ T u (nCast vA vB vt) ->
    notReflTop RC Γ u (nCast vA vB vt) ->
    ∑ A2 B2 T2 e2 t2, [× u = tCast A2 B2 e2 t2, T = B2, whne u, whne A2, NfNeRed RC Γ U A2 vA,
      NfTy RC Γ B2 vB & NfNeRed RC Γ T2 t2 vt].
  Proof. intros o h nr; nf_inv_tac h. Qed.
  Lemma ne_cast_R_inv {T u vA vB vt} : ~ ne_nf vA -> ne_nf vB -> NfNe RC Γ T u (nCast vA vB vt) ->
    notReflTop RC Γ u (nCast vA vB vt) ->
    ∑ A2 B2 e2 t2, [× u = tCast A2 B2 e2 t2, T = B2, isHeadType A2, NfTy RC Γ A2 vA, whne B2,
      NfNeRed RC Γ U B2 vB & NfTm RC Γ A2 t2 vt].
  Proof. intros o o' h nr; nf_inv_tac h. Qed.
  Lemma ne_cast_Head_inv {T u vA vB vt} : ~ ne_nf vA -> ~ ne_nf vB -> nf_head_eqb vA vB = false ->
    NfNe RC Γ T u (nCast vA vB vt) -> notReflTop RC Γ u (nCast vA vB vt) ->
    ∑ A2 B2 e2 t2, [× u = tCast A2 B2 e2 t2, T = B2, isHeadType A2, isHeadType B2, head_eqb A2 B2 = false,
      NfTy RC Γ A2 vA, NfTy RC Γ B2 vB & NfTm RC Γ A2 t2 vt].
  Proof. intros o o' e h nr; nf_inv_tac h. Qed.
  Lemma ne_cast_SigW_inv {T u g a b c d vt} : NfNe RC Γ T u (nCast (nSigW g a b) (nSigW g c d) vt) ->
    notReflTop RC Γ u (nCast (nSigW g a b) (nSigW g c d) vt) ->
    ∑ A2 B2 C2 D2 T2 e2 t2, [× u = tCast (tSigW g A2 B2) (tSigW g C2 D2) e2 t2, T = tSigW g C2 D2,
      NfTy RC Γ (tSigW g A2 B2) (nSigW g a b), NfTy RC Γ (tSigW g C2 D2) (nSigW g c d)
      & NfNeRed RC Γ T2 t2 vt].
  Proof.
    intros h nr; inversion h; subst; try ne_out_refute; try nf_refute; try refl_refute; try head_refute.
    all: match goal with hS : NfTy _ _ (tSigW ?gr _ _) (nSigW ?g _ _) |- _ =>
      let e := fresh "e" in let e1 := fresh "e" in let e2 := fresh "e" in let e3 := fresh "e" in
      destruct (nf_ty_sigW_shape hS) as [? [? e]]; injection e; intros e1 e2 e3; subst end.
    all: do 7 eexists; split; lazymatch goal with |- _ = _ => first [reflexivity | eassumption] | |- _ => eassumption end.
  Qed.
  Lemma ne_cast_List_inv {T u a c vt} : NfNe RC Γ T u (nCast (nList a) (nList c) vt) ->
    notReflTop RC Γ u (nCast (nList a) (nList c) vt) ->
    ∑ A2 C2 T2 e2 t2, [× u = tCast (tList A2) (tList C2) e2 t2, T = tList C2,
      NfTy RC Γ (tList A2) (nList a), NfTy RC Γ (tList C2) (nList c) & NfNeRed RC Γ T2 t2 vt].
  Proof. intros h nr; nf_inv_tac h. Qed.
  Lemma ne_cast_Id_inv {T u a vx vy c vu vv vt} :
    NfNe RC Γ T u (nCast (nId a vx vy) (nId c vu vv) vt) ->
    notReflTop RC Γ u (nCast (nId a vx vy) (nId c vu vv) vt) ->
    ∑ A2 x2 y2 C2 u2 v2 T2 e2 t2, [× u = tCast (tId A2 x2 y2) (tId C2 u2 v2) e2 t2, T = tId C2 u2 v2,
      NfTy RC Γ (tId A2 x2 y2) (nId a vx vy), NfTy RC Γ (tId C2 u2 v2) (nId c vu vv)
      & NfNeRed RC Γ T2 t2 vt].
  Proof. intros h nr; nf_inv_tac h. Qed.

  Lemma tmr_pi_inv {u g a b} : NfTmRed RC Γ U u (nProd g a b) ->
    ∑ A2 B2, [× u = tProd g A2 B2, NfTm RC Γ U A2 a & NfTm RC (Γ,, A2) U B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_sig_inv {u g a b} : NfTmRed RC Γ U u (nSig g a b) ->
    ∑ A2 B2, [× u = tSig g A2 B2, NfTm RC Γ U A2 a & NfTm RC (Γ,, A2) U B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_sigW_inv {u g a b} : NfTmRed RC Γ U u (nSigW g a b) ->
    ∑ A2 B2, [× u = tSigW g A2 B2, NfTm RC Γ U A2 a & NfTm RC (Γ,, A2) U B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_nat_inv {u} : NfTmRed RC Γ U u nNat -> u = tNat.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_empty_inv {u} : NfTmRed RC Γ U u nEmpty -> u = tEmpty.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_zero_inv {u} : NfTmRed RC Γ tNat u nZero -> u = tZero.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_succ_inv {u w} : NfTmRed RC Γ tNat u (nSucc w) -> ∑ u1, u = tSucc u1 × NfTm RC Γ tNat u1 w.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_lam_inv {u g A B w} : NfTmRed RC Γ (tProd g A B) u (nLam w) ->
    whnf u × NfTm RC (Γ,, A) B (eta_expand g u) w.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_pair_inv {u g A B va vb} : NfTmRed RC Γ (tSig g A B) u (nPair va vb) ->
    [× whnf u, NfTm RC Γ A (tFst g u) va & NfTm RC Γ B[(tFst g u)..] (tSnd g u) vb].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_id_inv {u a vx vy} : NfTmRed RC Γ U u (nId a vx vy) ->
    ∑ A2 x2 y2, [× u = tId A2 x2 y2, NfTm RC Γ U A2 a, NfTm RC Γ A2 x2 vx & NfTm RC Γ A2 y2 vy].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_refl_inv {u A x y} : NfTmRed RC Γ (tId A x y) u nRefl -> ∑ A2 x2 y2 p2, u = tRefl A2 x2 y2 p2.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_pairW_inv {u g A B va vb} : NfTmRed RC Γ (tSigW g A B) u (nPairW va vb) ->
    ∑ A2 B2 a2 b2, [× u = tPairW g A2 B2 a2 b2, NfTm RC Γ A a2 va & NfTm RC Γ B[a2..] b2 vb].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_list_inv {u a} : NfTmRed RC Γ U u (nList a) -> ∑ A2, u = tList A2 × NfTm RC Γ U A2 a.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_nil_inv {u A} : NfTmRed RC Γ (tList A) u nNil -> ∑ A2, u = tNil A2.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_cons_inv {u A vh vt} : NfTmRed RC Γ (tList A) u (nCons vh vt) ->
    ∑ A2 h2 t2, [× u = tCons A2 h2 t2, NfTm RC Γ A h2 vh & NfTm RC Γ (tList A) t2 vt].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_prfTy_inv {u vp} : NfTmRed RC Γ U u (nPrf vp) -> ∑ Q, u = tPrf Q × NfTm RC Γ tProp Q vp.
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_pall_inv {u a b} : NfTmRed RC Γ tProp u (nPall a b) ->
    ∑ A2 B2, [× u = tPall A2 B2, NfTy RC Γ A2 a & NfTm RC (Γ,, A2) tProp B2 b].
  Proof. intros h; nf_inv_tac h. Qed.
  Lemma tmr_ne_inv {P u v} : ne_nf v -> NfTmRed RC Γ P u v -> ∑ T, NfNe RC Γ T u v.
  Proof. intros o h; nf_inv_tac h. Qed.
  Lemma tmr_prf_inv {P u v} : NfTmRed RC Γ (tPrf P) u v ->
    whnf u × ∑ T w, (whne u -> NfNe RC Γ T u w).
  Proof. intros h; nf_inv_tac h. Qed.
End NfInv.

(** ** Peeling Cast-Refl off the right *)

(** A property of neutrals that holds of every neutral whose top rule is not Cast-Refl, and
    passes from the argument of a Cast-Refl cast to the cast, holds of every neutral. *)
Section Peel.
  Context {RC : context -> term -> term -> Type} {Γ : context}.

  Ltac det_refute :=
    repeat match goal with
    | h1 : NfNeRed _ ?Γ _ ?A _, h2 : NfTy _ ?Γ ?A _ |- _ =>
        pose proof (nf_ty_det (ne_to_ty h1) h2); subst; clear h2
    | h1 : NfTy _ ?Γ ?A ?a, h2 : NfTy _ ?Γ ?A ?b |- _ =>
        tryif constr_eq a b then fail else (pose proof (nf_ty_det h1 h2); subst; clear h2)
    end; contradiction.

  Lemma nf_peel (F : term -> Type) :
    (forall o T v, NfNe RC Γ T o v -> notReflTop RC Γ o v -> F o) ->
    (forall X Y ep o0 x T0 v, whne (tCast X Y ep o0) -> NfTy RC Γ X x -> NfTy RC Γ Y x -> RC Γ X Y ->
      NfNe RC Γ T0 o0 v -> F o0 -> F (tCast X Y ep o0)) ->
    forall o T v, NfNe RC Γ T o v -> F o.
  Proof.
    intros H1 H2 o T v h; pose proof h as h0; revert H1 H2 h0; induction h; intros H1 H2 h0.
    all: try solve [eapply H2; tea; eauto].
    all: eapply H1; [exact h0|]; intros T' (X0&Y0&ep0&o00&x0&T00&[eo eT wo hX hY hrc hoo]).
    all: try discriminate eo.
    all: injection eo; intros; subst; det_refute.
  Qed.
End Peel.

(** ** An executable normaliser *)

(** [nf_fuel k Γ A t] computes the normal form of [t] at [A] with fuel [k], for the relation
    with trivial Cast-Refl evidence [rcU].  It is sound ([nf_fuel_sound]) and complete
    ([nf_fuel_complete]) for that relation; [EtaLong] shows that on well-typed input it computes
    the normal form of the declarative relation. *)

(** Decidable head types. *)
Local Open Scope bool_scope.

Definition isHeadb (t : term) : bool :=
  match t with
  | tSort _ | tProd _ _ _ | tNat | tEmpty | tSig _ _ _ | tId _ _ _ | tSigW _ _ _ | tList _
  | tProp | tPrf _ => true
  | _ => false
  end.

Lemma isHeadb_sound {t} : isHeadb t = true -> isHeadType t.
Proof. destruct t; cbn; intros h; try discriminate; constructor. Qed.

Lemma isHeadb_complete {t} : isHeadType t -> isHeadb t = true.
Proof. destruct 1; reflexivity. Qed.


(** Decidable neutrals and weak-head normal forms. *)
Fixpoint whneb (t : term) : bool :=
  match t with
  | tRel _ | tPAbsurd _ _ => true
  | tApp _ n _ | tNatElim _ _ _ _ _ n | tEmptyElim _ n | tFst _ n | tSnd _ n
  | tIdElim _ _ _ _ _ n | tProdRec _ _ _ n _ | tListElim _ _ _ _ _ _ _ n => whneb n
  | tEq A a b =>
      whneb A ||
      match A with
      | tNat => whneb a || match a with tZero | tSucc _ => whneb b | _ => false end
      | tList _ => whneb a || match a with tNil _ | tCons _ _ _ => whneb b | _ => false end
      | tSigW _ _ _ => whneb a || match a with tPairW _ _ _ _ _ => whneb b | _ => false end
      | _ => false
      end
  | tEqTy A B => whneb A || (isHeadb A && whneb B)
  | tCast A B e t =>
      (whneb A && (isHeadb B || whneb B) && whneb t) ||
      (isHeadb A && whneb B) ||
      (isHeadb A && isHeadb B && negb (head_eqb A B)) ||
      match A, B with
      | tSigW g _ _, tSigW g' _ _ => Nat.eqb g g' && whneb t
      | tList _, tList _ => whneb t
      | tId _ _ _, tId _ _ _ => whneb t
      | _, _ => false
      end
  | _ => false
  end.

Definition whnfb (t : term) : bool :=
  match t with
  | tRel _ | tPAbsurd _ _ | tApp _ _ _ | tNatElim _ _ _ _ _ _ | tEmptyElim _ _ | tFst _ _
  | tSnd _ _ | tIdElim _ _ _ _ _ _ | tProdRec _ _ _ _ _ | tListElim _ _ _ _ _ _ _ _
  | tEq _ _ _ | tEqTy _ _ | tCast _ _ _ _ => whneb t
  | _ => true
  end.

Lemma orb_true_sum {a b : bool} : orb a b = true -> (a = true) + (b = true).
Proof. destruct a; [now left|now right]. Qed.
Lemma andb_true_prod {a b : bool} : andb a b = true -> (a = true) × (b = true).
Proof. destruct a, b; cbn; try discriminate; now split. Qed.
Lemma negb_true_false {a : bool} : negb a = true -> a = false.
Proof. destruct a; cbn; congruence. Qed.

Ltac bool_dest :=
  repeat match goal with
  | h : orb _ _ = true |- _ => apply orb_true_sum in h; destruct h as [h|h]
  | h : andb _ _ = true |- _ => apply andb_true_prod in h; destruct h as [? h]
  | h : negb _ = true |- _ => apply negb_true_false in h
  | h : isHeadb _ = true |- _ => apply isHeadb_sound in h
  | h : whneb _ = true, ih : whneb _ = true -> whne _ |- _ => apply ih in h
  | h : (match ?x with _ => _ end) = true |- _ => destruct x; try discriminate h
  end.

Lemma whneb_sound t : whneb t = true -> whne t.
Proof.
  induction t; cbn; intros h; try discriminate; try solve [constructor; auto].
  all: bool_dest.
  all: try solve [now constructor].
  all: try solve [now eapply whne_tCastLH | now eapply whne_tCastLN].
Qed.

Lemma head_whneb {A} : isHeadType A -> whneb A = false.
Proof. destruct 1; reflexivity. Qed.

Lemma whneb_complete {t} : whne t -> whneb t = true.
Proof.
  induction 1; cbn [whneb];
  repeat match goal with
    | h : whneb ?x = true |- context [whneb ?x] => rewrite h
    | h : isHeadType ?x |- context [isHeadb ?x] => rewrite (isHeadb_complete h)
    | h : isHeadType ?x |- context [whneb ?x] => rewrite (head_whneb h)
    | h : head_eqb ?x ?y = false |- context [head_eqb ?x ?y] => rewrite h
    | h : Nat.eqb ?x ?y = true |- context [Nat.eqb ?x ?y] => rewrite h
  end; cbn; rewrite ?Bool.orb_true_r; try reflexivity.
Qed.

Lemma whnfb_sound t : whnfb t = true -> whnf t.
Proof. destruct t; intros h; try solve [constructor]; constructor; now apply whneb_sound. Qed.

Lemma whnfb_complete {t} : whnf t -> whnfb t = true.
Proof.
  intros w; destruct w; try reflexivity.
  match goal with h : whne _ |- _ => pose proof (whneb_complete h); destruct h end; cbn in *; assumption.
Qed.

(** One step of weak-head reduction. *)

Fixpoint wh_step (t : term) : option term :=
  match t with
  | tApp g f a =>
      match f with
      | tLambda _ _ b => Some b[a..]
      | _ => option_map (fun f' => tApp g f' a) (wh_step f)
      end
  | tNatElim gp gq P hz hs n =>
      match n with
      | tZero => Some hz
      | tSucc n' => Some (tApp gq (tApp gp hs n') (tNatElim gp gq P hz hs n'))
      | _ => option_map (tNatElim gp gq P hz hs) (wh_step n)
      end
  | tEmptyElim P e => option_map (tEmptyElim P) (wh_step e)
  | tFst g p =>
      match p with
      | tPair _ _ _ a _ => Some a
      | _ => option_map (tFst g) (wh_step p)
      end
  | tSnd g p =>
      match p with
      | tPair _ _ _ _ b => Some b
      | _ => option_map (tSnd g) (wh_step p)
      end
  | tIdElim A x P hr y e =>
      match e with
      | tRefl A' x' y' p => Some (idElimFord A x P hr y A' x' y' p)
      | _ => option_map (tIdElim A x P hr y) (wh_step e)
      end
  | tProdRec r g C p u =>
      match p with
      | tPairW _ _ _ a b => Some u[b .: a..]
      | _ => option_map (fun p' => tProdRec r g C p' u) (wh_step p)
      end
  | tListElim gp gq gr A P hn hc l =>
      match l with
      | tNil _ => Some hn
      | tCons _ x xs => Some (tApp gr (tApp gq (tApp gp hc x) xs) (tListElim gp gq gr A P hn hc xs))
      | _ => option_map (tListElim gp gq gr A P hn hc) (wh_step l)
      end
  | tEq A a b =>
      match A with
      | tSort _ => Some (tEqTy a b)
      | tProp => Some (pIff a b)
      | tPrf _ => Some pTrue
      | tEmpty => Some pTrue
      | tId _ _ _ => Some pTrue
      | tProd g A0 B0 => Some (eqPi g A0 B0 a b)
      | tSig g A0 B0 => Some (eqSigLike A0 B0 (tFst g a) (tSnd g a) (tFst g b) (tSnd g b))
      | tNat =>
          match a with
          | tZero =>
              match b with
              | tZero => Some pTrue
              | tSucc _ => Some pFalse
              | _ => option_map (tEq tNat tZero) (wh_step b)
              end
          | tSucc m =>
              match b with
              | tZero => Some pFalse
              | tSucc n => Some (tEq tNat m n)
              | _ => option_map (tEq tNat (tSucc m)) (wh_step b)
              end
          | _ => option_map (fun a' => tEq tNat a' b) (wh_step a)
          end
      | tList A0 =>
          match a with
          | tNil A1 =>
              match b with
              | tNil _ => Some pTrue
              | tCons _ _ _ => Some pFalse
              | _ => option_map (tEq (tList A0) (tNil A1)) (wh_step b)
              end
          | tCons A1 h tl =>
              match b with
              | tNil _ => Some pFalse
              | tCons _ h' tl' => Some (pAnd (tEq A0 h h') (tEq (tList A0) tl tl'))
              | _ => option_map (tEq (tList A0) (tCons A1 h tl)) (wh_step b)
              end
          | _ => option_map (fun a' => tEq (tList A0) a' b) (wh_step a)
          end
      | tSigW g A0 B0 =>
          match a with
          | tPairW g1 A1 B1 a1 a2 =>
              match b with
              | tPairW _ _ _ b1 b2 => Some (eqSigLike A0 B0 a1 a2 b1 b2)
              | _ => option_map (tEq (tSigW g A0 B0) (tPairW g1 A1 B1 a1 a2)) (wh_step b)
              end
          | _ => option_map (fun a' => tEq (tSigW g A0 B0) a' b) (wh_step a)
          end
      | _ => option_map (fun A' => tEq A' a b) (wh_step A)
      end
  | tEqTy A B =>
      if isHeadb A then
        (if isHeadb B then Some (eqTyRed A B) else option_map (tEqTy A) (wh_step B))
      else option_map (fun A' => tEqTy A' B) (wh_step A)
  | tCast A B e t =>
      if isHeadb A then
        if isHeadb B then
          match A, B with
          | tSort _, tSort _ | tNat, tNat | tEmpty, tEmpty | tProp, tProp => Some t
          | tPrf P, tPrf Q => Some (tPapp (pFst (pImp P Q) (pImp Q P) e) t)
          | tProd g A0 B0, tProd g' A1 B1 =>
              if grade_eq_dec g g' then Some (castPi g A0 B0 A1 B1 e t) else None
          | tSig g A0 B0, tSig g' A1 B1 =>
              if grade_eq_dec g g' then Some (castSig g A0 B0 A1 B1 e t) else None
          | tSigW g A0 B0, tSigW g' A1 B1 =>
              if grade_eq_dec g g' then
                match t with
                | tPairW _ _ _ a b => Some (castSigW g A0 B0 A1 B1 e a b)
                | _ => option_map (tCast A B e) (wh_step t)
                end
              else None
          | tList A0, tList A1 =>
              match t with
              | tNil _ => Some (tNil A1)
              | tCons _ h tl => Some (tCons A1 (tCast A0 A1 e h) (tCast (tList A0) (tList A1) e tl))
              | _ => option_map (tCast A B e) (wh_step t)
              end
          | tId A0 x y, tId A1 x' y' =>
              match t with
              | tRefl _ _ _ p => Some (tRefl A1 x' y' (castIdProof A0 x y A1 x' y' e p))
              | _ => option_map (tCast A B e) (wh_step t)
              end
          | _, _ => None
          end
        else option_map (fun B' => tCast A B' e t) (wh_step B)
      else
        match wh_step A with
        | Some A' => Some (tCast A' B e t)
        | None =>
            if whneb A then
              if isHeadb B then option_map (tCast A B e) (wh_step t)
              else
                match wh_step B with
                | Some B' => Some (tCast A B' e t)
                | None => if whneb B then option_map (tCast A B e) (wh_step t) else None
                end
            else None
        end
  | _ => None
  end.

Lemma wh_step_sound t : forall u, wh_step t = Some u -> [t ⤳ u].
Proof.
  induction t; intros u h; cbn [wh_step] in h; try discriminate.
  all: repeat (cbv beta iota zeta in h; match type of h with
    | (match ?x with _ => _ end) = _ =>
        let E := fresh "E" in destruct x eqn:E; try discriminate h
    | option_map _ ?o = Some _ =>
        let E := fresh "E" in destruct o as [?|] eqn:E; cbn in h; [|discriminate h]
    | Some _ = Some _ => injection h as <-
    end).
  all: repeat match goal with
    | E : isHeadb _ = true |- _ => apply isHeadb_sound in E
    | E : whneb _ = true |- _ => apply whneb_sound in E
    | E : wh_step ?t = Some _, ih : forall u, wh_step ?t = Some u -> _ |- _ => apply ih in E
    end; subst.
  all: try solve [now econstructor].
Qed.

Lemma wh_step_whnf {t} : whnf t -> wh_step t = None.
Proof.
  intros w; destruct (wh_step t) eqn:E; [|reflexivity].
  exfalso; eapply whnf_nored; [exact w|]; now eapply wh_step_sound.
Qed.

Lemma whne_isHeadb {t} : whne t -> isHeadb t = false.
Proof.
  intros w; destruct (isHeadb t) eqn:E; [|reflexivity].
  exfalso; eapply isHeadType_whne; [|exact w]; now apply isHeadb_sound.
Qed.

Lemma red_isHeadb {t u} : [t ⤳ u] -> isHeadb t = false.
Proof.
  intros r; destruct (isHeadb t) eqn:E; [|reflexivity].
  exfalso; eapply isHeadType_nored; [|exact r]; now apply isHeadb_sound.
Qed.

Lemma red_whneb {t u} : [t ⤳ u] -> whneb t = false.
Proof.
  intros r; destruct (whneb t) eqn:E; [|reflexivity].
  exfalso; eapply whnf_nored; [|exact r]; constructor; now apply whneb_sound.
Qed.

Lemma wh_step_complete {t u} : [t ⤳ u] -> wh_step t = Some u.
Proof.
  induction 1; cbn [wh_step].
  all: repeat match goal with
    | h : isHeadType ?x |- context [isHeadb ?x] => rewrite (isHeadb_complete h)
    | h : whne ?x |- context [whneb ?x] => rewrite (whneb_complete h)
    | h : whne ?x |- context [wh_step ?x] => rewrite (wh_step_whnf (whnf_whne h))
    | h : whne ?x |- context [isHeadb ?x] => rewrite (whne_isHeadb h)
    | h : [?x ⤳ _] |- context [isHeadb ?x] => rewrite (red_isHeadb h)
    | h : [?x ⤳ _] |- context [whneb ?x] => rewrite (red_whneb h)
    | ih : wh_step ?x = Some _ |- context [wh_step ?x] => rewrite ih
    end.
  all: cbn; try (destruct grade_eq_dec; [|congruence]); try reflexivity.
  all: match goal with H : [?x ⤳ _] |- _ =>
    destruct x; try reflexivity; exfalso; refine (whnf_nored _ _ _ H); now constructor end.
Qed.

(** Weak-head evaluation with fuel. *)
Fixpoint whr (k : nat) (t : term) : option term :=
  match k with
  | 0 => None
  | S k =>
      if whnfb t then Some t else
      match wh_step t with
      | Some u => whr k u
      | None => None
      end
  end.

Lemma whr_sound k : forall t u, whr k t = Some u -> [t ⤳* u] × whnf u.
Proof.
  induction k; intros t u; cbn; [discriminate|].
  destruct (whnfb t) eqn:E.
  - intros [=<-]; split; [reflexivity|now apply whnfb_sound].
  - destruct (wh_step t) eqn:E'; [|discriminate].
    intros h; destruct (IHk _ _ h) as [r w]; split; [|exact w].
    econstructor; [now eapply wh_step_sound|exact r].
Qed.

Lemma whr_complete {t u} : [t ⤳* u] -> whnf u -> ∑ k, forall k', k <= k' -> whr k' t = Some u.
Proof.
  induction 1 as [t|t t' u s r IH]; intros w.
  - exists 1; intros [|k'] hk; [lia|cbn]; now rewrite (whnfb_complete w).
  - destruct (IH w) as [k hk]; exists (S k); intros [|k'] hk'; [lia|cbn].
    destruct (whnfb t) eqn:E.
    + exfalso; eapply whnf_nored; [now apply whnfb_sound|exact s].
    + rewrite (wh_step_complete s); apply hk; lia.
Qed.

(** Context lookup. *)
Fixpoint ctx_nth (Γ : context) (n : nat) : option term :=
  match Γ, n with
  | cons d _, 0 => Some d⟨↑⟩
  | cons _ Γ, S n => option_map (ren_term shift) (ctx_nth Γ n)
  | nil, _ => None
  end.

Lemma ctx_nth_sound Γ : forall n d, ctx_nth Γ n = Some d -> in_ctx Γ n d.
Proof.
  induction Γ as [|d0 Γ IH]; intros [|n] d; cbn; try discriminate.
  - intros [=<-]; constructor.
  - destruct (ctx_nth Γ n) eqn:E; cbn; [|discriminate].
    intros [=<-]; constructor; now apply IH.
Qed.

Lemma ctx_nth_complete {Γ n d} : in_ctx Γ n d -> ctx_nth Γ n = Some d.
Proof. induction 1; cbn; [reflexivity|now rewrite IHin_ctx]. Qed.

Local Notation "'olet' x ':=' c 'in' f" := (match c with Some x => f | None => None end)
  (at level 200, x pattern, c at level 100, f at level 200).

(** The normaliser, following the six relations (with trivial Cast-Refl evidence). *)
Fixpoint nfr_ty (k : nat) (Γ : context) (A : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k => olet A' := whr k A in nfr_tyr k Γ A'
  end
with nfr_tyr (k : nat) (Γ : context) (A : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k =>
    match A with
    | tProd g A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_ty k (Γ,,A0) B0 in Some (nProd g a b)
    | tSort _ => Some nU
    | tNat => Some nNat
    | tEmpty => Some nEmpty
    | tSig g A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_ty k (Γ,,A0) B0 in Some (nSig g a b)
    | tId A0 x y =>
        olet a := nfr_ty k Γ A0 in olet vx := nfr_tm k Γ A0 x in olet vy := nfr_tm k Γ A0 y in
        Some (nId a vx vy)
    | tSigW g A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_ty k (Γ,,A0) B0 in Some (nSigW g a b)
    | tList A0 => olet a := nfr_ty k Γ A0 in Some (nList a)
    | tProp => Some nProp
    | tPrf P => olet v := nfr_tm k Γ tProp P in Some (nPrf v)
    | _ => olet (T, v) := nfr_ne k Γ A in Some v
    end
  end
with nfr_ne (k : nat) (Γ : context) (m : term) {struct k} : option (term × nf) :=
  match k with
  | 0 => None
  | S k =>
    match m with
    | tRel n => olet T := ctx_nth Γ n in Some (T, nRel n)
    | tApp g f t =>
        olet (T, vf) := nfr_ner k Γ f in
        match T with
        | tProd g' A0 B0 =>
            if grade_eq_dec g g' then olet vt := nfr_tm k Γ A0 t in Some (B0[t..], nApp g vf vt)
            else None
        | _ => None
        end
    | tNatElim gp gq P hz hs n =>
        olet (T, vn) := nfr_ner k Γ n in
        match T with
        | tNat =>
            olet vP := nfr_ty k (Γ,,tNat) P in olet vz := nfr_tm k Γ P[tZero..] hz in
            olet vs := nfr_tm k Γ (elimSuccHypTy gp gq P) hs in
            Some (P[n..], nNatElim gp gq vP vz vs vn)
        | _ => None
        end
    | tEmptyElim P e =>
        olet (T, ve) := nfr_ner k Γ e in
        match T with
        | tEmpty => olet vP := nfr_ty k (Γ,,tEmpty) P in Some (P[e..], nEmptyElim vP ve)
        | _ => None
        end
    | tFst g p =>
        olet (T, vp) := nfr_ner k Γ p in
        match T with
        | tSig g' A0 _ => if grade_eq_dec g g' then Some (A0, nFst g vp) else None
        | _ => None
        end
    | tSnd g p =>
        olet (T, vp) := nfr_ner k Γ p in
        match T with
        | tSig g' _ B0 => if grade_eq_dec g g' then Some (B0[(tFst g p)..], nSnd g vp) else None
        | _ => None
        end
    | tIdElim A0 x P hr y e =>
        olet (T, ve) := nfr_ner k Γ e in
        match T with
        | tId _ _ _ =>
            olet vP := nfr_ty k (Γ,, A0,, tId A0⟨@wk1 Γ A0⟩ x⟨@wk1 Γ A0⟩ (tRel 0)) P in
            olet vr := nfr_tm k Γ P[(reflAt A0 x) .: x..] hr in
            Some (P[e .: y..], nIdElim vP vr ve)
        | _ => None
        end
    | tProdRec r g C n u =>
        olet (T, vn) := nfr_ner k Γ n in
        match T with
        | tSigW g' A0 B0 =>
            if grade_eq_dec g g' then
              olet vC := nfr_ty k (Γ,, tSigW g A0 B0) C in
              olet vu := nfr_tm k (Γ,, A0,, B0) (prodRecMotive g A0 B0 C) u in
              Some (C[n..], nProdRec r g vC vn vu)
            else None
        | _ => None
        end
    | tListElim gp gq gr A0 P hn hc n =>
        olet (T, vn) := nfr_ner k Γ n in
        match T with
        | tList _ =>
            olet vP := nfr_ty k (Γ,, tList A0) P in olet vhn := nfr_tm k Γ P[(tNil A0)..] hn in
            olet vhc := nfr_tm k Γ (elimConsHypTy gp gq gr A0 P) hc in
            Some (P[n..], nListElim gp gq gr vP vhn vhc vn)
        | _ => None
        end
    | tPAbsurd A0 _ => olet vA := nfr_ty k Γ A0 in Some (A0, nPAbsurd vA)
    | tEq A a b =>
        match A with
        | tNat =>
            match a with
            | tZero =>
                olet (T, vb) := nfr_ner k Γ b in
                match T with tNat => Some (tProp, nEq nNat nZero vb) | _ => None end
            | tSucc m =>
                olet vm := nfr_tm k Γ tNat m in olet (T, vb) := nfr_ner k Γ b in
                match T with tNat => Some (tProp, nEq nNat (nSucc vm) vb) | _ => None end
            | _ =>
                olet (T, va) := nfr_ner k Γ a in
                match T with
                | tNat => olet vb := nfr_tm k Γ tNat b in Some (tProp, nEq nNat va vb)
                | _ => None
                end
            end
        | tList A0 =>
            olet vA := nfr_ty k Γ A0 in
            match a with
            | tNil _ =>
                olet (T, vb) := nfr_ner k Γ b in
                match T with tList _ => Some (tProp, nEq (nList vA) nNil vb) | _ => None end
            | tCons _ h tl =>
                olet vh := nfr_tm k Γ A0 h in olet vt := nfr_tm k Γ (tList A0) tl in
                olet (T, vb) := nfr_ner k Γ b in
                match T with tList _ => Some (tProp, nEq (nList vA) (nCons vh vt) vb) | _ => None end
            | _ =>
                olet (T, va) := nfr_ner k Γ a in
                match T with
                | tList _ => olet vb := nfr_tm k Γ (tList A0) b in Some (tProp, nEq (nList vA) va vb)
                | _ => None
                end
            end
        | tSigW g A0 B0 =>
            olet vA := nfr_ty k Γ A0 in olet vB := nfr_ty k (Γ,,A0) B0 in
            match a with
            | tPairW _ _ _ a1 a2 =>
                olet va1 := nfr_tm k Γ A0 a1 in olet va2 := nfr_tm k Γ B0[a1..] a2 in
                olet (T, vb) := nfr_ner k Γ b in Some (tProp, nEq (nSigW g vA vB) (nPairW va1 va2) vb)
            | _ =>
                olet (T, va) := nfr_ner k Γ a in olet vb := nfr_tm k Γ (tSigW g A0 B0) b in
                Some (tProp, nEq (nSigW g vA vB) va vb)
            end
        | _ =>
            olet (T, vA) := nfr_ner k Γ A in
            match T with
            | tSort _ => olet va := nfr_tm k Γ A a in olet vb := nfr_tm k Γ A b in Some (tProp, nEq vA va vb)
            | _ => None
            end
        end
    | tEqTy A B =>
        if isHeadb A then
          olet vA := nfr_ty k Γ A in olet (T, vB) := nfr_ner k Γ B in
          match T with tSort _ => Some (tProp, nEqTy vA vB) | _ => None end
        else
          olet (T, vA) := nfr_ner k Γ A in
          match T with tSort _ => olet vB := nfr_ty k Γ B in Some (tProp, nEqTy vA vB) | _ => None end
    | tCast A B e t =>
        if whneb (tCast A B e t) then
          olet a := nfr_ty k Γ A in olet b := nfr_ty k Γ B in
          if nf_eq_dec a b then
            (** Cast-Refl *)
            olet (_, v) := nfr_ne k Γ t in Some (B, v)
          else if whneb A then
            olet (T, vA) := nfr_ner k Γ A in
            match T with
            | tSort _ => olet (_, vt) := nfr_ner k Γ t in Some (B, nCast vA b vt)
            | _ => None
            end
          else if isHeadb A then
            if whneb B then
              olet (T, vB) := nfr_ner k Γ B in
              match T with
              | tSort _ => olet vt := nfr_tm k Γ A t in Some (B, nCast a vB vt)
              | _ => None
              end
            else if isHeadb B then
              if head_eqb A B then
                match A, B with
                | tSigW g _ _, tSigW g' _ _ =>
                    if grade_eq_dec g g' then olet (_, vt) := nfr_ner k Γ t in Some (B, nCast a b vt)
                    else None
                | tList _, tList _ | tId _ _ _, tId _ _ _ =>
                    olet (_, vt) := nfr_ner k Γ t in Some (B, nCast a b vt)
                | _, _ => None
                end
              else olet vt := nfr_tm k Γ A t in Some (B, nCast a b vt)
            else None
          else None
        else None
    | _ => None
    end
  end
with nfr_ner (k : nat) (Γ : context) (m : term) {struct k} : option (term × nf) :=
  match k with
  | 0 => None
  | S k => olet (T, v) := nfr_ne k Γ m in olet T' := whr k T in Some (T', v)
  end
with nfr_tm (k : nat) (Γ : context) (A t : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k => olet A' := whr k A in olet t' := whr k t in nfr_tmr k Γ A' t'
  end
with nfr_tmr (k : nat) (Γ : context) (A t : term) {struct k} : option nf :=
  match k with
  | 0 => None
  | S k =>
    let ne := olet (T, v) := nfr_ne k Γ t in Some v in
    match A with
    | tSort _ =>
        match t with
        | tProd g A0 B0 => olet a := nfr_tm k Γ U A0 in olet b := nfr_tm k (Γ,,A0) U B0 in Some (nProd g a b)
        | tNat => Some nNat
        | tEmpty => Some nEmpty
        | tSig g A0 B0 => olet a := nfr_tm k Γ U A0 in olet b := nfr_tm k (Γ,,A0) U B0 in Some (nSig g a b)
        | tId A0 x y =>
            olet a := nfr_tm k Γ U A0 in olet vx := nfr_tm k Γ A0 x in olet vy := nfr_tm k Γ A0 y in
            Some (nId a vx vy)
        | tSigW g A0 B0 => olet a := nfr_tm k Γ U A0 in olet b := nfr_tm k (Γ,,A0) U B0 in Some (nSigW g a b)
        | tList A0 => olet a := nfr_tm k Γ U A0 in Some (nList a)
        | tPrf P => olet v := nfr_tm k Γ tProp P in Some (nPrf v)
        | _ => ne
        end
    | tNat =>
        match t with
        | tZero => Some nZero
        | tSucc u => olet v := nfr_tm k Γ tNat u in Some (nSucc v)
        | _ => ne
        end
    | tEmpty => ne
    | tProd g A0 B0 => olet v := nfr_tm k (Γ,,A0) B0 (tApp g t⟨↑⟩ (tRel 0)) in Some (nLam v)
    | tSig g A0 B0 =>
        olet va := nfr_tm k Γ A0 (tFst g t) in olet vb := nfr_tm k Γ B0[(tFst g t)..] (tSnd g t) in
        Some (nPair va vb)
    | tId _ _ _ =>
        match t with
        | tRefl _ _ _ _ => Some nRefl
        | _ => ne
        end
    | tSigW g A0 B0 =>
        match t with
        | tPairW g' _ _ a b =>
            if grade_eq_dec g g' then
              olet va := nfr_tm k Γ A0 a in olet vb := nfr_tm k Γ B0[a..] b in Some (nPairW va vb)
            else None
        | _ => ne
        end
    | tList A0 =>
        match t with
        | tNil _ => Some nNil
        | tCons _ hd tl => olet vh := nfr_tm k Γ A0 hd in olet vt := nfr_tm k Γ (tList A0) tl in Some (nCons vh vt)
        | _ => ne
        end
    | tProp =>
        match t with
        | tPall A0 B0 => olet a := nfr_ty k Γ A0 in olet b := nfr_tm k (Γ,,A0) tProp B0 in Some (nPall a b)
        | _ => ne
        end
    | tPrf _ => if whneb t then olet (T, v) := nfr_ne k Γ t in Some nProof else Some nProof
    | _ => if whneb A then ne else None
    end
  end.

Definition nf_fuel := nfr_tm.
Definition nf_ty_fuel := nfr_ty.

(** *** Soundness of the normaliser (with trivial Cast-Refl evidence) *)

Ltac nfr_dest h :=
  repeat (cbv beta iota zeta in h; match type of h with
  | (match ?c with _ => _ end) = Some _ =>
      tryif is_var c then destruct c else (let E := fresh "E" in destruct c eqn:E);
      try discriminate h
  | (if ?c then _ else _) = Some _ =>
      let E := fresh "E" in destruct c eqn:E; try discriminate h
  | Some _ = Some _ => injection h; clear h; intros; subst
  end).

Lemma nf_ner_whne {RC Γ T m v} : NfNeRed RC Γ T m v -> whne m.
Proof. intros h; exact (fst (nf_ner_wh h)). Qed.

Ltac nfr_close Hty Htyr Hne Hner Htm Htmr :=
  repeat match goal with
  | E : whr _ _ = Some _ |- _ => apply whr_sound in E as [? ?]
  | E : ctx_nth _ _ = Some _ |- _ => apply ctx_nth_sound in E
  | E : whneb _ = true |- _ => apply whneb_sound in E
  | E : isHeadb _ = true |- _ => apply isHeadb_sound in E
  | E : nfr_ty _ _ _ = Some _ |- _ => apply Hty in E
  | E : nfr_tyr _ _ _ = Some _ |- _ => apply Htyr in E
  | E : nfr_ne _ _ _ = Some _ |- _ => apply Hne in E
  | E : nfr_ner _ _ _ = Some _ |- _ => apply Hner in E
  | E : nfr_tm _ _ _ _ = Some _ |- _ => apply Htm in E
  | E : nfr_tmr _ _ _ ?t = Some _, w : whnf ?t |- _ => apply (Htmr _ _ _ _ w) in E
  | s : sort |- _ => destruct s
  end; subst.

Ltac nf_det_subst :=
  repeat match goal with
  | h1 : NfTy rcU ?Γ ?A ?a, h2 : NfNeRed rcU ?Γ _ ?A ?b |- _ =>
      tryif constr_eq a b then fail else (pose proof (nf_ty_det h1 (ne_to_ty h2)); subst)
  end.

Ltac pos_tac := first [constructor; assumption | constructor].

Lemma nfr_sound k :
  (forall Γ A v, nfr_ty k Γ A = Some v -> NfTy rcU Γ A v) ×
  (forall Γ A v, nfr_tyr k Γ A = Some v -> NfTyRed rcU Γ A v) ×
  (forall Γ m T v, nfr_ne k Γ m = Some (T, v) -> NfNe rcU Γ T m v) ×
  (forall Γ m T v, nfr_ner k Γ m = Some (T, v) -> NfNeRed rcU Γ T m v) ×
  (forall Γ A t v, nfr_tm k Γ A t = Some v -> NfTm rcU Γ A t v) ×
  (forall Γ A t v, whnf t -> nfr_tmr k Γ A t = Some v -> NfTmRed rcU Γ A t v).
Proof.
  induction k as [|k (Hty&Htyr&Hne&Hner&Htm&Htmr)].
  1: repeat split; intros; discriminate.
  repeat split.
  - intros Γ A v h; cbn [nfr_ty] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    econstructor; eassumption.
  - intros Γ A v h; cbn [nfr_tyr] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    all: first [solve [econstructor; eassumption]
      | eapply nfTyNeu; [eapply nf_ne_whne; eassumption|eassumption]].
  - intros Γ m T v h; cbn [nfr_ne] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    all: try solve [econstructor; eassumption].
    all: nf_det_subst.
    all: first
      [ solve [eapply nfNeEq; [eapply nf_ner_whne; eassumption|eassumption..]]
      | solve [eapply nfNeEqTyL; [eapply nf_ner_whne; eassumption|eassumption..]]
      | solve [eapply nfNeEqTyR; [eassumption|eassumption|eapply nf_ner_whne; eassumption|eassumption]]
      | solve [eapply nfNeCastRefl; [eassumption|eassumption|eassumption|exact tt|eassumption]]
      | solve [eapply nfNeCastL; eassumption]
      | solve [eapply nfNeCastR; [eassumption|eassumption|eapply nf_ner_whne; eassumption|eassumption..]]
      ].
  - intros Γ m T v h; cbn [nfr_ner] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    econstructor; eassumption.
  - intros Γ A t v h; cbn [nfr_tm] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    econstructor; eassumption.
  - intros Γ A t v w h; cbn [nfr_tmr] in h; nfr_dest h; nfr_close Hty Htyr Hne Hner Htm Htmr.
    all: first
      [ solve [eapply nfTmPrf; [exact w|intros; eassumption]]
      | solve [eapply (nfTmPrf (T := U) (v := nU)); [exact w|];
          intros hn; apply whneb_complete in hn; congruence]
      | solve [econstructor; eassumption]
      | solve [eapply nfTmNeu; [eassumption|pos_tac]] ].
Qed.

Theorem nf_fuel_sound {k Γ A t v} : nf_fuel k Γ A t = Some v -> NfTm rcU Γ A t v.
Proof. apply nfr_sound. Qed.

Theorem nf_ty_fuel_sound {k Γ A v} : nf_ty_fuel k Γ A = Some v -> NfTy rcU Γ A v.
Proof. apply nfr_sound. Qed.


(** *** Completeness of the normaliser *)

Definition Fueled (P : nat -> Type) : Type := ∑ k, forall k', k <= k' -> P k'.

Lemma fuel_and {P Q} : Fueled P -> Fueled Q -> Fueled (fun k => P k × Q k).
Proof.
  intros [kp hp] [kq hq]; exists (max kp kq); intros k' hk; split; [apply hp|apply hq]; lia.
Qed.

Lemma fuel_S {P R : nat -> Type} : Fueled P -> (forall k, P k -> R (S k)) -> Fueled R.
Proof. intros [kp hp] h; exists (S kp); intros [|k'] hk; [lia|]; apply h, hp; lia. Qed.

Lemma fuel_one {R : nat -> Type} : (forall k, R (S k)) -> Fueled R.
Proof. intros h; exists 1; intros [|k'] hk; [lia|]; apply h. Qed.

Lemma nfr_ner_ne k Γ m T v : nfr_ner (S k) Γ m = Some (T, v) -> ∑ T0, nfr_ne k Γ m = Some (T0, v).
Proof.
  cbn [nfr_ner]; destruct (nfr_ne k Γ m) as [[T0 v0]|]; [|discriminate].
  destruct (whr k T0); [|discriminate]; intros [= <- <-]; eauto.
Qed.

Lemma nfr_ty_ne k Γ A T v : whne A -> nfr_ne k Γ A = Some (T, v) -> nfr_ty (S (S k)) Γ A = Some v.
Proof.
  intros wA h; cbn [nfr_ty whr]; rewrite (whnfb_complete (whnf_whne wA)).
  destruct wA; cbn [nfr_tyr]; rewrite h; reflexivity.
Qed.

Lemma fuel_ty_of_ner {Γ A T v} : whne A -> Fueled (fun k => nfr_ner k Γ A = Some (T, v)) ->
  Fueled (fun k => nfr_ty k Γ A = Some v).
Proof.
  intros wA [K hK]; exists (S (S K)); intros k' hk'; destruct k' as [|[|k]]; [lia|lia|].
  destruct (nfr_ner_ne k Γ A T v (hK (S k) ltac:(lia))) as [T0 h0].
  eapply nfr_ty_ne; eassumption.
Qed.

Ltac fuel_rw :=
  repeat (first
    [ match goal with h : ?x = Some _ |- context [?x] => rewrite h end
    | match goal with h : ?x = true |- context [?x] => rewrite h end
    | match goal with h : ?x = false |- context [?x] => rewrite h end
    | match goal with |- context [grade_eq_dec ?g ?g] =>
        destruct (grade_eq_dec g g); [|congruence] end
    | match goal with |- context [nf_eq_dec ?a ?a] => destruct (nf_eq_dec a a); [|congruence] end
    | match goal with h : ?a <> ?b |- context [nf_eq_dec ?a ?b] =>
        destruct (nf_eq_dec a b); [contradiction|] end
    | rewrite Nat.eqb_refl
    | progress cbv beta iota zeta
    | progress cbn [isHeadb whneb head_eqb] ]).

Ltac fuel_red :=
  repeat match goal with
  | r : [?A ⤳* ?A'], h : NfTyRed _ _ ?A' _ |- _ =>
      assert (Fueled (fun k => whr k A = Some A')) by exact (whr_complete r (isType_whnf _ (nf_tyr_wh h)));
      clear r
  | r : [?A ⤳* ?A'], h : NfTmRed _ _ ?A' _ _ |- _ =>
      assert (Fueled (fun k => whr k A = Some A'))
        by exact (whr_complete r (isType_whnf _ (fst (nf_tmr_wh h))));
      clear r
  | r : [?t ⤳* ?t'], h : NfTmRed _ _ _ ?t' _ |- _ =>
      assert (Fueled (fun k => whr k t = Some t')) by exact (whr_complete r (snd (nf_tmr_wh h)));
      clear r
  | r : [?t ⤳* ?t'], w : whnf ?t' |- _ =>
      assert (Fueled (fun k => whr k t = Some t')) by exact (whr_complete r w); clear r
  end.

Ltac fuel_pre :=
  repeat match goal with
  | h : NfNeRed _ _ _ ?x _ |- _ =>
      tryif (match goal with _ : whne x |- _ => idtac end) then fail
      else pose proof (nf_ner_whne h)
  end;
  repeat match goal with
  | w : whne ?x |- _ =>
      tryif (match goal with _ : whneb x = true |- _ => idtac end) then fail
      else (pose proof (whneb_complete w); pose proof (whne_isHeadb w))
  | w : isHeadType ?x |- _ =>
      tryif (match goal with _ : isHeadb x = true |- _ => idtac end) then fail
      else (pose proof (isHeadb_complete w); pose proof (head_whneb w))
  end;
  repeat match goal with
  | w : whne ?x, IH : Fueled (fun k => nfr_ner k ?Γ ?x = Some _) |- _ =>
      tryif (match goal with _ : Fueled (fun k => nfr_ty k Γ x = Some _) |- _ => idtac end) then fail
      else pose proof (fuel_ty_of_ner w IH)
  end.

Ltac fuel_solve :=
  fuel_red;
  repeat match goal with h1 : Fueled ?P, h2 : Fueled ?Q |- _ =>
    let h := fresh "hf" in pose proof (fuel_and h1 h2) as h; clear h1 h2 end;
  first
    [ match goal with h : Fueled _ |- _ =>
        eapply (fuel_S h); clear h; intros ?k ?hk; prod_hyp_splitter end
    | eapply fuel_one; intros ?k ];
  repeat match goal with h : prod _ _ |- _ => destruct h end;
  cbn [nfr_ty nfr_tyr nfr_ne nfr_ner nfr_tm nfr_tmr]; fuel_rw; try reflexivity.

Ltac fuel_ne_case :=
  match goal with |- context [match ?x with _ => _ end] => is_var x;
    match goal with w : whne x |- _ => destruct w; fuel_rw; try reflexivity end end.

Lemma nfr_complete : NfIndConcl rcU
  (fun Γ A v => Fueled (fun k => nfr_ty k Γ A = Some v))
  (fun Γ A v => Fueled (fun k => nfr_tyr k Γ A = Some v))
  (fun Γ T m v => Fueled (fun k => nfr_ne k Γ m = Some (T, v)))
  (fun Γ T m v => Fueled (fun k => nfr_ner k Γ m = Some (T, v)))
  (fun Γ A t v => Fueled (fun k => nfr_tm k Γ A t = Some v))
  (fun Γ A t v => Fueled (fun k => nfr_tmr k Γ A t = Some v)).
Proof.
  apply NfInd.
  all: intros.
  all: fuel_pre.
  all: try solve [fuel_solve].
  all: try solve [fuel_solve; fuel_ne_case].
  - (* variables *)
    match goal with hin : in_ctx _ _ _ |- _ =>
      eapply fuel_one; intros k; cbn [nfr_ne]; now rewrite (ctx_nth_complete hin) end.
  - (* neutral at a positive type *)
    match goal with h : NfNe _ _ _ ?m _, IH : Fueled (fun k => nfr_ne k _ ?m = Some _),
      pos : isPosType _ |- _ =>
      pose proof (nf_ne_whne h) as wm; eapply (fuel_S IH); intros k hk; clear IH;
      destruct pos as [s| | | | | | |P' wP] end.
    1-7: destruct wm; cbn [nfr_tmr]; fuel_rw; try destruct s; reflexivity.
    pose proof (whneb_complete wP) as bP.
    destruct wP; destruct wm; cbn [nfr_tmr]; fuel_rw; reflexivity.
  - (* proofs *)
    match goal with IH : whne ?t -> Fueled _ |- _ =>
      destruct (whneb t) eqn:E;
      [ pose proof (IH (whneb_sound _ E)) as hF; eapply (fuel_S hF); intros k hk;
        cbn [nfr_tmr]; fuel_rw; reflexivity
      | eapply fuel_one; intros k; cbn [nfr_tmr]; fuel_rw; reflexivity ] end.
Qed.

Theorem nf_fuel_complete {Γ A t v} : NfTm rcU Γ A t v ->
  ∑ k, forall k', k <= k' -> nf_fuel k' Γ A t = Some v.
Proof. intros h; destruct nfr_complete as (_&_&_&_&H&_); exact (H _ _ _ _ h). Qed.

Theorem nf_ty_fuel_complete {Γ A v} : NfTy rcU Γ A v ->
  ∑ k, forall k', k <= k' -> nf_ty_fuel k' Γ A = Some v.
Proof. intros h; destruct nfr_complete as [H _]; exact (H _ _ _ h). Qed.
