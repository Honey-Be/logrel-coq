(** * LogRel.AlgorithmicJudgments: definition of conversion (typed and untyped) and algorithmic typing, as inductive predicates. *)
From Stdlib Require Import ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping.

Section Definitions.

  (** We locally disable typing notations to be able to use them in the definition
  here before declaring the right instance. *)
  Close Scope typing_scope.

(** ** Typed conversion *)

  (** **** Conversion of types *)
  Inductive ConvTypeAlg : context -> term -> term  -> Type :=
    | typeConvRed {Γ A A' B B'} :
      [A ⤳* A'] ->
      [B ⤳* B'] ->
      [Γ |- A' ≅h B'] ->
      [Γ |- A ≅ B]
  (** **** Conversion of types reduced to weak-head normal forms *)
  with ConvTypeRedAlg : context -> term -> term -> Type :=
    | typePiCongAlg {Γ gr A B A' B'} :
      [ Γ |- A ≅ A'] ->
      [ Γ ,, A |- B ≅ B'] ->
      [ Γ |- tProd gr A B ≅h tProd gr A' B']
    | typeUnivConvAlg {Γ} :
      [Γ |- U ≅h U]
    | typeNatConvAlg {Γ} :
      [Γ |- tNat ≅h tNat]
    | typeEmptyConvAlg {Γ} :
      [Γ |- tEmpty ≅h tEmpty]
    | typeSigCongAlg {Γ gr A B A' B'} :
      [ Γ |- A ≅ A'] ->
      [ Γ ,, A |- B ≅ B'] ->
      [ Γ |- tSig gr A B ≅h tSig gr A' B']
    | typeIdCongAlg {Γ A A' x x' y y'} :
      [ Γ |- A ≅ A'] ->
      [ Γ |- x ≅ x' : A] ->
      [ Γ |- y ≅ y' : A] ->
      [ Γ |- tId A x y ≅h tId A' x' y']
    | typeSigWCongAlg {Γ gr A B A' B'} :
      [ Γ |- A ≅ A'] ->
      [ Γ ,, A |- B ≅ B'] ->
      [ Γ |- tSigW gr A B ≅h tSigW gr A' B']
    | typeListCongAlg {Γ A A'} :
      [ Γ |- A ≅ A'] ->
      [ Γ |- tList A ≅h tList A']
    | typeNeuConvAlg {Γ M N T} :
      whne M ->
      whne N ->
      [ Γ |- M ~ N ▹ T] ->
      [ Γ |- M ≅h N]
    | typePropConvAlg {Γ} :
      [Γ |- tProp ≅h tProp]
    | typePrfCongAlg {Γ P P'} :
      [Γ |- P ≅ P' : tProp] ->
      [Γ |- tPrf P ≅h tPrf P']
  (** **** Conversion of neutral terms *)
  with ConvNeuAlg : context -> term -> term  -> term -> Type :=
    | neuVarConvAlg {Γ n decl} :
      in_ctx Γ n decl ->
      [Γ |- tRel n ~ tRel n ▹ decl]
    | neuAppCongAlg {Γ gr m n t u A B} :
      [ Γ |- m ~h n ▹ tProd gr A B ] ->
      [ Γ |- t ≅ u : A ] ->
      [ Γ |- tApp gr m t ~ tApp gr n u ▹ B[t..] ]
    | neuNatElimCong {Γ gp gq n n' P P' hz hz' hs hs'} :
    (** Here, we know by invariant that the inferred type has to be tNat,
    so there should be no need to check that, but with parameterized/indexed
    inductive we need to recover informations from the neutrals to construct
    the context for the predicate and the type of the branches. *)
      [Γ |- n ~h n' ▹ tNat] ->
      [Γ,, tNat |- P ≅ P'] ->
      [Γ |- hz ≅ hz' : P[tZero..]] ->
      [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] ->
      [Γ |- tNatElim gp gq P hz hs n ~ tNatElim gp gq P' hz' hs' n' ▹ P[n..]]
    | neuEmptyElimCong {Γ P P' e e'} :
      [Γ |- e ~h e' ▹ tEmpty] ->
      [Γ ,, tEmpty |- P ≅ P'] ->
      [Γ |- tEmptyElim P e ~ tEmptyElim P' e' ▹ P[e..]]
    | neuFstCongAlg {Γ gr m n A B} :
      [ Γ |- m ~h n ▹ tSig gr A B ] ->
      [ Γ |- tFst gr m ~ tFst gr n ▹ A ]
    | neuSndCongAlg {Γ gr m n A B} :
      [ Γ |- m ~h n ▹ tSig gr A B ] ->
      [ Γ |- tSnd gr m ~ tSnd gr n ▹ B[(tFst gr m)..] ]
    | neuIdElimCong {Γ A A' A'' x x' x'' P P' hr hr' y y' y'' e e'} :
      [Γ |- e ~h e' ▹ tId A'' x'' y''] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' ▹ P[e .: y..] ]
    | neuProdRecCong {Γ r gr A B C C' n n' u u'} :
      [Γ |- n ~h n' ▹ tSigW gr A B] ->
      [Γ ,, tSigW gr A B |- C ≅ C'] ->
      [Γ ,, A ,, B |- u ≅ u' : prodRecMotive gr A B C] ->
      [Γ |- tProdRec r gr C n u ~ tProdRec r gr C' n' u' ▹ C[n..] ]
    (** As for [J], the parameter annotations are not compared: the scrutinee's type
        determines them up to conversion. *)
    | neuListElimCong {Γ gp gq gr A A' A'' P P' hn hn' hc hc' n n'} :
      [Γ |- n ~h n' ▹ tList A''] ->
      [Γ,, tList A |- P ≅ P'] ->
      [Γ |- hn ≅ hn' : P[(tNil A)..]] ->
      [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P] ->
      [Γ |- tListElim gp gq gr A P hn hc n ~ tListElim gp gq gr A' P' hn' hc' n' ▹ P[n..] ]
    (** Only the target types are compared: the two proofs of [False] are related by proof
        irrelevance. *)
    | neuPAbsurdCongAlg {Γ A A' e e'} :
      [Γ |- A ≅ A'] ->
      [Γ |- tPAbsurd A e ~ tPAbsurd A' e' ▹ A]
  (** **** Conversion of neutral terms at a type reduced to weak-head normal form*)
  with ConvNeuRedAlg : context -> term -> term -> term -> Type :=
    | neuConvRed {Γ m n A A'} :
      [Γ |- m ~ n ▹ A] ->
      [A ⤳* A'] ->
      whnf A' ->
      [Γ |- m ~h n ▹ A']
  (** **** Conversion of terms *)
  with ConvTermAlg : context -> term -> term -> term -> Type :=
    | termConvRed {Γ t t' u u' A A'} :
      [A ⤳* A'] ->
      [t ⤳* t'] ->
      [u ⤳* u' ] ->
      [Γ |- t' ≅h u' : A'] ->
      [Γ |- t ≅ u : A]
  (** **** Conversion of terms reduced to a weak-head normal form at a reduced type *)
  with ConvTermRedAlg : context -> term -> term -> term -> Type :=
    | termPiCongAlg {Γ gr A B A' B'} :
      [ Γ |- A ≅ A' : U] ->
      [ Γ ,, A |- B ≅ B' : U] ->
      [ Γ |- tProd gr A B ≅h tProd gr A' B' : U]
    | termNatReflAlg {Γ} :
      [Γ |- tNat ≅h tNat : U]
    | termZeroReflAlg {Γ} :
      [Γ |- tZero ≅h tZero : tNat]
    | termSuccCongAlg {Γ t t'} :
      [Γ |- t ≅ t' : tNat] ->
      [Γ |- tSucc t ≅h tSucc t' : tNat]
    | termEmptyReflAlg {Γ} :
      [Γ |- tEmpty ≅h tEmpty : U]
    | termFunConvAlg {Γ : context} {gr f g A B} :
      whnf f ->
      whnf g ->
      [ Γ,, A |- eta_expand gr f ≅ eta_expand gr g : B] ->
      [ Γ |- f ≅h g : tProd gr A B]
    | termSigCongAlg {Γ gr A B A' B'} :
      [ Γ |- A ≅ A' : U] ->
      [ Γ ,, A |- B ≅ B' : U] ->
      [ Γ |- tSig gr A B ≅h tSig gr A' B' : U]
    | termPairConvAlg {Γ : context} {gr p q A B} :
      whnf p ->
      whnf q ->
      [ Γ |- tFst gr p ≅ tFst gr q : A] ->
      [ Γ |- tSnd gr p ≅ tSnd gr q : B[(tFst gr p)..]] ->
      [ Γ |- p ≅h q : tSig gr A B]
    | termIdCongAlg {Γ A A' x x' y y'} :
      [Γ |- A ≅ A' : U] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- tId A x y ≅h tId A' x' y' : U]
    | termIdReflCong {Γ A A' A'' x x' y y'} :
      [Γ |- tRefl A x ≅h tRefl A' x' : tId A'' y y' ]
    | termSigWCongAlg {Γ gr A B A' B'} :
      [ Γ |- A ≅ A' : U] ->
      [ Γ ,, A |- B ≅ B' : U] ->
      [ Γ |- tSigW gr A B ≅h tSigW gr A' B' : U]
    (** Weak pairs have no η rule: they are compared componentwise, like [refl]; the annotations
        of a well-typed pair are convertible to its type, so they are not compared. *)
    | termPairWCongAlg {Γ gr A B A' B' A'' B'' a a' b b'} :
      [Γ |- a ≅ a' : A] ->
      [Γ |- b ≅ b' : B[a..]] ->
      [Γ |- tPairW gr A' B' a b ≅h tPairW gr A'' B'' a' b' : tSigW gr A B]
    | termListCongAlg {Γ A A'} :
      [ Γ |- A ≅ A' : U] ->
      [ Γ |- tList A ≅h tList A' : U]
    (** Lists have no η rule: [nil] and [cons] are compared componentwise, without their
        annotations, like weak pairs. *)
    | termNilCongAlg {Γ A A' A''} :
      [Γ |- tNil A' ≅h tNil A'' : tList A]
    | termConsCongAlg {Γ A A' A'' hd hd' tl tl'} :
      [Γ |- hd ≅ hd' : A] ->
      [Γ |- tl ≅ tl' : tList A] ->
      [Γ |- tCons A' hd tl ≅h tCons A'' hd' tl' : tList A]
    | termNeuConvAlg {Γ m n T P} :
      [Γ |- m ~ n ▹ T] ->
      isPosType P ->
      [Γ |- m ≅h n : P]
    | termPrfCongAlg {Γ P P'} :
      [Γ |- P ≅ P' : tProp] ->
      [Γ |- tPrf P ≅h tPrf P' : U]
    | termPallCongAlg {Γ A A' B B'} :
      [Γ |- A ≅ A'] ->
      [Γ,, A |- B ≅ B' : tProp] ->
      [Γ |- tPall A B ≅h tPall A' B' : tProp]
    (** Definitional proof irrelevance: any two proofs of a proposition are convertible. Two
      different proofs are never compared; a neutral proof is only checked against itself, so that
      algorithmic conversion keeps recording the deep normal form of every neutral, proofs
      included (the untyped algorithm compares neutral proofs structurally, and its termination
      needs this). *)
    | termPrfIrrAlg {Γ P t u T U} :
      whnf t ->
      whnf u ->
      (whne t -> [Γ |- t ~ t ▹ T]) ->
      (whne u -> [Γ |- u ~ u ▹ U]) ->
      [Γ |- t ≅h u : tPrf P]

  where "[ Γ |- A ≅ B ]" := (ConvTypeAlg Γ A B)
  and "[ Γ |- A ≅h B ]" := (ConvTypeRedAlg Γ A B)
  and "[ Γ |- m ~ n ▹ T ]" := (ConvNeuAlg Γ T m n)
  and "[ Γ |- m ~h n ▹ T ]" := (ConvNeuRedAlg Γ T m n)
  and "[ Γ |- t ≅ u : T ]" := (ConvTermAlg Γ T t u)
  and "[ Γ |- t ≅h u : T ]" := (ConvTermRedAlg Γ T t u)
  and "[ t ⤳ t' ]" := (OneRedAlg t t')
  and "[ t ⤳* t' ]" := (RedClosureAlg t t').

(** ** Typing *)

  (** Algorithmic typing is a parametrised by *any* conversion, so that we can use both typed and
    untyped conversion. *)
  Context `{ConvType}.

  (** **** Type well-formation *)
  Inductive WfTypeAlg : context -> term -> Type :=
    | wfTypeU Γ : [ Γ |- U ]
    | wfTypeProd {Γ gr A B} :
      [Γ |- A ] ->
      [Γ,, A |- B] ->
      [Γ |- tProd gr A B]
    | wfTypeNat {Γ} :
      [Γ |- tNat]
    | wfTypeEmpty {Γ} :
        [Γ |- tEmpty]
    | wfTypeSig {Γ gr A B} :
      [Γ |- A ] ->
      [Γ,, A |- B] ->
      [Γ |- tSig gr A B]
    | wfTypeId {Γ A x y} :
      [Γ |- A] ->
      [Γ |- x ◃ A] ->
      [Γ |- y ◃ A] ->
      [Γ |- tId A x y]
    | wfTypeSigW {Γ gr A B} :
      [Γ |- A ] ->
      [Γ,, A |- B] ->
      [Γ |- tSigW gr A B]
    | wfTypeList {Γ A} :
      [Γ |- A ] ->
      [Γ |- tList A]
    | wfTypeUniv {Γ A} :
      ¬ isCanonical A ->
      [Γ |- A ▹h U] ->
      [Γ |- A]
    | wfTypePropSort {Γ} :
      [Γ |- tProp]
    | wfTypePrf {Γ P} :
      [Γ |- P ◃ tProp] ->
      [Γ |- tPrf P]
  (** **** Type inference *)
  with InferAlg : context -> term -> term -> Type :=
    | infVar {Γ n decl} :
      in_ctx Γ n decl ->
      [Γ |- tRel n ▹ decl]
    | infProd {Γ} {gr A B} :
      [ Γ |- A ▹h U] ->
      [Γ ,, A |- B ▹h U ] ->
      [ Γ |- tProd gr A B ▹ U ]
    | infLam {Γ} {gr A B t} :
      [ Γ |- A] ->
      [ Γ ,, A |- t ▹ B ] ->
      [ Γ |- tLambda gr A t ▹ tProd gr A B]
    | infApp {Γ} {gr f a A B} :
      [ Γ |- f ▹h tProd gr A B ] ->
      [ Γ |- a ◃ A ] ->
      [ Γ |- tApp gr f a ▹ B[a..] ]
    | infNat {Γ} :
      [Γ |- tNat ▹ U]
    | infZero {Γ} :
      [Γ |- tZero ▹ tNat]
    | infSucc {Γ t} :
      [Γ |- t ▹h tNat] ->
      [Γ |- tSucc t ▹ tNat]
    | infNatElim {Γ gp gq P hz hs n} :
      [Γ |- n ▹h tNat] ->
      [Γ,, tNat |- P] ->
      [Γ |- hz ◃ P[tZero..]] ->
      [Γ |- hs ◃ elimSuccHypTy gp gq P] ->
      [Γ |- tNatElim gp gq P hz hs n ▹ P[n..]]
    | infEmpty {Γ} :
      [Γ |- tEmpty ▹ U]
    | infEmptyElim {Γ P e} :
      [Γ |- e ▹h tEmpty] ->
      [Γ ,, tEmpty |- P ] ->
      [Γ |- tEmptyElim P e ▹ P[e..]]
    | infSig {Γ} {gr A B} :
      [ Γ |- A ▹h U] ->
      [Γ ,, A |- B ▹h U ] ->
      [ Γ |- tSig gr A B ▹ U ]
    | infPair {Γ gr A B a b} :
      [ Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a ◃ A] ->
      [Γ |- b ◃ B[a..]] ->
      [Γ |- tPair gr A B a b ▹ tSig gr A B]
    | infFst {Γ gr A B p} :
      [Γ |- p ▹h tSig gr A B] ->
      [Γ |- tFst gr p ▹ A]
    | infSnd {Γ gr A B p} :
      [Γ |- p ▹h tSig gr A B] ->
      [Γ |- tSnd gr p ▹ B[(tFst gr p)..]]
    | infId {Γ A x y} :
      [Γ |- A ▹h U] ->
      [Γ |- x ◃ A] ->
      [Γ |- y ◃ A] ->
      [Γ |- tId A x y ▹ U]
    | infRefl {Γ A x} :
      [Γ |- A] ->
      [Γ |- x ◃ A] ->
      [Γ |- tRefl A x ▹ tId A x x]
    | infIdElim {Γ A x P hr y e} :
      [Γ |- A] ->
      [Γ |- x ◃ A] ->
      [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr ◃ P[tRefl A x .: x..]] ->
      [Γ |- y ◃ A] ->
      [Γ |- e ◃ tId A x y] ->
      [Γ |- tIdElim A x P hr y e ▹ P[e .: y..]]
    | infSigW {Γ} {gr A B} :
      [ Γ |- A ▹h U] ->
      [Γ ,, A |- B ▹h U ] ->
      [ Γ |- tSigW gr A B ▹ U ]
    | infPairW {Γ gr A B a b} :
      [ Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a ◃ A] ->
      [Γ |- b ◃ B[a..]] ->
      [Γ |- tPairW gr A B a b ▹ tSigW gr A B]
    | infProdRec {Γ r gr A B C t u} :
      [Γ |- t ▹h tSigW gr A B] ->
      [Γ,, tSigW gr A B |- C] ->
      [Γ,, A,, B |- u ◃ prodRecMotive gr A B C] ->
      [Γ |- tProdRec r gr C t u ▹ C[t..]]
    | infList {Γ A} :
      [ Γ |- A ▹h U] ->
      [ Γ |- tList A ▹ U ]
    | infNil {Γ A} :
      [ Γ |- A] ->
      [ Γ |- tNil A ▹ tList A]
    | infCons {Γ A hd tl} :
      [ Γ |- A] ->
      [ Γ |- hd ◃ A] ->
      [ Γ |- tl ◃ tList A] ->
      [ Γ |- tCons A hd tl ▹ tList A]
    | infListElim {Γ gp gq gr A P hn hc l} :
      [Γ |- A] ->
      [Γ,, tList A |- P] ->
      [Γ |- hn ◃ P[(tNil A)..]] ->
      [Γ |- hc ◃ elimConsHypTy gp gq gr A P] ->
      [Γ |- l ◃ tList A] ->
      [Γ |- tListElim gp gq gr A P hn hc l ▹ P[l..]]
    | infPrf {Γ P} :
      [Γ |- P ◃ tProp] ->
      [Γ |- tPrf P ▹ U]
    | infPall {Γ A B} :
      [Γ |- A] ->
      [Γ,, A |- B ◃ tProp] ->
      [Γ |- tPall A B ▹ tProp]
    | infPlam {Γ A B t} :
      [Γ |- A] ->
      [Γ,, A |- t ▹h tPrf B] ->
      [Γ |- tPlam A t ▹ tPrf (tPall A B)]
    (** The proposition proven by the function is reduced to a quantification. *)
    | infPapp {Γ f a P A B} :
      [Γ |- f ▹h tPrf P] ->
      [P ⤳* tPall A B] ->
      [Γ |- a ◃ A] ->
      [Γ |- tPapp f a ▹ tPrf B[a..]]
    | infPAbsurd {Γ A e} :
      [Γ |- A] ->
      [Γ |- e ◃ tPrf pFalse] ->
      [Γ |- tPAbsurd A e ▹ A]
  (** **** Inference of a type reduced to weak-head normal form*)
  with InferRedAlg : context -> term -> term -> Type :=
    | infRed {Γ t A A'} :
      [Γ |- t ▹ A ] ->
      [ A ⤳* A'] ->
      whnf A' ->
      [Γ |- t ▹h A']
  (** **** Type-checking *)
  with CheckAlg : context -> term -> term -> Type :=
    | checkConv {Γ t A A'} :
      [ Γ |- t ▹ A ] ->
      conv_type Γ A A' ->
      [ Γ |- t ◃ A' ]

  where "[ Γ |- A ]" := (WfTypeAlg Γ A)
  and "[ Γ |- t ▹ T ]" := (InferAlg Γ T t)
  and "[ Γ |- t ▹h T ]" := (InferRedAlg Γ T t)
  and "[ Γ |- t ◃ T ]" := (CheckAlg Γ T t).

  (** Context well-formation *)
  Inductive WfContextAlg : context -> Type :=
  | conNilAlg : [|- ε]
  | conConsAlg {Γ A} :
    [|- Γ] ->
    [ Γ |- A] ->
    [|- Γ,, A]
  where "[ |- Γ ]" := (WfContextAlg Γ).

End Definitions.

(** ** Untyped conversion *)

(** Canonical proofs: proof abstractions and proof applications. Both are weak-head normal and
  never neutral. *)
Inductive isPrfHead : term -> Type :=
  | PrfHeadLam {A t} : isPrfHead (tPlam A t)
  | PrfHeadApp {f a} : isPrfHead (tPapp f a).

Lemma isPrfHead_whnf t : isPrfHead t -> whnf t.
Proof. intros []; constructor. Qed.

Lemma isPrfHead_ren (ρ : nat -> nat) t : isPrfHead t⟨ρ⟩ -> isPrfHead t.
Proof. destruct t; cbn; intros h; inversion h; constructor. Qed.

Lemma isPrfHead_ren' (ρ : nat -> nat) t : isPrfHead t -> isPrfHead t⟨ρ⟩.
Proof. intros []; constructor. Qed.

(** **** Conversion of types/terms: there is no distinction here *)
Inductive UConvAlg : term -> term  -> Type :=
  | termUConvRed {t t' u u'} :
    [t ⤳* t'] ->
    [u ⤳* u' ] ->
    [t' ≅h u'] ->
    [t ≅ u]
(** **** Conversion of types/terms reduced to a weak-head normal form *)
with UConvRedAlg : term -> term -> Type :=
  | UnivReflUAlg :
      [U ≅h U]
  | PiCongUAlg {gr A B A' B'} :
    [A ≅ A'] ->
    [B ≅ B'] ->
    [tProd gr A B ≅h tProd gr A' B']
  | NatReflUAlg :
    [tNat ≅h tNat]
  | ZeroReflUAlg :
    [tZero ≅h tZero]
  | SuccCongUAlg {t t'} :
    [t ≅ t'] ->
    [tSucc t ≅h tSucc t']
  | EmptyReflUAlg :
    [tEmpty ≅h tEmpty]
  | LamCongUAlg {gr A t A' t'} :
    [t ≅ t'] ->
    [tLambda gr A t ≅h tLambda gr A' t']
  | LambNeUAlg {gr A t n'} :
    whne n' ->
    [t ≅ eta_expand gr n'] ->
    [tLambda gr A t ≅h n']
  | NeLamUAlg {gr n A' t'} :
    whne n ->
    [eta_expand gr n ≅ t'] ->
    [n ≅h tLambda gr A' t']
  | SigCongUAlg {gr A B A' B'} :
    [A ≅ A'] ->
    [ B ≅ B'] ->
    [tSig gr A B ≅h tSig gr A' B']
  | PairCongUAlg {gr A B p q A' B' p' q'} :
    [p ≅ p'] ->
    [q ≅ q'] ->
    [tPair gr A B p q ≅h tPair gr A' B' p' q']
  | PairNeUAlg {gr A B p q n'} :
    whne n' ->
    [p ≅ tFst gr n'] ->
    [q ≅ tSnd gr n'] ->
    [tPair gr A B p q ≅h n']
  | NePairUAlg {gr n A' B' p' q'} :
    whne n ->
    [tFst gr n ≅ p'] ->
    [tSnd gr n ≅ q'] ->
    [n ≅h tPair gr A' B' p' q']
  | IdCongUAlg {A A' x x' y y'} :
    [A ≅ A'] ->
    [x ≅ x'] ->
    [y ≅ y'] ->
    [tId A x y ≅h tId A' x' y']
  | IdReflCongUAlg {A x A' x'} :
    [tRefl A x ≅h tRefl A' x']
  | SigWCongUAlg {gr A B A' B'} :
    [A ≅ A'] ->
    [ B ≅ B'] ->
    [tSigW gr A B ≅h tSigW gr A' B']
  | PairWCongUAlg {gr A B a b A' B' a' b'} :
    [a ≅ a'] ->
    [b ≅ b'] ->
    [tPairW gr A B a b ≅h tPairW gr A' B' a' b']
  | ListCongUAlg {A A'} :
    [A ≅ A'] ->
    [tList A ≅h tList A']
  | NilCongUAlg {A A'} :
    [tNil A ≅h tNil A']
  | ConsCongUAlg {A hd tl A' hd' tl'} :
    [hd ≅ hd'] ->
    [tl ≅ tl'] ->
    [tCons A hd tl ≅h tCons A' hd' tl']
  | NeuConvUAlg {m n} :
    [m ~ n] ->
    [m ≅h n]
  | PropReflUAlg :
    [tProp ≅h tProp]
  | PrfCongUAlg {P P'} :
    [P ≅ P'] ->
    [tPrf P ≅h tPrf P']
  | PallCongUAlg {A A' B B'} :
    [A ≅ A'] ->
    [B ≅ B'] ->
    [tPall A B ≅h tPall A' B']
  (** Proof irrelevance for canonical proofs: a proof abstraction or a proof application is a
      proof whatever its type, so two of them are convertible without looking inside. This
      rule never compares the arguments of proof applications, whose types may differ.
      Untyped conversion cannot see that a neutral is a proof, so it is not complete for proof
      irrelevance: two distinct proof variables are not related (see
      [UntypedTypedConv.typed_to_untyped_false]). *)
  | PrfHeadUAlg {t u} :
    isPrfHead t ->
    isPrfHead u ->
    [t ≅h u]

(** **** Conversion of neutral terms *)
with UConvNeuAlg : term  -> term -> Type :=
  | VarConvUAlg {n} :
    [tRel n ~ tRel n]
  | AppCongUAlg {gr m n t u} :
    [m ~ n] ->
    [t ≅ u] ->
    [tApp gr m t ~ tApp gr n u]
  | NatElimCongUAlg {gp gq n n' P P' hz hz' hs hs'} :
    [n ~ n'] ->
    [P ≅ P'] ->
    [hz ≅ hz'] ->
    [hs ≅ hs'] ->
    [tNatElim gp gq P hz hs n ~ tNatElim gp gq P' hz' hs' n']
  | EmptyElimCongUAlg {P P' e e'} :
    [e ~ e'] ->
    [P ≅ P'] ->
    [tEmptyElim P e ~ tEmptyElim P' e']
  | FstCongUAlg {gr m n} :
    [m ~ n] ->
    [tFst gr m ~ tFst gr n]
  | SndCongUAlg {gr m n} :
    [m ~ n] ->
    [tSnd gr m ~ tSnd gr n]
  | IdElimCongUAlg {A A' x x' P P' hr hr' y y' e e'} :
    [e ~ e'] ->
    [P ≅ P'] ->
    [hr ≅ hr'] ->
    [tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e']
  | ProdRecCongUAlg {r gr C C' n n' u u'} :
    [n ~ n'] ->
    [C ≅ C'] ->
    [u ≅ u'] ->
    [tProdRec r gr C n u ~ tProdRec r gr C' n' u']
  | ListElimCongUAlg {gp gq gr A A' P P' hn hn' hc hc' n n'} :
    [n ~ n'] ->
    [P ≅ P'] ->
    [hn ≅ hn'] ->
    [hc ≅ hc'] ->
    [tListElim gp gq gr A P hn hc n ~ tListElim gp gq gr A' P' hn' hc' n']
  | PAbsurdCongUAlg {A A' e e'} :
    [A ≅ A'] ->
    [tPAbsurd A e ~ tPAbsurd A' e']

where "[ A ≅ B ]" := (UConvAlg A B)
and "[ A ≅h B ]" := (UConvRedAlg A B)
and "[ m ~ n ]" := (UConvNeuAlg m n).

(** ** Instances *)

Module AlgorithmicTypingData.

  #[export] Instance WfContext_Algo `{ta : tag} `{! ConvType ta} : WfContext ta | 100 := WfContextAlg.
  #[export] Instance WfType_Algo `{ta : tag} `{! ConvType ta} : WfType ta | 100 := WfTypeAlg.
  #[export] Instance Inferring_Algo `{ta : tag} `{! ConvType ta} : Inferring ta | 100 := InferAlg.
  #[export] Instance InferringRed_Algo `{ta : tag} `{! ConvType ta} : InferringRed ta | 100 := InferRedAlg.
  #[export] Instance Checking_Algo `{ta : tag} `{! ConvType ta} : Checking ta | 100 := CheckAlg.

  Ltac fold_algo :=
    change (@WfContextAlg ?ta _) with (wf_context (ta := ta)) in * ;
    change (@WfTypeAlg ?ta _) with (wf_type (ta := ta)) in *;
    change (@InferAlg ?ta _) with (inferring (ta := ta)) in * ;
    change (@InferRedAlg ?ta _) with (infer_red (ta := ta)) in * ;
    change (@CheckAlg ?ta _) with (check (ta := ta)) in *.

  Smpl Add fold_algo : refold.

End AlgorithmicTypingData.

Module AlgorithmicTypedConvData.

  Definition al : tag.
  Proof.
    constructor.
  Qed.

  #[export] Instance ConvType_Algo : ConvType al := ConvTypeAlg.
  #[export] Instance ConvTypeRed_Algo : ConvTypeRed al :=  ConvTypeRedAlg.
  #[export] Instance ConvTerm_Algo : ConvTerm al := ConvTermAlg.
  #[export] Instance ConvTermRed_Algo : ConvTermRed al := ConvTermRedAlg.
  #[export] Instance ConvNeu_Algo : ConvNeu al := ConvNeuAlg.
  #[export] Instance ConvNeuRed_Algo : ConvNeuRed al := ConvNeuRedAlg.

  Ltac fold_algo_tconv :=
    change ConvTypeAlg with (conv_type (ta := al)) in * ;
    change ConvTypeRedAlg with (conv_type_red (ta := al)) in * ;
    change ConvTermAlg with (conv_term (ta := al)) in * ;
    change ConvTermRedAlg with (conv_term_red (ta := al)) in * ;
    change ConvNeuAlg with (conv_neu (ta := al)) in * ;
    change ConvTypeRedAlg with (conv_type_red (ta := al)) in * ;
    change ConvTermRedAlg with (conv_term_red (ta := al)) in * ;
    change ConvNeuRedAlg with (conv_neu_red (ta := al)) in *.

  Smpl Add fold_algo_tconv : refold.

End AlgorithmicTypedConvData.

(** ** Induction principles *)

(** Similarly to declarative typing, we need some massaging to turn the output of
Scheme to something that fits our purpose, and we also define a function that computes
the conclusion of a proof by induction. *)
Section InductionPrinciples.
  Import AlgorithmicTypingData AlgorithmicTypedConvData.

Scheme
    Minimality for ConvTypeAlg Sort Type with
    Minimality for ConvTypeRedAlg Sort Type with
    Minimality for ConvNeuAlg Sort Type with
    Minimality for ConvNeuRedAlg Sort Type with
    Minimality for ConvTermAlg Sort Type with
    Minimality for ConvTermRedAlg Sort Type.

Scheme
    Minimality for WfTypeAlg Sort Type with
    Minimality for InferAlg Sort Type with
    Minimality for InferRedAlg Sort Type with
    Minimality for CheckAlg Sort Type.

Combined Scheme _AlgoConvInduction from
    ConvTypeAlg_rect_nodep,
    ConvTypeRedAlg_rect_nodep,
    ConvNeuAlg_rect_nodep,
    ConvNeuRedAlg_rect_nodep,
    ConvTermAlg_rect_nodep,
    ConvTermRedAlg_rect_nodep.

Combined Scheme _AlgoTypingInduction from
    WfTypeAlg_rect_nodep,
    InferAlg_rect_nodep,
    InferRedAlg_rect_nodep,
    CheckAlg_rect_nodep.

Let _AlgoConvInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := _AlgoConvInduction);
      refold ;
      let ind_ty := type of ind in
      exact ind_ty).

Let AlgoConvInductionType :=
  ltac: (let ind := eval cbv delta [_AlgoConvInductionType] zeta
    in _AlgoConvInductionType in
    let ind' := polymorphise ind in
  exact ind').

Lemma AlgoConvInduction : AlgoConvInductionType.
Proof.
  intros PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq **.
  pose proof (_AlgoConvInduction PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq) as H.
  destruct H as [?[?[?[?[?]]]]] ; cycle -1.
  1: by_prod_splitter.
  all: assumption.
Qed.

Let _AlgoTypingInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := _AlgoTypingInduction);
      refold ;
      let ind_ty := type of ind in
      exact ind_ty).

Let AlgoTypingInductionType :=
  ltac: (let ind := eval cbv delta [_AlgoTypingInductionType] zeta
    in _AlgoTypingInductionType in
    let ind' := polymorphise ind in
  exact ind').

Lemma AlgoTypingInduction : AlgoTypingInductionType.
Proof.
  intros ? conv PTy PInf PInfRed PCheck **.
  pose proof (_AlgoTypingInduction _ _ PTy PInf PInfRed PCheck) as H.
  destruct H as [?[?[?]]] ; cycle -1.
  1: by_prod_splitter.
  all: assumption.
Qed.

Definition AlgoConvInductionConcl :=
  ltac:(
    let t := eval cbv delta [AlgoConvInductionType] beta in AlgoConvInductionType in
    let t' := remove_steps t in
    exact t').

Definition AlgoTypingInductionConcl :=
  ltac:(
    let t := eval cbv delta [AlgoTypingInductionType] beta in AlgoTypingInductionType in
    let t' := remove_steps t in
    exact t').


Scheme
Minimality for UConvAlg Sort Type with
Minimality for UConvRedAlg Sort Type with
Minimality for UConvNeuAlg Sort Type.

Combined Scheme UAlgoConvInduction from
UConvAlg_rect_nodep,
UConvRedAlg_rect_nodep,
UConvNeuAlg_rect_nodep.

Arguments UAlgoConvInduction PEq PRedEq PNeEq : rename.


Definition UAlgoConvInductionConcl :=
ltac:(
let t := type of UAlgoConvInduction in
let t' := remove_steps t in
exact t').

End InductionPrinciples.

Arguments AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq : rename.
Arguments AlgoConvInduction PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq : rename.
Arguments AlgoTypingInductionConcl {ta conv} PTy PInf PInfRed PCheck : rename.
Arguments AlgoTypingInduction {ta conv} PTy PInf PInfRed PCheck : rename.