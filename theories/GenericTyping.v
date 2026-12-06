(** * LogRel.GenericTyping: the generic interface of typing used to build the logical relation. *)
From Stdlib Require Import CRelationClasses ssrbool.
From LogRel Require Import Utils Syntax.All.

(** In order to factor the work, the logical relation is defined over a generic
notion of typing (and conversion),
and its properties are established given abstract properties
of this generic notion. This way, we can instantiate the logical relation multiple
times with different instances of this abstract notion of typing, gathering more
and more properties. *)

(**
More precisely, an instance consists of giving notions of
- context well-formation [|- Γ]
- type well-formation [Γ |- A]
- term well-formation [Γ |- t : A]
- convertibility of types [Γ |- A ≅ B]
- convertibility of terms [Γ |- t ≅ u : A]
- neutral convertibility of terms [Γ |- m ~ n : A]
- (multi-step, weak-head) reduction of types [Γ |- A ⤳* B]
- (multi-step, weak-head) reduction of terms [Γ |- t ⤳* u : A]
*)

(** ** Generic definitions *)

(** These can be defined over typing and conversion in a generic way. *)

Section RedDefinitions.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** *** Bundling of a predicate with side-conditions *)

  Record TypeConvWf (Γ : context) (A B : term) : Type :=
    {
      tyc_wf_l : [Γ |- A] ;
      tyc_wf_r : [Γ |- B] ;
      tyc_wf_conv :> [Γ |- A ≅ B]
    }.

  Record TermConvWf (Γ : context) (A t u : term) : Type :=
    {
      tmc_wf_l : [Γ |- t : A] ;
      tmc_wf_r : [Γ |- u : A] ;
      tmc_wf_conv :> [Γ |- t ≅ u : A]
    }.

  Record TypeRedWf {Γ : context} {A B : term} : Type := {
    tyr_wf_r : [Γ |- B];
    tyr_wf_red :> [Γ |- A ⤳* B]
  }.

  Record TermRedWf {Γ : context} {A t u : term} : Type := {
    tmr_wf_r : [Γ |- u : A];
    tmr_wf_red :> [Γ |- t ⤳* u : A]
  }.

  Record TypeRedWhnf {Γ : context} {A : term} : Type :=
    {
      tyred_whnf : term ;
      tyred_whnf_red :> @TypeRedWf Γ A tyred_whnf ;
      tyred_whnf_isType :> isType tyred_whnf
    }.


  Record TermRedWhnf {Γ : context} {A t : term} : Type :=
    {
      tmred_whnf : term ;
      tmred_whnf_red :> @TermRedWf Γ A t tmred_whnf ;
      tmred_whnf_whnf :> whnf tmred_whnf
    }.

  (** *** Lifting of typing and conversion to contexts and substitutions *)

  Inductive WellSubst (Γ : context) : context -> (nat -> term) -> Type :=
    | well_sempty (σ : nat -> term) : [Γ |-s σ : ε ]
    | well_scons (σ : nat -> term) (Δ : context) A :
      [Γ |-s ↑ >> σ : Δ] -> [Γ |- σ var_zero : A[↑ >> σ]] ->
      [Γ |-s σ : Δ,, A]
  where "[ Γ '|-s' σ : Δ ]" := (WellSubst Γ Δ σ).

  Inductive ConvSubst (Γ : context) : context -> (nat -> term) -> (nat -> term) -> Type :=
  | conv_sempty (σ τ : nat -> term) : [Γ |-s σ ≅ τ : ε ]
  | conv_scons (σ τ : nat -> term) (Δ : context) A :
    [Γ |-s ↑ >> σ ≅ ↑ >> τ : Δ] -> [Γ |- σ var_zero ≅ τ var_zero: A[↑ >> σ]] ->
    [Γ |-s σ ≅ τ : Δ,, A]
  where "[ Γ '|-s' σ ≅ τ : Δ ]" := (ConvSubst Γ Δ σ τ).

  Inductive ConvCtx : context -> context -> Type :=
  | conv_cempty : [ |- ε ≅ ε]
  | conv_ccons Γ A Δ B : [ |- Γ ≅ Δ ] -> [Γ |- A ≅ B] -> [ |- Γ,, A ≅ Δ,, B]
  where "[ |- Γ ≅ Δ ]" := (ConvCtx Γ Δ).


  Lemma well_subst_ext Γ Δ (σ σ' : nat -> term) :
    σ =1 σ' ->
    [Γ |-s σ : Δ] ->
    [Γ |-s σ' : Δ].
  Proof.
    intros Heq.
    induction 1 in σ', Heq |- *.
    all: constructor.
    - eapply IHWellSubst.
      now rewrite Heq.
    - rewrite <- Heq.
      now replace A[↑ >> σ'] with A[↑ >> σ]
        by (now rewrite Heq).
  Qed.

  Definition WellClass (Γ : context) (A : class) (t : term) :=
    match A with
      | istype => [Γ |- t]
      | isterm A => [Γ |- t : A]
    end.

  Definition term_class_ty Γ A t :
    [Γ |- t : A] -> WellClass Γ (isterm A) t :=
    fun H => H.

  Definition type_class_ty Γ A :
    [Γ |- A] -> WellClass Γ istype A :=
    fun H => H.

  Record well_typed Γ t :=
  {
    well_typed_type : term ;
    well_typed_typed : [Γ |- t : well_typed_type]
  }.

  Record well_formed Γ t :=
  {
    well_formed_class : class ;
    well_formed_typed : WellClass Γ well_formed_class t
  }.

  Definition ConvClass (Γ : context) (A : class) (t u : term) :=
    match A with
      | istype => [Γ |- t ≅ u]
      | isterm A => [Γ |- t ≅ u : A]
    end.

  Record RedClosureClass (Γ : context) (A : class) (t u : term) := {
    reddecl_typ : match A with istype => [Γ |- t] | isterm A => [Γ |- t : A] end;
    reddecl_red : RedClosureAlg t u;
    reddecl_conv : ConvClass Γ A t u ;
  }.

  Inductive isWfFun (Γ : context) (gr : grade) (A B : term) : term -> Set :=
    LamWfFun : forall A' t : term,
      [Γ |- A'] -> [Γ |- A ≅ A'] -> [Γ,, A |- t : B] (*-> [Γ,, A' |- t : B] *) -> isWfFun Γ gr A B (tLambda gr A' t)
  | NeWfFun : forall f : term, [Γ |- f ~ f : tProd gr A B] -> isWfFun Γ gr A B f.

  Inductive isWfPair (Γ : context) (gr : grade) (A B : term) : term -> Set :=
    PairWfPair : forall A' B' a b : term,
      [Γ |- A'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- a : A] ->
      [Γ |- B[a..]] ->
      [Γ |- B'[a..]] ->
      [Γ |- B[a..] ≅ B'[a..]] ->
      [Γ |- b : B[a..]] ->
      isWfPair Γ gr A B (tPair gr A' B' a b)
  | NeWfPair : forall n : term, [Γ |- n ~ n : tSig gr A B] -> isWfPair Γ gr A B n.

End RedDefinitions.

Arguments TypeRedWf : clear implicits.
Arguments TypeRedWf {_ _ _}.
Arguments TermRedWf : clear implicits.
Arguments TermRedWf {_ _ _}.
Arguments TypeRedWhnf : clear implicits.
Arguments TypeRedWhnf {_ _ _}.
Arguments TermRedWhnf : clear implicits.
Arguments TermRedWhnf {_ _ _}.


Notation "[ Γ |- A ↘ ]" := (TypeRedWhnf Γ A) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ↘ ]" := (TypeRedWhnf (ta := ta) Γ A) : typing_scope.
Notation "[ Γ |- t ↘ A ]" := (TermRedWhnf Γ A t) (only parsing ): typing_scope.
Notation "[ Γ |-[ ta  ] t ↘ A ]" := (TermRedWhnf (ta := ta) Γ A t) : typing_scope.
Notation "[ Γ |- A :≅: B ]" := (TypeConvWf Γ A B) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A :≅: B ]" := (TypeConvWf (ta := ta) Γ A B) : typing_scope.
Notation "[ Γ |- t :≅: u : A ]" := (TermConvWf Γ A t u) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t :≅: u : A ]" := (TermConvWf (ta := ta) Γ A t u) : typing_scope.
Notation "[ Γ |- A :⤳*: B ]" := (TypeRedWf Γ A B) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A :⤳*: B ]" := (TypeRedWf (ta := ta) Γ A B) : typing_scope.
Notation "[ Γ |- t :⤳*: u : A ]" := (TermRedWf Γ A t u) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] t :⤳*: u : A ]" := (TermRedWf (ta := ta) Γ A t u) : typing_scope.
Notation "[ Γ '|-s' σ : A ]" := (WellSubst Γ A σ) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta ']s' σ : A ]" := (WellSubst (ta := ta) Γ A σ) : typing_scope.
Notation "[ Γ '|-s' σ ≅ τ : A ]" := (ConvSubst Γ A σ τ) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta ']s' σ ≅ τ : A ]" := (ConvSubst (ta := ta) Γ A σ τ) : typing_scope.
Notation "[ |- Γ ≅ Δ ]" := (ConvCtx Γ Δ) (only parsing) : typing_scope.
Notation "[ |-[ ta  ] Γ ≅ Δ ]" := (ConvCtx (ta := ta) Γ Δ) : typing_scope.
Notation "[ Γ |- t ∈ A ]" := (WellClass Γ A t) : typing_scope.
Notation "[ Γ |-[ ta  ] t ∈ A ]" := (WellClass (ta := ta) Γ A t) : typing_scope.
Notation "[ Γ |- t ≅ t' ∈ A ]" := (ConvClass Γ A t t') : typing_scope.
Notation "[ Γ |-[ ta  ] t ≅ t' ∈ A ]" := (ConvClass (ta := ta) Γ A t t') : typing_scope.

#[export] Hint Resolve
  Build_TypeRedWhnf Build_TermRedWhnf Build_TypeConvWf
  Build_TermConvWf Build_TypeRedWf Build_TermRedWf
  well_sempty well_scons conv_sempty conv_scons
  tyr_wf_r tyr_wf_red tmr_wf_r tmr_wf_red
  : gen_typing.

#[export] Hint Extern 1 =>
  now unshelve first [ eapply tyred_whnf_red|eapply tmred_whnf_red
    | eapply tyred_whnf_isType| eapply tmred_whnf_whnf] : gen_typing.

(** ** Properties of the abstract interface *)

Section GenericTyping.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Class WfContextProperties :=
  {
    wfc_nil : [|- ε ] ;
    wfc_cons {Γ} {A} : [|- Γ] -> [Γ |- A] -> [|- Γ,,A];
    wfc_wft {Γ A} : [Γ |- A] -> [|- Γ];
    wfc_ty {Γ A t} : [Γ |- t : A] -> [|- Γ];
    wfc_convty {Γ A B} : [Γ |- A ≅ B] -> [|- Γ];
    wfc_convtm {Γ A t u} : [Γ |- t ≅ u : A] -> [|- Γ];
    wfc_redty {Γ A B} : [Γ |- A ⤳* B] -> [|- Γ];
    wfc_redtm {Γ A t u} : [Γ |- t ⤳* u : A] -> [|- Γ];
  }.

  Class WfTypeProperties :=
  {
    wft_wk {Γ Δ A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A] -> [Δ |- A⟨ρ⟩] ;
    wft_U {Γ} :
      [ |- Γ ] ->
      [ Γ |- U ] ;
    wft_prod {Γ} {gr A B} :
      [ Γ |- A ] ->
      [Γ ,, A |- B ] ->
      [ Γ |- tProd gr A B ] ;
    wft_sig {Γ} {gr A B} :
      [ Γ |- A ] ->
      [Γ ,, A |- B ] ->
      [ Γ |- tSig gr A B ] ;
    wft_Id {Γ} {A x y} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- tId A x y] ;
    wft_sigW {Γ} {gr A B} :
      [ Γ |- A ] ->
      [Γ ,, A |- B ] ->
      [ Γ |- tSigW gr A B ] ;
    wft_list {Γ} {A} :
      [ Γ |- A ] ->
      [ Γ |- tList A ] ;
    wft_propsort {Γ} :
      [ |- Γ ] ->
      [ Γ |- tProp ] ;
    wft_term {Γ} {A} :
      [ Γ |- A : U ] ->
      [ Γ |- A ] ;
  }.

  Class TypingProperties :=
  {
    ty_wk {Γ Δ t A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t : A] -> [Δ |- t⟨ρ⟩ : A⟨ρ⟩] ;
    ty_var {Γ} {n decl} :
      [   |- Γ ] ->
      in_ctx Γ n decl ->
      [ Γ |- tRel n : decl ] ;
    ty_prod {Γ} {gr A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- tProd gr A B : U ] ;
    ty_lam {Γ}  {gr A B t} :
        [ Γ |- A ] ->
        [ Γ ,, A |- t : B ] ->
        [ Γ |- tLambda gr A t : tProd gr A B] ;
    ty_app {Γ}  {gr f a A B} :
        [ Γ |- f : tProd gr A B ] ->
        [ Γ |- a : A ] ->
        [ Γ |- tApp gr f a : B[a ..] ] ;
    ty_nat {Γ} :
        [|-Γ] ->
        [Γ |- tNat : U] ;
    ty_zero {Γ} :
        [|-Γ] ->
        [Γ |- tZero : tNat] ;
    ty_succ {Γ n} :
        [Γ |- n : tNat] ->
        [Γ |- tSucc n : tNat] ;
    ty_natElim {Γ gp gq P hz hs n} :
      [Γ ,, tNat |- P ] ->
      [Γ |- hz : P[tZero..]] ->
      [Γ |- hs : elimSuccHypTy gp gq P] ->
      [Γ |- n : tNat] ->
      [Γ |- tNatElim gp gq P hz hs n : P[n..]] ;
    ty_empty {Γ} :
        [|-Γ] ->
        [Γ |- tEmpty : U] ;
    ty_emptyElim {Γ P e} :
      [Γ ,,  tEmpty |- P ] ->
      [Γ |- e : tEmpty] ->
      [Γ |- tEmptyElim P e : P[e..]] ;
    ty_sig {Γ} {gr A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- tSig gr A B : U ] ;
    ty_pair {Γ} {gr A B a b} :
        [ Γ |- A ] ->
        [Γ ,, A |- B ] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- tPair gr A B a b : tSig gr A B] ;
    ty_fst {Γ gr A B p} :
        [Γ |- p : tSig gr A B] ->
        [Γ |- tFst gr p : A] ;
    ty_snd {Γ gr A B p} :
        [Γ |- p : tSig gr A B] ->
        [Γ |- tSnd gr p : B[(tFst gr p)..]] ;
    ty_Id {Γ} {A x y} :
      [Γ |- A : U] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- tId A x y : U] ;
    ty_refl {Γ A x y p} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- p : tPrf (tEq A x y)] ->
      [Γ |- tRefl A x y p : tId A x y] ;
    ty_IdElim {Γ A x P hr y e} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[(reflAt A x) .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- e : tId A x y] ->
      [Γ |- tIdElim A x P hr y e : P[e .: y..]];
    ty_sigW {Γ} {gr A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- tSigW gr A B : U ] ;
    ty_pairW {Γ} {gr A B a b} :
        [ Γ |- A ] ->
        [Γ ,, A |- B ] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- tPairW gr A B a b : tSigW gr A B] ;
    ty_prodRec {Γ r gr A B C t u} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ,, tSigW gr A B |- C] ->
        [Γ |- t : tSigW gr A B] ->
        [Γ,, A,, B |- u : prodRecMotive gr A B C] ->
        [Γ |- tProdRec r gr C t u : C[t..]] ;
    ty_list {Γ} {A} :
        [Γ |- A : U] ->
        [Γ |- tList A : U] ;
    ty_nil {Γ} {A} :
        [Γ |- A] ->
        [Γ |- tNil A : tList A] ;
    ty_cons {Γ} {A hd tl} :
        [Γ |- A] ->
        [Γ |- hd : A] ->
        [Γ |- tl : tList A] ->
        [Γ |- tCons A hd tl : tList A] ;
    ty_listElim {Γ gp gq gr A P hn hc l} :
        [Γ |- A] ->
        [Γ,, tList A |- P] ->
        [Γ |- hn : P[(tNil A)..]] ->
        [Γ |- hc : elimConsHypTy gp gq gr A P] ->
        [Γ |- l : tList A] ->
        [Γ |- tListElim gp gq gr A P hn hc l : P[l..]] ;
    ty_prf {Γ} {P} :
        [Γ |- P : tProp] ->
        [Γ |- tPrf P : U] ;
    ty_pall {Γ} {A B} :
        [Γ |- A] ->
        [Γ,, A |- B : tProp] ->
        [Γ |- tPall A B : tProp] ;
    ty_plam {Γ} {A B t} :
        [Γ |- A] ->
        [Γ,, A |- B : tProp] ->
        [Γ,, A |- t : tPrf B] ->
        [Γ |- tPlam A t : tPrf (tPall A B)] ;
    ty_papp {Γ} {f a A B} :
        [Γ |- A] ->
        [Γ,, A |- B : tProp] ->
        [Γ |- f : tPrf (tPall A B)] ->
        [Γ |- a : A] ->
        [Γ |- tPapp f a : tPrf B[a..]] ;
    ty_pabsurd {Γ} {A e} :
        [Γ |- A] ->
        [Γ |- e : tPrf pFalse] ->
        [Γ |- tPAbsurd A e : A] ;
    ty_exp {Γ t A A'} : [Γ |- t : A'] -> [Γ |- A ⤳* A'] -> [Γ |- t : A] ;
    ty_conv {Γ t A A'} : [Γ |- t : A'] -> [Γ |- A' ≅ A] -> [Γ |- t : A] ;
    (** Stage OB: observational equality. *)
    ty_eq {Γ A a b} :
      [Γ |- A] ->
      [Γ |- a : A] ->
      [Γ |- b : A] ->
      [Γ |- tEq A a b : tProp] ;
    ty_eqty {Γ A B} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- tEqTy A B : tProp] ;
    ty_eqrefl {Γ A a} :
      [Γ |- A] ->
      [Γ |- a : A] ->
      [Γ |- tEqRefl A a : tPrf (tEq A a a)] ;
    ty_eqtyrefl {Γ A} :
      [Γ |- A] ->
      [Γ |- tEqTyRefl A : tPrf (tEqTy A A)] ;
    ty_eqtransp {Γ A a P b e d} :
      [Γ |- A] ->
      [Γ |- a : A] ->
      [Γ,, A |- P : tProp] ->
      [Γ |- b : A] ->
      [Γ |- e : tPrf (tEq A a b)] ->
      [Γ |- d : tPrf P[a..]] ->
      [Γ |- tEqTransp A a P b e d : tPrf P[b..]] ;
    ty_cast {Γ A B e t} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t : A] ->
      [Γ |- tCast A B e t : B] ;
    (** Stage OB: the type of a proof follows its proposition along reduction.  Casts reduce their
      type arguments, and the proof they carry must then be typed at the reduced equality; there is
      no generic congruence for [tEqTy] (it is not a weak-head normal form), so this is the form in
      which the typing instances provide the conversion [tPrf P ≅ tPrf P']. *)
    ty_prf_red {Γ e P P'} :
      [Γ |- e : tPrf P] ->
      [Γ |- P ⤳* P' : tProp] ->
      [Γ |- e : tPrf P'] ;
  }.

  Class ConvTypeProperties :=
  {
    convty_term {Γ A B} : [Γ |- A ≅ B : U] -> [Γ |- A ≅ B] ;
    convty_equiv {Γ} :: PER (conv_type Γ) ;
    convty_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A ≅ B] -> [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩] ;
    convty_exp {Γ A A' B B'} :
      [Γ |- A ⤳* A'] -> [Γ |- B ⤳* B'] ->
      [Γ |- A' ≅ B'] -> [Γ |- A ≅ B] ;
    convty_uni {Γ} :
      [|- Γ] -> [Γ |- U ≅ U] ;
    convty_prod {Γ gr A A' B B'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] ->
      [Γ |- tProd gr A B ≅ tProd gr A' B'] ;
    convty_sig {Γ gr A A' B B'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] ->
      [Γ |- tSig gr A B ≅ tSig gr A' B'] ;
    convty_Id {Γ A A' x x' y y'} :
      (* [Γ |- A] -> ?  *)
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- tId A x y ≅ tId A' x' y' ] ;
    convty_sigW {Γ gr A A' B B'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ;
    convty_list {Γ A A'} :
      [Γ |- A ≅ A'] ->
      [Γ |- tList A ≅ tList A'] ;
    convty_propsort {Γ} :
      [|- Γ] -> [Γ |- tProp ≅ tProp] ;
  }.

  Class ConvTermProperties :=
  {
    convtm_equiv {Γ A} :: PER (conv_term Γ A) ;
    convtm_conv {Γ t u A A'} : [Γ |- t ≅ u : A] -> [Γ |- A ≅ A'] -> [Γ |- t ≅ u : A'] ;
    convtm_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ≅ u : A] -> [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩] ;
    convtm_exp {Γ A t t' u u'} :
      [Γ |- t ⤳* t' : A] -> [Γ |- u ⤳* u' : A] ->
      [Γ |- A] -> [Γ |- t' : A] -> [Γ |- u' : A] ->
      [Γ |- A ≅ A] -> [Γ |- t' ≅ u' : A] -> [Γ |- t ≅ u : A] ;
    convtm_convneu {Γ n n' A} :
      isPosType A ->
      [Γ |- n ~ n' : A] -> [Γ |- n ≅ n' : A] ;
    convtm_prod {Γ gr A A' B B'} :
      [Γ |- A : U] ->
      [Γ |- A ≅ A' : U] -> [Γ,, A |- B ≅ B' : U] ->
      [Γ |- tProd gr A B ≅ tProd gr A' B' : U] ;
    convtm_sig {Γ gr A A' B B'} :
      [Γ |- A : U] ->
      [Γ |- A ≅ A' : U] -> [Γ,, A |- B ≅ B' : U] ->
      [Γ |- tSig gr A B ≅ tSig gr A' B' : U] ;
    convtm_eta {Γ gr f g A B} :
      [ Γ |- A ] ->
      [ Γ,, A |- B ] ->
      [ Γ |- f : tProd gr A B ] ->
      isWfFun Γ gr A B f ->
      [ Γ |- g : tProd gr A B ] ->
      isWfFun Γ gr A B g ->
      [ Γ ,, A |- eta_expand gr f ≅ eta_expand gr g : B ] ->
      [ Γ |- f ≅ g : tProd gr A B ] ;
    convtm_nat {Γ} :
      [|-Γ] -> [Γ |- tNat ≅ tNat : U] ;
    convtm_zero {Γ} :
      [|-Γ] -> [Γ |- tZero ≅ tZero : tNat] ;
    convtm_succ {Γ} {n n'} :
        [Γ |- n ≅ n' : tNat] ->
        [Γ |- tSucc n ≅ tSucc n' : tNat] ;
    convtm_eta_sig {Γ gr p p' A B} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- p : tSig gr A B] ->
      isWfPair Γ gr A B p ->
      [Γ |- p' : tSig gr A B] ->
      isWfPair Γ gr A B p' ->
      [Γ |- tFst gr p ≅ tFst gr p' : A] ->
      [Γ |- tSnd gr p ≅ tSnd gr p' : B[(tFst gr p)..]] ->
      [Γ |- p ≅ p' : tSig gr A B] ;
    convtm_empty {Γ} :
      [|-Γ] -> [Γ |- tEmpty ≅ tEmpty : U] ;
    convtm_Id {Γ A A' x x' y y'} :
      (* [Γ |- A] -> ?  *)
      [Γ |- A ≅ A' : U] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- tId A x y ≅ tId A' x' y' : U ] ;
    convtm_refl {Γ A A' x x' y y' p p'} :
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- p : tPrf (tEq A x y)] ->
      [Γ |- p' : tPrf (tEq A' x' y')] ->
      [Γ |- tRefl A x y p ≅ tRefl A' x' y' p' : tId A x y] ;
    convtm_sigW {Γ gr A A' B B'} :
      [Γ |- A : U] ->
      [Γ |- A ≅ A' : U] -> [Γ,, A |- B ≅ B' : U] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B' : U] ;
    convtm_pairW {Γ gr A A' B B' a a' b b'} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- A'] ->
      [Γ,, A' |- B'] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- b ≅ b' : B[a..]] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- a' : A'] ->
      [Γ |- b' : B'[a'..]] ->
      [Γ |- tPairW gr A B a b ≅ tPairW gr A' B' a' b' : tSigW gr A B] ;
    convtm_list {Γ A A'} :
      [Γ |- A ≅ A' : U] ->
      [Γ |- tList A ≅ tList A' : U] ;
    convtm_nil {Γ A A'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- tNil A ≅ tNil A' : tList A] ;
    convtm_cons {Γ A A' hd hd' tl tl'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- hd ≅ hd' : A] ->
      [Γ |- tl ≅ tl' : tList A] ->
      [Γ |- tCons A hd tl ≅ tCons A' hd' tl' : tList A] ;
    convtm_prf {Γ P P'} :
      [Γ |- P ≅ P' : tProp] ->
      [Γ |- tPrf P ≅ tPrf P' : U] ;
    convtm_pall {Γ A A' B B'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ,, A |- B ≅ B' : tProp] ->
      [Γ |- tPall A B ≅ tPall A' B' : tProp] ;
    (** Definitional proof irrelevance, at weak-head normal proofs: the logical relation only
      relates the weak-head normal forms of proofs, and the normalisation instance (where typing
      is trivial and conversion means normalising) validates only this form. A neutral proof
      comes with its neutral self-conversion: the algorithmic instance records it, so that
      algorithmic conversion still determines the deep normal form of neutral proofs. *)
    convtm_irrelevance {Γ P t u} :
      [Γ |- P : tProp] ->
      [Γ |- t : tPrf P] ->
      [Γ |- u : tPrf P] ->
      whnf t -> whnf u ->
      (whne t -> [Γ |- t ~ t : tPrf P]) ->
      (whne u -> [Γ |- u ~ u : tPrf P]) ->
      [Γ |- t ≅ u : tPrf P] ;
  }.

  Class ConvNeuProperties :=
  {
    convneu_equiv {Γ A} :: PER (conv_neu_ty Γ A) ;
    convneu_conv {Γ t u A A'} : [Γ |- t ~ u : A] -> [Γ |- A ≅ A'] -> [Γ |- t ~ u : A'] ;
    convneu_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ~ u : A] -> [Δ |- t⟨ρ⟩ ~ u⟨ρ⟩ : A⟨ρ⟩] ;
    convneu_whne {Γ A t u} : [Γ |- t ~ u : A] -> whne t;
    convneu_var {Γ n A} :
      [Γ |- tRel n : A] -> [Γ |- tRel n ~ tRel n : A] ;
    convneu_app {Γ gr f g t u A B} :
      [ Γ |- f ~ g : tProd gr A B ] ->
      [ Γ |- t ≅ u : A ] ->
      [ Γ |- tApp gr f t ~ tApp gr g u : B[t..] ] ;
    convneu_natElim {Γ gp gq P P' hz hz' hs hs' n n'} :
        [Γ ,, tNat |- P ≅ P'] ->
        [Γ |- hz ≅ hz' : P[tZero..]] ->
        [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] ->
        [Γ |- n ~ n' : tNat] ->
        [Γ |- tNatElim gp gq P hz hs n ~ tNatElim gp gq P' hz' hs' n' : P[n..]] ;
    convneu_emptyElim {Γ P P' e e'} :
        [Γ ,, tEmpty |- P ≅ P'] ->
        [Γ |- e ~ e' : tEmpty] ->
        [Γ |- tEmptyElim P e ~ tEmptyElim P' e' : P[e..]] ;
    convneu_fst {Γ gr A B p p'} :
      [Γ |- p ~ p' : tSig gr A B] ->
      [Γ |- tFst gr p ~ tFst gr p' : A] ;
    convneu_snd {Γ gr A B p p'} :
      [Γ |- p ~ p' : tSig gr A B] ->
      [Γ |- tSnd gr p ~ tSnd gr p' : B[(tFst gr p)..]] ;
    convneu_IdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
      (* Parameters well formed: required by declarative instance *)
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[(reflAt A x) .: x..]] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- e ~ e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]];
    convneu_prodRec {Γ r gr A B C C' n n' u u'} :
      (* Parameters well formed, as for [convneu_IdElim] *)
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ,, tSigW gr A B |- C ≅ C'] ->
      [Γ |- n ~ n' : tSigW gr A B] ->
      [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] ->
      [Γ |- tProdRec r gr C n u ~ tProdRec r gr C' n' u' : C[n..]] ;
    convneu_listElim {Γ gp gq gr A A' P P' hn hn' hc hc' n n'} :
      (* Parameter well formed, as for [convneu_IdElim] *)
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ,, tList A |- P ≅ P'] ->
      [Γ |- hn ≅ hn' : P[(tNil A)..]] ->
      [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P] ->
      [Γ |- n ~ n' : tList A] ->
      [Γ |- tListElim gp gq gr A P hn hc n ~ tListElim gp gq gr A' P' hn' hc' n' : P[n..]] ;
    convneu_pabsurd {Γ A A' e e'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- e : tPrf pFalse] ->
      [Γ |- e' : tPrf pFalse] ->
      [Γ |- tPAbsurd A e ~ tPAbsurd A' e' : A] ;
    (** Stage OB: stuck equalities and casts, one property per kind of neutral, and Cast-Refl on
      neutrals.  The well-formedness premises are those the declarative congruences need. *)
    convneu_eq {Γ A A' a a' b b'} :
      [Γ |- A] ->
      [Γ |- A ~ A' : U] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- b ≅ b' : A] ->
      [Γ |- tEq A a b ~ tEq A' a' b' : tProp] ;
    convneu_eqNatL {Γ a a' b b'} :
      [Γ |- a ~ a' : tNat] ->
      [Γ |- b ≅ b' : tNat] ->
      [Γ |- tEq tNat a b ~ tEq tNat a' b' : tProp] ;
    convneu_eqNatZeroR {Γ b b'} :
      [Γ |- b ~ b' : tNat] ->
      [Γ |- tEq tNat tZero b ~ tEq tNat tZero b' : tProp] ;
    convneu_eqNatSuccR {Γ m m' b b'} :
      [Γ |- m ≅ m' : tNat] ->
      [Γ |- b ~ b' : tNat] ->
      [Γ |- tEq tNat (tSucc m) b ~ tEq tNat (tSucc m') b' : tProp] ;
    convneu_eqListL {Γ A A' a a' b b'} :
      [Γ |- A] ->
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- a ~ a' : tList A] ->
      [Γ |- b ≅ b' : tList A] ->
      [Γ |- tEq (tList A) a b ~ tEq (tList A') a' b' : tProp] ;
    convneu_eqListNilR {Γ A A' A0 A0' b b'} :
      [Γ |- A] ->
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- tNil A0 ≅ tNil A0' : tList A] ->
      [Γ |- b ~ b' : tList A] ->
      [Γ |- tEq (tList A) (tNil A0) b ~ tEq (tList A') (tNil A0') b' : tProp] ;
    convneu_eqListConsR {Γ A A' A0 A0' h h' t t' b b'} :
      [Γ |- A] ->
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- tCons A0 h t ≅ tCons A0' h' t' : tList A] ->
      [Γ |- b ~ b' : tList A] ->
      [Γ |- tEq (tList A) (tCons A0 h t) b ~ tEq (tList A') (tCons A0' h' t') b' : tProp] ;
    convneu_eqSigWL {Γ gr A A' B B' a a' b b'} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- a ~ a' : tSigW gr A B] ->
      [Γ |- b ≅ b' : tSigW gr A B] ->
      [Γ |- tEq (tSigW gr A B) a b ~ tEq (tSigW gr A' B') a' b' : tProp] ;
    convneu_eqSigWR {Γ gr A A' B B' g0 g0' A0 A0' B0 B0' a1 a1' a2 a2' b b'} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- tPairW g0 A0 B0 a1 a2 ≅ tPairW g0' A0' B0' a1' a2' : tSigW gr A B] ->
      [Γ |- b ~ b' : tSigW gr A B] ->
      [Γ |- tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b
        ~ tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b' : tProp] ;
    convneu_eqTyL {Γ A A' B B'} :
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ~ A' : U] ->
      [Γ |- B ≅ B'] ->
      [Γ |- tEqTy A B ~ tEqTy A' B' : tProp] ;
    convneu_eqTyR {Γ A A' B B'} :
      isHeadType A ->
      isHeadType A' ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ~ B' : U] ->
      [Γ |- tEqTy A B ~ tEqTy A' B' : tProp] ;
    convneu_castL {Γ A A' B B' e e' t t'} :
      whne (tCast A B e t) ->
      whne (tCast A' B' e' t') ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ~ A' : U] ->
      [Γ |- B ≅ B'] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ~ t' : A] ->
      [Γ |- tCast A B e t ~ tCast A' B' e' t' : B] ;
    convneu_castR {Γ A A' B B' e e' t t'} :
      isHeadType A ->
      isHeadType A' ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ~ B' : U] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ≅ t' : A] ->
      [Γ |- tCast A B e t ~ tCast A' B' e' t' : B] ;
    convneu_castHead {Γ A A' B B' e e' t t'} :
      isHeadType A ->
      isHeadType B ->
      head_eqb A B = false ->
      isHeadType A' ->
      isHeadType B' ->
      head_eqb A' B' = false ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ≅ t' : A] ->
      [Γ |- tCast A B e t ~ tCast A' B' e' t' : B] ;
    convneu_castSigW {Γ gr A A' B B' C C' D D' e e' t t'} :
      [Γ |- tSigW gr A B] ->
      [Γ |- tSigW gr C D] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- tSigW gr C D ≅ tSigW gr C' D'] ->
      [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr C D))] ->
      [Γ |- e' : tPrf (tEqTy (tSigW gr A' B') (tSigW gr C' D'))] ->
      [Γ |- t ~ t' : tSigW gr A B] ->
      [Γ |- tCast (tSigW gr A B) (tSigW gr C D) e t
        ~ tCast (tSigW gr A' B') (tSigW gr C' D') e' t' : tSigW gr C D] ;
    convneu_castList {Γ A A' C C' e e' t t'} :
      [Γ |- tList A] ->
      [Γ |- tList C] ->
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- tList C ≅ tList C'] ->
      [Γ |- e : tPrf (tEqTy (tList A) (tList C))] ->
      [Γ |- e' : tPrf (tEqTy (tList A') (tList C'))] ->
      [Γ |- t ~ t' : tList A] ->
      [Γ |- tCast (tList A) (tList C) e t ~ tCast (tList A') (tList C') e' t' : tList C] ;
    convneu_castId {Γ A A' x x' y y' C C' u u' v v' e e' t t'} :
      [Γ |- tId A x y] ->
      [Γ |- tId C u v] ->
      [Γ |- tId A x y ≅ tId A' x' y'] ->
      [Γ |- tId C u v ≅ tId C' u' v'] ->
      [Γ |- e : tPrf (tEqTy (tId A x y) (tId C u v))] ->
      [Γ |- e' : tPrf (tEqTy (tId A' x' y') (tId C' u' v'))] ->
      [Γ |- t ~ t' : tId A x y] ->
      [Γ |- tCast (tId A x y) (tId C u v) e t ~ tCast (tId A' x' y') (tId C' u' v') e' t'
        : tId C u v] ;
    convneu_castReflL {Γ A B e t u} :
      whne (tCast A B e t) ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t : A] ->
      [Γ |- t ~ u : A] ->
      [Γ |- tCast A B e t ~ u : B] ;
    convneu_castReflR {Γ A B e t u} :
      whne (tCast A B e t) ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- A ≅ B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t : A] ->
      [Γ |- u ~ t : A] ->
      [Γ |- u ~ tCast A B e t : B] ;
  }.

  Class RedTypeProperties :=
  {
    redty_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A ⤳* B] -> [Δ |- A⟨ρ⟩ ⤳* B⟨ρ⟩] ;
    redty_sound {Γ A B} : [Γ |- A ⤳* B] -> [A ⤳* B] ;
    redty_ty_src {Γ A B} : [Γ |- A ⤳* B] -> [Γ |- A] ;
    redty_term {Γ A B} :
      [ Γ |- A ⤳* B : U] -> [Γ |- A ⤳* B ] ;
    redty_refl {Γ A} :
      [ Γ |- A] ->
      [Γ |- A ⤳* A] ;
    redty_trans {Γ} ::
      Transitive (red_ty Γ) ;
  }.

  Class RedTermProperties :=
  {
    redtm_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ⤳* u : A] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩] ;
    redtm_sound {Γ A t u} : [Γ |- t ⤳* u : A] -> [t ⤳* u] ;
    redtm_ty_src {Γ A t u} : [Γ |- t ⤳* u : A] -> [Γ |- t : A] ;
    redtm_beta {Γ gr A B t u} :
      [ Γ |- A ] ->
      [ Γ ,, A |- t : B ] ->
      [ Γ |- u : A ] ->
      [ Γ |- tApp gr (tLambda gr A t) u ⤳* t[u..] : B[u..] ] ;
    redtm_natElimZero {Γ gp gq P hz hs} :
        [Γ ,, tNat |- P ] ->
        [Γ |- hz : P[tZero..]] ->
        [Γ |- hs : elimSuccHypTy gp gq P] ->
        [Γ |- tNatElim gp gq P hz hs tZero ⤳* hz : P[tZero..]] ;
    redtm_natElimSucc {Γ gp gq P hz hs n} :
        [Γ ,, tNat |- P ] ->
        [Γ |- hz : P[tZero..]] ->
        [Γ |- hs : elimSuccHypTy gp gq P] ->
        [Γ |- n : tNat] ->
        [Γ |- tNatElim gp gq P hz hs (tSucc n) ⤳* tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n) : P[(tSucc n)..]] ;
    redtm_app {Γ gr A B f f' t} :
      [ Γ |- f ⤳* f' : tProd gr A B ] ->
      [ Γ |- t : A ] ->
      [ Γ |- tApp gr f t ⤳* tApp gr f' t : B[t..] ];
    redtm_natelim {Γ gp gq P hz hs n n'} :
      [ Γ,, tNat |- P ] ->
      [ Γ |- hz : P[tZero..] ] ->
      [ Γ |- hs : elimSuccHypTy gp gq P ] ->
      [ Γ |- n ⤳* n' : tNat ] ->
      [ Γ |- tNatElim gp gq P hz hs n ⤳* tNatElim gp gq P hz hs n' : P[n..] ];
    redtm_emptyelim {Γ P n n'} :
      [ Γ,, tEmpty |- P ] ->
      [ Γ |- n ⤳* n' : tEmpty ] ->
      [ Γ |- tEmptyElim P n ⤳* tEmptyElim P n' : P[n..] ];
    redtm_fst_beta {Γ gr A B a b} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- tFst gr (tPair gr A B a b) ⤳* a : A] ;
    redtm_fst {Γ gr A B p p'} :
      [Γ |- p ⤳* p' : tSig gr A B] ->
      [Γ |- tFst gr p ⤳* tFst gr p' : A] ;
    redtm_snd_beta {Γ gr A B a b} :
      [Γ |- A] ->
      [Γ ,, A |- B] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- tSnd gr (tPair gr A B a b) ⤳* b : B[(tFst gr (tPair gr A B a b))..]] ;
    redtm_snd {Γ gr A B p p'} :
      [Γ |- p ⤳* p' : tSig gr A B] ->
      [Γ |- tSnd gr p ⤳* tSnd gr p' : B[(tFst gr p)..]] ;
    redtm_idElimRefl {Γ A x P hr y A' x' y' p} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[(reflAt A x) .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- A'] ->
      [Γ |- x' : A] ->
      [Γ |- y' : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- p : tPrf (tEq A x y)] ->
      [Γ |- tIdElim A x P hr y (tRefl A' x' y' p) ⤳* idElimFord A x P hr y A' x' y' p
        : P[(tRefl A' x' y' p) .: y..]];
    redtm_idElim {Γ A x P hr y e e'} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
      [Γ |- hr : P[(reflAt A x) .: x..]] ->
      [Γ |- y : A] ->
      [Γ |- e ⤳* e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ⤳* tIdElim A x P hr y e' : P[e .: y..]];
    redtm_prodRecBeta {Γ r gr A B C A' B' a b u} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ,, tSigW gr A B |- C] ->
      [Γ |- A'] ->
      [Γ,, A' |- B'] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- a : A'] ->
      [Γ |- b : B'[a..]] ->
      [Γ,, A,, B |- u : prodRecMotive gr A B C] ->
      [Γ |- tProdRec r gr C (tPairW gr A' B' a b) u ⤳* u[b .: a..] : C[(tPairW gr A' B' a b)..]] ;
    redtm_prodRec {Γ r gr A B C t t' u} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ,, tSigW gr A B |- C] ->
      [Γ |- t ⤳* t' : tSigW gr A B] ->
      [Γ,, A,, B |- u : prodRecMotive gr A B C] ->
      [Γ |- tProdRec r gr C t u ⤳* tProdRec r gr C t' u : C[t..]] ;
    redtm_listElimNil {Γ gp gq gr A P hn hc A'} :
      [Γ |- A] ->
      [Γ,, tList A |- P] ->
      [Γ |- hn : P[(tNil A)..]] ->
      [Γ |- hc : elimConsHypTy gp gq gr A P] ->
      [Γ |- A'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- tListElim gp gq gr A P hn hc (tNil A') ⤳* hn : P[(tNil A')..]] ;
    redtm_listElimCons {Γ gp gq gr A P hn hc A' hd tl} :
      [Γ |- A] ->
      [Γ,, tList A |- P] ->
      [Γ |- hn : P[(tNil A)..]] ->
      [Γ |- hc : elimConsHypTy gp gq gr A P] ->
      [Γ |- A'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- hd : A] ->
      [Γ |- tl : tList A] ->
      [Γ |- tListElim gp gq gr A P hn hc (tCons A' hd tl) ⤳*
        tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl) : P[(tCons A' hd tl)..]] ;
    redtm_listElim {Γ gp gq gr A P hn hc l l'} :
      [Γ |- A] ->
      [Γ,, tList A |- P] ->
      [Γ |- hn : P[(tNil A)..]] ->
      [Γ |- hc : elimConsHypTy gp gq gr A P] ->
      [Γ |- l ⤳* l' : tList A] ->
      [Γ |- tListElim gp gq gr A P hn hc l ⤳* tListElim gp gq gr A P hn hc l' : P[l..]] ;
    redtm_conv {Γ t u A A'} :
      [Γ |- t ⤳* u : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- t ⤳* u : A'] ;
    redtm_refl {Γ A t } :
      [ Γ |- t : A] ->
      [Γ |- t ⤳* t : A] ;
    redtm_trans {Γ A} ::
      Transitive (red_tm Γ A) ;
    (** Stage OB: reduction of [tEq]. *)
    redtm_eq {Γ A A' a b} :
      [Γ |- A ⤳* A'] ->
      [Γ |- a : A] ->
      [Γ |- b : A] ->
      [Γ |- tEq A a b ⤳* tEq A' a b : tProp] ;
    redtm_eqUniv {Γ a b} :
      [Γ |- a : U] ->
      [Γ |- b : U] ->
      [Γ |- tEq U a b ⤳* tEqTy a b : tProp] ;
    redtm_eqProp {Γ a b} :
      [Γ |- a : tProp] ->
      [Γ |- b : tProp] ->
      [Γ |- tEq tProp a b ⤳* pIff a b : tProp] ;
    redtm_eqPrf {Γ P a b} :
      [Γ |- P : tProp] ->
      [Γ |- a : tPrf P] ->
      [Γ |- b : tPrf P] ->
      [Γ |- tEq (tPrf P) a b ⤳* pTrue : tProp] ;
    redtm_eqEmpty {Γ a b} :
      [Γ |- a : tEmpty] ->
      [Γ |- b : tEmpty] ->
      [Γ |- tEq tEmpty a b ⤳* pTrue : tProp] ;
    redtm_eqId {Γ A x y a b} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- a : tId A x y] ->
      [Γ |- b : tId A x y] ->
      [Γ |- tEq (tId A x y) a b ⤳* pTrue : tProp] ;
    redtm_eqPi {Γ gr A B f g} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- f : tProd gr A B] ->
      [Γ |- g : tProd gr A B] ->
      [Γ |- tEq (tProd gr A B) f g ⤳* eqPi gr A B f g : tProp] ;
    redtm_eqSig {Γ gr A B u v} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- u : tSig gr A B] ->
      [Γ |- v : tSig gr A B] ->
      [Γ |- tEq (tSig gr A B) u v ⤳* eqSigLike A B (tFst gr u) (tSnd gr u) (tFst gr v) (tSnd gr v)
        : tProp] ;
    redtm_eqNatL {Γ a a' b} :
      [Γ |- a ⤳* a' : tNat] ->
      [Γ |- b : tNat] ->
      [Γ |- tEq tNat a b ⤳* tEq tNat a' b : tProp] ;
    redtm_eqNatZeroR {Γ b b'} :
      [Γ |- b ⤳* b' : tNat] ->
      [Γ |- tEq tNat tZero b ⤳* tEq tNat tZero b' : tProp] ;
    redtm_eqNatSuccR {Γ m b b'} :
      [Γ |- m : tNat] ->
      [Γ |- b ⤳* b' : tNat] ->
      [Γ |- tEq tNat (tSucc m) b ⤳* tEq tNat (tSucc m) b' : tProp] ;
    redtm_eqNatZZ {Γ} :
      [|- Γ] ->
      [Γ |- tEq tNat tZero tZero ⤳* pTrue : tProp] ;
    redtm_eqNatZS {Γ n} :
      [Γ |- n : tNat] ->
      [Γ |- tEq tNat tZero (tSucc n) ⤳* pFalse : tProp] ;
    redtm_eqNatSZ {Γ m} :
      [Γ |- m : tNat] ->
      [Γ |- tEq tNat (tSucc m) tZero ⤳* pFalse : tProp] ;
    redtm_eqNatSS {Γ m n} :
      [Γ |- m : tNat] ->
      [Γ |- n : tNat] ->
      [Γ |- tEq tNat (tSucc m) (tSucc n) ⤳* tEq tNat m n : tProp] ;
    redtm_eqListL {Γ A a a' b} :
      [Γ |- A] ->
      [Γ |- a ⤳* a' : tList A] ->
      [Γ |- b : tList A] ->
      [Γ |- tEq (tList A) a b ⤳* tEq (tList A) a' b : tProp] ;
    redtm_eqListNilR {Γ A A0 b b'} :
      [Γ |- A] ->
      [Γ |- tNil A0 : tList A] ->
      [Γ |- b ⤳* b' : tList A] ->
      [Γ |- tEq (tList A) (tNil A0) b ⤳* tEq (tList A) (tNil A0) b' : tProp] ;
    redtm_eqListConsR {Γ A A0 h t b b'} :
      [Γ |- A] ->
      [Γ |- tCons A0 h t : tList A] ->
      [Γ |- b ⤳* b' : tList A] ->
      [Γ |- tEq (tList A) (tCons A0 h t) b ⤳* tEq (tList A) (tCons A0 h t) b' : tProp] ;
    redtm_eqListNN {Γ A A1 A2} :
      [Γ |- A] ->
      [Γ |- tNil A1 : tList A] ->
      [Γ |- tNil A2 : tList A] ->
      [Γ |- tEq (tList A) (tNil A1) (tNil A2) ⤳* pTrue : tProp] ;
    redtm_eqListNC {Γ A A1 A2 h t} :
      [Γ |- A] ->
      [Γ |- tNil A1 : tList A] ->
      [Γ |- tCons A2 h t : tList A] ->
      [Γ |- tEq (tList A) (tNil A1) (tCons A2 h t) ⤳* pFalse : tProp] ;
    redtm_eqListCN {Γ A A1 A2 h t} :
      [Γ |- A] ->
      [Γ |- tCons A1 h t : tList A] ->
      [Γ |- tNil A2 : tList A] ->
      [Γ |- tEq (tList A) (tCons A1 h t) (tNil A2) ⤳* pFalse : tProp] ;
    redtm_eqListCC {Γ A A1 A2 h t h' t'} :
      [Γ |- A] ->
      [Γ |- A1] ->
      [Γ |- A ≅ A1] ->
      [Γ |- h : A] ->
      [Γ |- t : tList A] ->
      [Γ |- A2] ->
      [Γ |- A ≅ A2] ->
      [Γ |- h' : A] ->
      [Γ |- t' : tList A] ->
      [Γ |- tEq (tList A) (tCons A1 h t) (tCons A2 h' t') ⤳* pAnd (tEq A h h') (tEq (tList A) t t')
        : tProp] ;
    redtm_eqSigWL {Γ gr A B a a' b} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- a ⤳* a' : tSigW gr A B] ->
      [Γ |- b : tSigW gr A B] ->
      [Γ |- tEq (tSigW gr A B) a b ⤳* tEq (tSigW gr A B) a' b : tProp] ;
    redtm_eqSigWR {Γ gr A B g0 A0 B0 a1 a2 b b'} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- tPairW g0 A0 B0 a1 a2 : tSigW gr A B] ->
      [Γ |- b ⤳* b' : tSigW gr A B] ->
      [Γ |- tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b
        ⤳* tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b' : tProp] ;
    redtm_eqSigWPair {Γ gr A B A1 B1 a1 a2 A2 B2 b1 b2} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- A1] ->
      [Γ,, A1 |- B1] ->
      [Γ |- A2] ->
      [Γ,, A2 |- B2] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A1 B1] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A2 B2] ->
      [Γ |- a1 : A] ->
      [Γ |- a2 : B[a1..]] ->
      [Γ |- a1 : A1] ->
      [Γ |- a2 : B1[a1..]] ->
      [Γ |- b1 : A] ->
      [Γ |- b2 : B[b1..]] ->
      [Γ |- b1 : A2] ->
      [Γ |- b2 : B2[b1..]] ->
      [Γ |- tEq (tSigW gr A B) (tPairW gr A1 B1 a1 a2) (tPairW gr A2 B2 b1 b2)
        ⤳* eqSigLike A B a1 a2 b1 b2 : tProp] ;
    (** Stage OB: reduction of [tEqTy]. *)
    redtm_eqTyL {Γ A A' B} :
      [Γ |- A ⤳* A'] ->
      [Γ |- B] ->
      [Γ |- tEqTy A B ⤳* tEqTy A' B : tProp] ;
    redtm_eqTyR {Γ A B B'} :
      isHeadType A ->
      [Γ |- A] ->
      [Γ |- B ⤳* B'] ->
      [Γ |- tEqTy A B ⤳* tEqTy A B' : tProp] ;
    redtm_eqTyHead {Γ A B} :
      isHeadType A ->
      isHeadType B ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- tEqTy A B ⤳* eqTyRed A B : tProp] ;
    (** Stage OB: reduction of [tCast]. *)
    redtm_castL {Γ A A' B e t} :
      [Γ |- A ⤳* A'] ->
      [Γ |- B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t : A] ->
      [Γ |- tCast A B e t ⤳* tCast A' B e t : B] ;
    redtm_castR {Γ A B B' e t} :
      isType A ->
      [Γ |- A] ->
      [Γ |- B ⤳* B'] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t : A] ->
      [Γ |- tCast A B e t ⤳* tCast A B' e t : B] ;
    redtm_castNe {Γ A B e t t'} :
      whne A ->
      isType B ->
      [Γ |- A] ->
      [Γ |- B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t ⤳* t' : A] ->
      [Γ |- tCast A B e t ⤳* tCast A B e t' : B] ;
    redtm_castUniv {Γ e t} :
      [Γ |- e : tPrf (tEqTy U U)] ->
      [Γ |- t : U] ->
      [Γ |- tCast U U e t ⤳* t : U] ;
    redtm_castNat {Γ e t} :
      [Γ |- e : tPrf (tEqTy tNat tNat)] ->
      [Γ |- t : tNat] ->
      [Γ |- tCast tNat tNat e t ⤳* t : tNat] ;
    redtm_castEmpty {Γ e t} :
      [Γ |- e : tPrf (tEqTy tEmpty tEmpty)] ->
      [Γ |- t : tEmpty] ->
      [Γ |- tCast tEmpty tEmpty e t ⤳* t : tEmpty] ;
    redtm_castProp {Γ e t} :
      [Γ |- e : tPrf (tEqTy tProp tProp)] ->
      [Γ |- t : tProp] ->
      [Γ |- tCast tProp tProp e t ⤳* t : tProp] ;
    redtm_castPrf {Γ P Q e t} :
      [Γ |- P : tProp] ->
      [Γ |- Q : tProp] ->
      [Γ |- e : tPrf (tEqTy (tPrf P) (tPrf Q))] ->
      [Γ |- t : tPrf P] ->
      [Γ |- tPapp (pFst (pImp P Q) (pImp Q P) e) t : tPrf Q] ->
      [Γ |- tCast (tPrf P) (tPrf Q) e t ⤳* tPapp (pFst (pImp P Q) (pImp Q P) e) t : tPrf Q] ;
    redtm_castPi {Γ gr A B A' B' e f} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- A'] ->
      [Γ,, A' |- B'] ->
      [Γ |- e : tPrf (tEqTy (tProd gr A B) (tProd gr A' B'))] ->
      [Γ |- f : tProd gr A B] ->
      [Γ |- tCast (tProd gr A B) (tProd gr A' B') e f ⤳* castPi gr A B A' B' e f : tProd gr A' B'] ;
    redtm_castSig {Γ gr A B A' B' e t} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- A'] ->
      [Γ,, A' |- B'] ->
      [Γ |- e : tPrf (tEqTy (tSig gr A B) (tSig gr A' B'))] ->
      [Γ |- t : tSig gr A B] ->
      [Γ |- tCast (tSig gr A B) (tSig gr A' B') e t ⤳* castSig gr A B A' B' e t : tSig gr A' B'] ;
    redtm_castSigWSubst {Γ gr A B A' B' e t t'} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- A'] ->
      [Γ,, A' |- B'] ->
      [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr A' B'))] ->
      [Γ |- t ⤳* t' : tSigW gr A B] ->
      [Γ |- tCast (tSigW gr A B) (tSigW gr A' B') e t ⤳* tCast (tSigW gr A B) (tSigW gr A' B') e t'
        : tSigW gr A' B'] ;
    redtm_castSigWPair {Γ gr A B A' B' e A0 B0 a b} :
      [Γ |- A] ->
      [Γ,, A |- B] ->
      [Γ |- A'] ->
      [Γ,, A' |- B'] ->
      [Γ |- A0] ->
      [Γ,, A0 |- B0] ->
      [Γ |- tSigW gr A B ≅ tSigW gr A0 B0] ->
      [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr A' B'))] ->
      [Γ |- a : A] ->
      [Γ |- b : B[a..]] ->
      [Γ |- a : A0] ->
      [Γ |- b : B0[a..]] ->
      [Γ |- tCast (tSigW gr A B) (tSigW gr A' B') e (tPairW gr A0 B0 a b) ⤳* castSigW gr A B A' B' e a b
        : tSigW gr A' B'] ;
    redtm_castListSubst {Γ A A' e t t'} :
      [Γ |- A] ->
      [Γ |- A'] ->
      [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] ->
      [Γ |- t ⤳* t' : tList A] ->
      [Γ |- tCast (tList A) (tList A') e t ⤳* tCast (tList A) (tList A') e t' : tList A'] ;
    redtm_castListNil {Γ A A' e A0} :
      [Γ |- A] ->
      [Γ |- A'] ->
      [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] ->
      [Γ |- A0] ->
      [Γ |- A ≅ A0] ->
      [Γ |- tCast (tList A) (tList A') e (tNil A0) ⤳* tNil A' : tList A'] ;
    redtm_castListCons {Γ A A' e A0 h tl} :
      [Γ |- A] ->
      [Γ |- A'] ->
      [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] ->
      [Γ |- A0] ->
      [Γ |- A ≅ A0] ->
      [Γ |- h : A] ->
      [Γ |- tl : tList A] ->
      [Γ |- tCast (tList A) (tList A') e (tCons A0 h tl)
        ⤳* tCons A' (tCast A A' e h) (tCast (tList A) (tList A') e tl) : tList A'] ;
    redtm_castIdSubst {Γ A x y A' x' y' e t t'} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- A'] ->
      [Γ |- x' : A'] ->
      [Γ |- y' : A'] ->
      [Γ |- e : tPrf (tEqTy (tId A x y) (tId A' x' y'))] ->
      [Γ |- t ⤳* t' : tId A x y] ->
      [Γ |- tCast (tId A x y) (tId A' x' y') e t ⤳* tCast (tId A x y) (tId A' x' y') e t'
        : tId A' x' y'] ;
    redtm_castIdRefl {Γ A x y A' x' y' e A0 x0 y0 p} :
      [Γ |- A] ->
      [Γ |- x : A] ->
      [Γ |- y : A] ->
      [Γ |- A'] ->
      [Γ |- x' : A'] ->
      [Γ |- y' : A'] ->
      [Γ |- e : tPrf (tEqTy (tId A x y) (tId A' x' y'))] ->
      [Γ |- A0] ->
      [Γ |- x0 : A] ->
      [Γ |- y0 : A] ->
      [Γ |- A ≅ A0] ->
      [Γ |- x ≅ x0 : A] ->
      [Γ |- y ≅ y0 : A] ->
      [Γ |- p : tPrf (tEq A x y)] ->
      [Γ |- tCast (tId A x y) (tId A' x' y') e (tRefl A0 x0 y0 p)
        ⤳* tRefl A' x' y' (castIdProof A x y A' x' y' e p) : tId A' x' y'] ;
  }.

End GenericTyping.

(** This class bundles together the various predicate and relations, and their
properties all together. Most of the logical relation is constructed over an
abstract instance of this class. *)

Class GenericTypingProperties `(ta : tag)
  `(WfContext ta) `(WfType ta) `(Typing ta)
  `(ConvType ta) `(ConvTerm ta) `(ConvNeuConv ta)
  `(RedType ta) `(RedTerm ta)
:=
{
  wfc_prop :: WfContextProperties ;
  wfty_prop :: WfTypeProperties ;
  typ_prop :: TypingProperties ;
  convty_prop :: ConvTypeProperties ;
  convtm_prop :: ConvTermProperties ;
  convne_prop :: ConvNeuProperties ;
  redty_prop :: RedTypeProperties ;
  redtm_prop :: RedTermProperties ;
}.

(** Hints for gen_typing *)
(* Priority 0 *)
#[export] Hint Resolve wfc_wft wfc_ty wfc_convty wfc_convtm wfc_redty wfc_redtm : gen_typing.
(* Priority 2 *)
#[export] Hint Resolve wfc_nil wfc_cons | 2 : gen_typing.
#[export] Hint Resolve wft_wk wft_U wft_prod wft_sig wft_Id wft_sigW wft_list wft_propsort | 2 : gen_typing.
#[export] Hint Resolve ty_wk ty_var ty_prod ty_lam ty_app ty_nat ty_empty ty_zero ty_succ ty_natElim ty_emptyElim ty_sig ty_pair ty_fst ty_snd ty_Id ty_refl ty_IdElim ty_sigW ty_pairW ty_prodRec ty_list ty_nil ty_cons ty_listElim ty_prf ty_pall ty_plam ty_papp ty_pabsurd ty_eq ty_eqty ty_eqrefl ty_eqtyrefl ty_eqtransp ty_cast | 2 : gen_typing.
#[export] Hint Resolve convty_wk convty_uni convty_prod convty_sig convty_Id convty_sigW convty_list convty_propsort | 2 : gen_typing.
#[export] Hint Resolve convtm_wk convtm_prod convtm_sig convtm_eta convtm_nat convtm_empty convtm_zero convtm_succ convtm_eta_sig convtm_Id convtm_refl convtm_sigW convtm_pairW convtm_list convtm_nil convtm_cons convtm_prf convtm_pall | 2 : gen_typing.
#[export] Hint Resolve convneu_wk convneu_var convneu_app convneu_natElim convneu_emptyElim convneu_fst convneu_snd convneu_IdElim convneu_prodRec convneu_listElim convneu_pabsurd | 2 : gen_typing.
#[export] Hint Resolve redty_ty_src redtm_ty_src | 2 : gen_typing.
(* Priority 4 *)
#[export] Hint Resolve wft_term convty_term convtm_convneu | 4 : gen_typing.
(* Priority 6 *)
#[export] Hint Resolve ty_conv ty_exp convty_exp convtm_exp convtm_conv convneu_conv redtm_conv | 6 : gen_typing.

(** A tactic to transform applications of (untyped) renamings back to (well-typed) weakenings,
so that we can use stability by weakening. *)

Ltac renToWk0 judg :=
  lazymatch judg with
  (** Type judgement, weakening *)
  | [?X ,, ?Y |- ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X Y⟩ by apply (wk1_ren_on X Y T)
  (** Type judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?T⟨upRen_term_term ↑⟩ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  (* Type judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩  |- ?T⟨upRen_term_term _⟩ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up Y r⟩ by apply wk_up_wk1_ren_on

  (** Type conversion judgement, weakening *)
  | [?X ,, ?Y |- ?T⟨↑⟩ ≅ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X Y⟩ by apply (wk1_ren_on X Y T)
  | [?X ,, ?Y |- _ ≅ ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X Y⟩ by apply (wk1_ren_on X Y T)
  (** Type conversion judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ ≅ _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?T⟨upRen_term_term ↑⟩ ≅ _ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ ≅ ?T⟨upRen_term_term ↑⟩ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  (* Type conversion judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩  |- ?T⟨upRen_term_term _⟩ ≅ _ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up Y r⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩  |- _ ≅ ?T⟨upRen_term_term _⟩ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up Y r⟩ by apply wk_up_wk1_ren_on

  (** Term judgement, weakening *)
  | [?X ,, ?Y |- _ : ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y |- ?t⟨↑⟩ : _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 X Y⟩ by apply wk1_ren_on
  (** Term judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ : _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ : ?T⟨upRen_term_term ↑⟩ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?t⟨upRen_term_term ↑⟩ : _ ] =>
    replace t⟨upRen_term_term ↑⟩ with t⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  (** Term judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- _ : ?T⟨upRen_term_term _⟩ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up Y r⟩ by apply wk_up_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- ?t⟨upRen_term_term _⟩ : _ ] =>
    replace t⟨upRen_term_term r⟩ with t⟨wk_up Y r⟩ by apply wk_up_ren_on

  (** Term conversion judgement, weakening *)
  | [?X ,, ?Y |- _ ≅ _ : ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y |- ?t⟨↑⟩ ≅ _ : _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y |- _ ≅ ?t⟨↑⟩ : _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 X Y⟩ by apply wk1_ren_on
  (** Term conversion judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ ≅ _ : _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ ≅ _ : ?T⟨upRen_term_term ↑⟩ ] =>
    replace T⟨upRen_term_term ↑⟩ with T⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?t⟨upRen_term_term ↑⟩ ≅ _ : _ ] =>
    replace t⟨upRen_term_term ↑⟩ with t⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ ≅ ?t⟨upRen_term_term ↑⟩ : _ ] =>
    replace t⟨upRen_term_term ↑⟩ with t⟨wk_up Z (@wk1 X Y)⟩ by apply wk_up_wk1_ren_on
  (** Term conversion judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- _ ≅ _ : ?T⟨upRen_term_term _⟩ ] =>
    replace T⟨upRen_term_term r⟩ with T⟨wk_up Y r⟩ by apply wk_up_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- ?t⟨upRen_term_term _⟩ ≅ _ : _ ] =>
    replace t⟨upRen_term_term r⟩ with t⟨wk_up Y r⟩ by apply wk_up_ren_on
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- _ ≅ ?t⟨upRen_term_term _⟩ : _ ] =>
    replace t⟨upRen_term_term r⟩ with t⟨wk_up Y r⟩ by apply wk_up_ren_on


  end.

Ltac renToWk :=
  fold ren_term;
  repeat change (ren_term ?x ?y) with y⟨x⟩;
  repeat change S with ↑;
  repeat lazymatch goal with
  | [ _ : _ |- ?G] => renToWk0 G
  end.


(** ** Easy consequences of the previous properties. *)

Section GenericConsequences.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeProperties}
  `{!TypingProperties} `{!ConvTypeProperties}
  `{!ConvTermProperties} `{!ConvNeuProperties}
  `{!RedTypeProperties} `{!RedTermProperties}.

  (** *** Meta-conversion *)
  (** Similar to conversion, but using a meta-level equality rather
  than a conversion *)

  Lemma typing_meta_conv (Γ : context) (t A A' : term) :
    [Γ |- t : A] ->
    A' = A ->
    [Γ |- t : A'].
  Proof.
    now intros ? ->.
  Qed.

  Lemma convtm_meta_conv (Γ : context) (t u u' A A' : term) :
    [Γ |- t ≅ u : A] ->
    A' = A ->
    u' = u ->
    [Γ |- t ≅ u' : A'].
  Proof.
    now intros ? -> ->.
  Qed.

  Lemma convne_meta_conv (Γ : context) (t u u' A A' : term) :
    [Γ |- t ~ u : A] ->
    A' = A ->
    u' = u ->
    [Γ |- t ~ u' : A'].
  Proof.
    now intros ? -> ->.
  Qed.

  Lemma redtm_meta_conv (Γ : context) (t u u' A A' : term) :
    [Γ |- t ⤳* u : A] ->
    A' = A ->
    u' = u ->
    [Γ |- t ⤳* u' : A'].
  Proof.
    now intros ? -> ->.
  Qed.

  Lemma redtmwf_meta_conv_ty (Γ : context) (t u A A' : term) :
    [Γ |- t :⤳*: u : A] ->
    A' = A ->
    [Γ |- t :⤳*: u : A'].
  Proof.
    now intros ? ->.
  Qed.

  (** *** Properties of well-typed reduction *)

  Lemma tyr_wf_l {Γ A B} : [Γ |- A :⤳*: B] -> [Γ |- A].
  Proof.
    intros []; now eapply redty_ty_src.
  Qed.

  Lemma tmr_wf_l {Γ t u A} : [Γ |- t :⤳*: u : A] -> [Γ |- t : A].
  Proof.
    intros []; now eapply redtm_ty_src.
  Qed.

  #[local] Hint Resolve tyr_wf_l tmr_wf_l : gen_typing.
  #[local] Hint Resolve redty_wk redty_term redty_refl redtm_wk redtm_app redtm_refl | 2 : gen_typing.
  #[local] Hint Resolve redtm_beta redtm_natElimZero redtm_natElimSucc | 2 : gen_typing.
  #[local] Hint Resolve  redtm_conv | 6 : gen_typing.

  Lemma redty_red {Γ A B} :
      [Γ |- A ⤳* B] -> [ A ⤳* B ].
  Proof.
    intros ?%redty_sound.
    assumption.
  Qed.

  Lemma redtm_red {Γ t u A} :
      [Γ |- t ⤳* u : A] ->
      [t ⤳* u].
  Proof.
    intros ?%redtm_sound.
    assumption.
  Qed.

  #[local] Hint Resolve redty_red  redtm_red | 2 : gen_typing.

  Lemma redtywf_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A :⤳*: B] -> [Δ |- A⟨ρ⟩ :⤳*: B⟨ρ⟩].
  Proof.
    intros ? []; constructor; gen_typing.
  Qed.

  Lemma redtywf_red {Γ A B} : [Γ |- A :⤳*: B] -> [A ⤳* B].
  Proof.
    intros []; now eapply redty_red.
  Qed.

  Lemma redtywf_term {Γ A B} :
      [ Γ |- A :⤳*: B : U] -> [Γ |- A :⤳*: B ].
  Proof.
    intros []; constructor; gen_typing.
  Qed.

  Lemma redtywf_refl {Γ A} : [Γ |- A] -> [Γ |- A :⤳*: A].
  Proof.  constructor; gen_typing.  Qed.

  #[global]
  Instance redtywf_trans {Γ} : Transitive (TypeRedWf Γ). (* fun A B => [Γ |- A :⤳*: B] *)
  Proof.
    intros ??? [] []; unshelve econstructor; try etransitivity; tea.
  Qed.

  (** Almost all of the RedTermProperties can be derived
    for the well-formed reduction [Γ |- t :⤳*: u : A]
    but for application (which requires stability of typing under substitution). *)

  Definition redtmwf_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t :⤳*: u : A] -> [Δ |- t⟨ρ⟩ :⤳*: u⟨ρ⟩ : A⟨ρ⟩].
  Proof.  intros ? []; constructor; gen_typing. Qed.

  Definition redtmwf_red {Γ t u A} :
    [Γ |- t :⤳*: u : A] -> [t ⤳* u].
  Proof. intros []; now eapply redtm_red. Qed.

  Definition redtmwf_conv {Γ} {t u A B} :
      [Γ |- t :⤳*: u : A] ->
      [Γ |- A ≅ B ] ->
      [Γ |- t :⤳*: u : B].
  Proof.
    intros [wfl red] ?.
    constructor.
    all: gen_typing.
  Qed.

  Lemma redtmwf_refl {Γ a A} : [Γ |- a : A] -> [Γ |- a :⤳*: a : A].
  Proof.
    constructor; tea.
    now apply redtm_refl.
  Qed.

  #[global]
  Instance redtmwf_trans {Γ A} : Transitive (TermRedWf Γ A). (*fun t u => [Γ |- t :⤳*: u : A]*)
  Proof.
    intros ??? [] []; unshelve econstructor; try etransitivity; tea.
  Qed.

  Definition convty_wfexp {Γ A A' B B'} :
    [Γ |- A :⤳*: A'] ->
    [Γ |- B :⤳*: B'] ->
    [Γ |- A' ≅ B'] ->
    [Γ |- A ≅ B].
  Proof.
    intros; eapply convty_exp; gtyping.
  Qed.

  Definition convtm_wfexp {Γ A A' t t' u u'} :
    [Γ |- A :⤳*: A'] ->
    [Γ |- t :⤳*: t' : A'] ->
    [Γ |- u :⤳*: u' : A'] ->
    [Γ |- t' ≅ u' : A'] ->
    [Γ |- A' ≅ A'] ->
    [Γ |- t ≅ u : A].
  Proof.
    intros.
    assert [Γ |- A' ≅ A] by (eapply convty_wfexp; tea; gtyping).
    eapply convtm_conv; tea.
    eapply convtm_exp; tea; gtyping.
  Qed.


  Lemma redtmwf_app {Γ gr A B f f' t} :
    [ Γ |- f :⤳*: f' : tProd gr A B ] ->
    [ Γ |- t : A ] ->
    [ Γ |- tApp gr f t :⤳*: tApp gr f' t : B[t..] ].
  Proof.
    intros [] ?; constructor; gen_typing.
  Qed.

  Lemma redtmwf_appwk {Γ gr Δ A B B' t u a} (ρ : Δ ≤ Γ) :
    [Γ |- t :⤳*: u : tProd gr A B] ->
    [Δ |- a : A⟨ρ⟩] ->
    B' = B⟨upRen_term_term ρ⟩[a..] ->
    [Δ |- tApp gr t⟨ρ⟩ a :⤳*: tApp gr u⟨ρ⟩ a : B'].
  Proof.
    intros redtu **.
    eapply redtmwf_meta_conv_ty; tea.
    eapply redtmwf_app; tea.
    unshelve eapply (redtmwf_wk ρ _ redtu).
    gen_typing.
  Qed.

  Lemma redtmwf_natElimZero {Γ gp gq P hz hs} :
    [Γ ,, tNat |- P ] ->
    [Γ |- hz : P[tZero..]] ->
    [Γ |- hs : elimSuccHypTy gp gq P] ->
    [Γ |- tNatElim gp gq P hz hs tZero :⤳*: hz : P[tZero..]].
  Proof.
    intros ???; constructor; tea; gen_typing.
  Qed.

  (** *** Properties of well-typing *)

  Definition well_typed_well_formed Γ t : well_typed Γ t -> well_formed Γ t :=
  fun w =>
  {|
    well_formed_class := isterm (well_typed_type Γ t w) ;
    well_formed_typed := well_typed_typed Γ t w
  |}.

  #[warning="-uniform-inheritance"]Coercion well_typed_well_formed : well_typed >-> well_formed.

  Definition well_formed_well_typed Γ t (w : well_formed Γ t) : (well_typed Γ t + [Γ |- t]) :=
  (match (well_formed_class _ _ w) as c return
      (match c with
      | istype => [Γ |-[ ta ] t]
      | isterm A => [Γ |-[ ta ] t : A]
      end -> well_typed Γ t + [Γ |-[ ta ] t])
  with
  | istype => inr
  | isterm A => fun w' => inl {| well_typed_type := A ; well_typed_typed := w' |}
    end) (well_formed_typed _ _ w).

  (** *** Derived typing, reduction and conversion judgements *)

  Lemma ty_var0 {Γ A} :
    [Γ |- A] ->
    [Γ ,, A |- tRel 0 : A⟨↑⟩].
  Proof.
    intros; refine (ty_var _ (in_here _ _)); gen_typing.
  Qed.

  Lemma wft_simple_arr {Γ gr A B} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- arr gr A B].
  Proof.
    intros. eapply wft_prod; renToWk; tea.
    eapply wft_wk; gen_typing.
  Qed.

  Lemma convty_simple_arr {Γ gr A A' B B'} :
    [Γ |- A] ->
    [Γ |- A ≅ A'] ->
    [Γ |- B ≅ B'] ->
    [Γ |- arr gr A B ≅ arr gr A' B'].
  Proof.
    intros; eapply convty_prod; tea.
    renToWk; eapply convty_wk; gen_typing.
  Qed.

  Lemma ty_simple_app {Γ gr A B f a} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- f : arr gr A B] ->
    [Γ |- a : A] ->
    [Γ |- tApp gr f a : B].
  Proof.
    intros. replace B with B⟨shift⟩[a..] by now asimpl.
    eapply ty_app; tea.
  Qed.

  Lemma convneu_simple_app {Γ gr f g t u A B} :
      [ Γ |- f ~ g : arr gr A B ] ->
      [ Γ |- t ≅ u : A ] ->
      [ Γ |- tApp gr f t ~ tApp gr g u : B ].
  Proof.
    intros.
    replace B with B⟨↑⟩[t..] by now asimpl.
    now eapply convneu_app.
  Qed.

  #[local]
  Hint Resolve ty_simple_app : gen_typing.

  Lemma ty_id {Γ gr A B C} :
    [Γ |- A] ->
    [Γ |- A ≅ B] ->
    [Γ |- A ≅ C] ->
    [Γ |- idterm gr A : arr gr B C].
  Proof.
    intros.
    eapply ty_conv.
    2: eapply convty_simple_arr; cycle 1; tea.
    eapply ty_lam; tea.
    now eapply ty_var0.
  Qed.

  Lemma ty_id' {Γ gr A} :
    [Γ |- A] ->
    [Γ |- idterm gr A : arr gr A A].
  Proof.
    intros.
    (* eapply ty_conv. *)
    (* 2: eapply convty_simple_arr; cycle 1; tea. *)
    eapply ty_lam; tea.
    now eapply ty_var0.
  Qed.

  Lemma redtm_id_beta {Γ gr a A} :
    [Γ |- A] ->
    [Γ |- A ≅ A] ->
    [Γ |- a : A] ->
    [Γ |- tApp gr (idterm gr A) a ⤳* a : A].
  Proof.
    intros.
    eapply redtm_meta_conv.
    1: eapply redtm_beta; tea.
    + now eapply ty_var0.
    + cbn; now bsimpl.
    + now asimpl.
  Qed.

  Lemma convtm_id {Γ gr A A' B C} :
    [|- Γ] ->
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- A ≅ A'] ->
    [Γ |- A ≅ B] ->
    [Γ |- A ≅ C] ->
    [Γ,, A |- tRel 0 ≅ tRel 0 : A⟨↑⟩] ->
    [Γ |- idterm gr A ≅ idterm gr A' : arr gr B C].
  Proof.
    intros.
    assert [Γ |- A ≅ A] by (etransitivity; tea; now symmetry).
    eapply convtm_conv.
    2: eapply convty_simple_arr; cycle 1; tea.
    eapply convtm_eta; tea.
    { renToWk; apply wft_wk; [apply wfc_cons|]; tea. }
    2:{ constructor; first [now eapply lrefl|now apply ty_var0|tea]. }
    3:{ constructor; first [now eapply lrefl|now apply ty_var0|tea]. }
    1,2: eapply ty_id; tea; now symmetry.
    assert [|- Γ,, A] by gen_typing.
    assert [Γ,, A |-[ ta ] A⟨@wk1 Γ A⟩] by now eapply wft_wk.
    eapply convtm_exp.
    - cbn. eapply redtm_id_beta.
      3: now eapply ty_var0.
      1,2: renToWk; tea; now eapply convty_wk.
    - cbn.
      assert [Γ,, A |- A'⟨↑⟩ ≅ A⟨↑⟩]
        by (renToWk; symmetry; now eapply convty_wk).
      eapply redtm_conv; tea.
      eapply redtm_id_beta.
      1: renToWk; now eapply wft_wk.
      1: now eapply lrefl.
      eapply ty_conv. 2: now symmetry.
      now eapply ty_var0.
    - renToWk; tea; now eapply convty_wk.
    - now eapply ty_var0.
    - now eapply ty_var0.
    - renToWk; tea; now eapply convty_wk.
    - eassumption.
  Qed.

  Lemma ty_comp {Γ gr A B C f g} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- g : arr gr A B] ->
    [Γ |- f : arr gr B C] ->
    [Γ |- comp gr gr A f g : arr gr A C].
  Proof.
    intros tyA tyB **.
    eapply ty_lam; tea.
    assert [|- Γ,, A] by gen_typing.
    pose (r := @wk1 Γ A).
    eapply ty_simple_app; renToWk.
    - unshelve eapply (wft_wk _ _ tyB) ; tea.
    - now eapply wft_wk.
    - replace (arr gr _ _) with (arr gr B C)⟨r⟩ by (unfold r; now bsimpl).
      now eapply ty_wk.
    - eapply ty_simple_app; renToWk.
      + unshelve eapply (wft_wk _ _ tyA) ; tea.
      + now eapply wft_wk.
      + replace (arr gr _ _) with (arr gr A B)⟨r⟩ by (unfold r; now bsimpl).
        now eapply ty_wk.
      + unfold r; rewrite wk1_ren_on; now refine (ty_var _ (in_here _ _)).
  Qed.

  Lemma wft_wk1 {Γ A B} : [Γ |- A] -> [Γ |- B] -> [Γ ,, A |- B⟨↑⟩].
  Proof.
    intros; renToWk; eapply wft_wk; gen_typing.
  Qed.

  Lemma redtm_comp_beta {Γ gr A B C f g a} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- f : arr gr A B] ->
    [Γ |- g : arr gr B C] ->
    [Γ |- a : A] ->
    [Γ |- tApp gr (comp gr gr A g f) a ⤳* tApp gr g (tApp gr f a) : C].
  Proof.
    intros hA hB hC hf hg ha.
    eapply redtm_meta_conv.
    1: eapply redtm_beta; tea.
    + eapply ty_simple_app.
      4: eapply ty_simple_app.
      1,2,4,5: eapply wft_wk1; [gen_typing|].
      1: exact hB. 1: exact hC. 1: exact hA. 1: tea.
      1,2: rewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      now eapply ty_var0.
    + cbn; now bsimpl.
    + now asimpl.
  Qed.

  Lemma convtm_comp_app {Γ gr A B C f f' g g'} :
    [|- Γ] ->
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- C ≅ C] ->
    [Γ |- f : arr gr A B] ->
    [Γ |- f' : arr gr A B] ->
    [Γ |- g : arr gr B C] ->
    [Γ |- g' : arr gr B C] ->
    [Γ,, A |- tApp gr g⟨↑⟩ (tApp gr f⟨↑⟩ (tRel 0)) ≅ tApp gr g'⟨↑⟩ (tApp gr f'⟨↑⟩ (tRel 0)) : C⟨↑⟩] ->
    [Γ ,, A |- tApp gr (comp gr gr A g f)⟨↑⟩ (tRel 0) ≅ tApp gr (comp gr gr A g' f')⟨↑⟩ (tRel 0) : C⟨↑⟩].
  Proof.
    intros.
    eapply convtm_exp.
    - cbn.
      do 2 rewrite <- shift_upRen.
      eapply redtm_comp_beta.
      5: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      4: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      1-3: now eapply wft_wk1.
      now eapply ty_var0.
    - cbn. do 2 rewrite <- shift_upRen.
      eapply redtm_comp_beta.
      5: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      4: erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      1-3: now eapply wft_wk1.
      now eapply ty_var0.
    - now eapply wft_wk1.
    - eapply @ty_simple_app with (A := B⟨↑⟩).
      + now eapply wft_wk1.
      + now eapply wft_wk1.
      + erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      + eapply @ty_simple_app with (A := A⟨↑⟩); [now eapply wft_wk1|now eapply wft_wk1| |now apply ty_var0].
        erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
    - eapply @ty_simple_app with (A := B⟨↑⟩).
      + now eapply wft_wk1.
      + now eapply wft_wk1.
      + erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
      + eapply @ty_simple_app with (A := A⟨↑⟩); [now eapply wft_wk1|now eapply wft_wk1| |now apply ty_var0].
        erewrite <- arr_ren1; renToWk; eapply ty_wk; tea; gen_typing.
    - renToWk; apply convty_wk; gen_typing.
    - assumption.
  Qed.


  Lemma convtm_comp {Γ gr A B C f f' g g'} :
    [|- Γ] ->
    [Γ |- A] ->
    [Γ |- A ≅ A] ->
    [Γ |- B] ->
    [Γ |- C] ->
    [Γ |- C ≅ C] ->
    [Γ |- f : arr gr A B] ->
    [Γ |- f' : arr gr A B] ->
    [Γ |- g : arr gr B C] ->
    [Γ |- g' : arr gr B C] ->
    [Γ,, A |-[ ta ] tApp gr g⟨↑⟩ (tApp gr f⟨↑⟩ (tRel 0)) ≅ tApp gr g'⟨↑⟩ (tApp gr f'⟨↑⟩ (tRel 0)) : C⟨↑⟩] ->
    [Γ |- comp gr gr A g f ≅ comp gr gr A g' f' : arr gr A C].
  Proof.
    intros.
    assert (Hup : forall X Y h, [Γ |- h : arr gr X Y] -> [Γ,, A |- h⟨↑⟩ : arr gr X⟨↑⟩ Y⟨↑⟩]).
    { intros; rewrite <- arr_ren1, <- !(wk1_ren_on Γ A).
      apply (ty_wk (@wk1 Γ A)); [|now rewrite wk1_ren_on].
      now apply wfc_cons. }
    eapply convtm_eta; tea.
    { renToWk; apply wft_wk; [apply wfc_cons|]; tea. }
    2:{ assert [Γ,, A |-[ ta ] tApp gr g⟨↑⟩ (tApp gr f⟨↑⟩ (tRel 0)) : C⟨↑⟩].
        { eapply (ty_simple_app (A := B⟨↑⟩)); first [now apply wft_wk1|now apply Hup|idtac].
          eapply (ty_simple_app (A := A⟨↑⟩)); first [now apply wft_wk1|now apply Hup|idtac].
          now apply ty_var0. }
        constructor; tea. }
    3:{ assert [Γ,, A |-[ ta ] tApp gr g'⟨↑⟩ (tApp gr f'⟨↑⟩ (tRel 0)) : C⟨↑⟩].
        { eapply (ty_simple_app (A := B⟨↑⟩)); first [now apply wft_wk1|now apply Hup|idtac].
          eapply (ty_simple_app (A := A⟨↑⟩)); first [now apply wft_wk1|now apply Hup|idtac].
          now apply ty_var0. }
        constructor; tea. }
    1,2: eapply ty_comp.
    4,5,9,10: tea.
    all: tea.
    eapply convtm_comp_app; cycle 4; tea.
  Qed.

  Lemma typing_eta {gr} (Γ : context) A B f :
    [Γ |- A] ->
    [Γ,, A |- B] ->
    [Γ |- f : tProd gr A B] ->
    [Γ,, A |- eta_expand gr f : B].
  Proof.
    intros ? ? Hf.
    eapply typing_meta_conv.
    eapply ty_app; tea.
    2: refine (ty_var _ (in_here _ _)); gen_typing.
    1: eapply typing_meta_conv; [renToWk; eapply ty_wk; tea;gen_typing|now rewrite wk1_ren_on].
    fold ren_term. now bsimpl.
  Qed.

  Lemma lambda_cong {Γ gr A A' B B' t t'} :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ,, A |- B] ->
    [Γ,, A |- t : B] ->
    [Γ,, A |- t' : B] ->
    [Γ,, A' |- t' : B'] ->
    [Γ |- A ≅ A'] ->
    [Γ,, A |- B ≅ B'] ->
    [Γ,, A' |- B ≅ B'] ->
    [Γ,, A |- t ≅ t' : B] ->
    [Γ |- tLambda gr A t ≅ tLambda gr A' t' : tProd gr A B].
  Proof.
    intros.
    assert [|- Γ,, A] by gen_typing.
    apply convtm_eta ; tea.
    - gen_typing.
    - constructor; first[now eapply lrefl|tea].
    - eapply ty_conv.
      1: eapply ty_lam ; tea.
      symmetry.
      now eapply convty_prod.
    - constructor; tea.
    - eapply @convtm_exp with (t' := t) (u' := t'); tea.
      3: now eapply lrefl.
      2: eapply redtm_conv ; cbn ; [eapply redtm_meta_conv |..] ; [eapply redtm_beta |..].
      1: eapply redtm_meta_conv ; cbn ; [eapply redtm_beta |..].
      + renToWk.
        now eapply wft_wk.
      + renToWk.
        eapply ty_wk ; tea.
        eapply wfc_cons ; tea.
        now eapply wft_wk.
      + eapply ty_var ; tea.
        now econstructor.
      + now bsimpl.
      + now bsimpl.
      + renToWk.
        now eapply wft_wk.
      + renToWk.
        eapply ty_wk ; tea.
        eapply wfc_cons ; tea.
        now eapply wft_wk.
      + eapply ty_conv.
        1: eapply ty_var0 ; tea.
        renToWk.
        now eapply convty_wk.
      + shelve.
      + now bsimpl.
      + symmetry. eassumption.
      Unshelve.
      now bsimpl.
  Qed.

  Lemma ty_app_ren {Γ gr Δ A f a dom cod} (ρ : Δ ≤ Γ) :
    [Γ |- f : A] -> [Γ |- A ≅ tProd gr dom cod] -> [Δ |- a : dom⟨ρ⟩] -> [Δ |- tApp gr f⟨ρ⟩ a : cod[a .: ρ >> tRel]].
  Proof.
    intros; erewrite subst1_ren_wk_up.
    unshelve eapply ty_app. 3: eassumption.
    rewrite wk_prod; gtyping.
  Qed.

  Lemma convneu_app_ren {Γ gr Δ A f g a b dom cod} (ρ : Δ ≤ Γ) :
    [Γ |- f ~ g : A] ->
    [Γ |- A ≅ tProd gr dom cod] ->
    [Δ |- a ≅ b : dom⟨ρ⟩] ->
    [Δ |- tApp gr f⟨ρ⟩ a ~ tApp gr g⟨ρ⟩ b : cod[a .: ρ >> tRel]].
  Proof.
    intros; erewrite subst1_ren_wk_up.
    unshelve eapply convneu_app. 3: eassumption.
    rewrite wk_prod; gtyping.
  Qed.



  (** *** Lifting determinism properties from untyped reduction to typed reduction. *)

  Lemma redtm_whnf {Γ t u A} : [Γ |- t ⤳* u : A] -> whnf t -> t = u.
  Proof.
    intros.
    apply red_whnf; [|assumption].
    now eapply redtm_sound.
  Qed.

  Lemma redtmwf_whnf {Γ t u A} : [Γ |- t :⤳*: u : A] -> whnf t -> t = u.
  Proof.
    intros []; now eapply redtm_whnf.
  Qed.

  Lemma redtmwf_whne {Γ t u A} : [Γ |- t :⤳*: u : A] -> whne t -> t = u.
  Proof.
    intros ? ?%whnf_whne; now eapply redtmwf_whnf.
  Qed.

  Lemma redty_whnf {Γ A B} : [Γ |- A ⤳* B] -> whnf A -> A = B.
  Proof.
    intros.
    apply red_whnf; [|eassumption].
    now eapply redty_sound.
  Qed.

  Lemma redtywf_whnf {Γ A B} : [Γ |- A :⤳*: B] -> whnf A -> A = B.
  Proof.
    intros []; now eapply redty_whnf.
  Qed.

  Lemma redtywf_whne {Γ A B} : [Γ |- A :⤳*: B] -> whne A -> A = B.
  Proof.
    intros ? ?%whnf_whne; now eapply redtywf_whnf.
  Qed.

  Lemma redtmwf_det {Γ t u u' A A'} :
    whnf u -> whnf u' ->
    [Γ |- t :⤳*: u : A] -> [Γ |- t :⤳*: u' : A'] ->
    u = u'.
  Proof.
    intros ?? [] [].
    eapply whred_det; tea.
    all: now eapply redtm_sound.
  Qed.

  Lemma redtywf_det {Γ A B B'} :
    whnf B -> whnf B' ->
    [Γ |- A :⤳*: B] -> [Γ |- A :⤳*: B'] ->
    B = B'.
  Proof.
    intros ?? [] [].
    eapply whred_det; tea.
    all: now eapply redty_sound.
  Qed.

  Lemma whredtm_det {Γ t A A'} (red1 : [Γ |- t ↘ A]) (red2 : [Γ |- t ↘ A']) :
    red1.(tmred_whnf) = red2.(tmred_whnf).
  Proof.
    destruct red1 as [? []], red2 as [? []]; cbn.
    eapply whred_det; tea.
    all: now eapply redtm_sound.
  Qed.

  Lemma whredty_det {Γ A} (red1 : [Γ |- A ↘]) (red2 : [Γ |- A ↘]) :
   red1.(tyred_whnf) = red2.(tyred_whnf).
  Proof.
    destruct red1 as [? []], red2 as [? []]; cbn.
    eapply whred_det; try eapply isType_whnf; tea.
    all: now eapply redty_sound.
  Qed.

  Lemma whredtm_ty_det {Γ t A} (whrty : [Γ |- t ↘ ]) (whrtm : [Γ |- t ↘  A]) : whrty.(tyred_whnf) = whrtm.(tmred_whnf).
  Proof. eapply whred_det; gtyping. Qed.

  Lemma whredty_whnf {Γ A} (whA : [Γ |- A ↘ ]) : whnf A -> A = whA.(tyred_whnf).
  Proof.
    destruct whA; cbn; now eapply redtywf_whnf.
  Qed.

  Lemma whredtm_whnf {Γ A t} (wht : [Γ |- t ↘ A ]) : whnf t -> t = wht.(tmred_whnf).
  Proof.
    destruct wht; cbn; now eapply redtmwf_whnf.
  Qed.

  Lemma isWfFun_isFun : forall Γ gr A B t, isWfFun Γ gr A B t -> isFun t.
  Proof.
  intros * []; constructor; now eapply convneu_whne.
  Qed.

  Lemma isWfPair_isPair : forall Γ gr A B t, isWfPair Γ gr A B t -> isPair t.
  Proof.
  intros * []; constructor; now eapply convneu_whne.
  Qed.

End GenericConsequences.

#[export] Hint Resolve tyr_wf_l tmr_wf_l well_typed_well_formed : gen_typing.
#[export] Hint Resolve redtywf_wk redtywf_term redtywf_red redtywf_refl redtmwf_wk redtmwf_app redtmwf_refl redtm_beta redtmwf_red redtmwf_natElimZero | 2 : gen_typing.
#[export] Hint Resolve  redtmwf_conv | 6 : gen_typing.
