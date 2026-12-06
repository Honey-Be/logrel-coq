(** * LogRel.Algorithmic.Bundled: algorithmic judgments bundled with their pre-conditions, and tailored induction principles. *)

From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import DeclarativeProperties PropertiesDefinition SubstConsequences TypeInjectivityConsequences NeutralConvProperties.

Import DeclarativeTypingProperties AlgorithmicTypedConvData AlgorithmicTypingData.

(** ** Definition of bundled algorithmic typing *)

Definition bn : tag.
Proof.
constructor.
Qed.

Definition bni : tag.
Proof.
constructor.
Qed.

(** The idea of these definitions is to put together an algorithmic derivation with the
pre-conditions that ensure it is sensible. Indeed, for instance [Γ |-[al] A] does not
re-check that Γ is well-typed: in the algorithm, this information is instead maintained as
an invariant. But this means that algorithmic variants, do not unconditionally
imply its declarative counterpart, they only do so if their pre-conditions are fulfilled,
eg if the context or type are well-formed. *)

(** Also note that in the case of judgements that “output” a type, ie type inference and
neutral conversion, we allow for an arbitrary conversion to “rectify” the output type.
This makes it easier to handle these in the logical relation, because it means the interface
is stable by arbitrary conversion. *)

(** In the case of a context, there is no judgement, only a pre-condition, as algorithmic
typing never re-checks a context. *)

Record WfContextBun Γ :=
{
  bn_wf_ctx : [|-[de] Γ] ;
}.

Record WfTypeBun Γ A :=
{
  bun_wf_ty_ctx : [|-[de] Γ] ;
  bun_wf_ty : [Γ |-[al] A] ;
}.

Record InferBun Γ A t :=
{
  bun_inf_ctx : [|-[de] Γ] ;
  bun_inf : [Γ |-[al] t ▹ A]
}.

Record InferConvBun Γ A t :=
{
  bun_inf_conv_ctx : [|-[de] Γ] ;
  bun_inf_conv_ty : term ;
  bun_inf_conv_inf : [Γ |-[al] t ▹ bun_inf_conv_ty] ;
  (** Allows to change the type to any convertible one. *)
  bun_inf_conv_conv : [Γ |-[de] bun_inf_conv_ty ≅ A]
}.

Record InferRedBun Γ A t :=
{
  bun_inf_red_ctx : [|-[de] Γ] ;
  bun_inf_red : [Γ |-[al] t ▹h A]
}.

Record CheckBun Γ A t :=
{
  bun_chk_ctx : [|-[de] Γ] ;
  bun_chk_ty : [Γ |-[de] A] ;
  bun_chk : [Γ |-[al] t ◃ A]
}.

Record ConvTypeBun Γ A B :=
{
  bun_conv_ty_ctx : [|-[de] Γ] ;
  bun_conv_ty_l : [Γ |-[de] A] ;
  bun_conv_ty_r : [Γ |-[de] B] ;
  bun_conv_ty : [Γ |-[al] A ≅ B]
}.

Record ConvTypeRedBun Γ A B :=
{
  bun_conv_ty_red_ctx : [|-[de] Γ] ;
  bun_conv_ty_red_l : [Γ |-[de] A] ;
  bun_conv_ty_red_wh_l : isType A ;
  bun_conv_ty_red_r : [Γ |-[de] B] ;
  bun_conv_ty_red_wh_r : isType B ;
  bun_conv_ty_red : [Γ |-[al] A ≅h B]
}.

Record ConvTermBun Γ A t u :=
{
  bun_conv_tm_ctx : [|-[de] Γ] ;
  bun_conv_tm_ty : [Γ |-[de] A] ;
  bun_conv_tm_l : [Γ |-[de] t : A] ;
  bun_conv_tm_r : [Γ |-[de] u : A] ;
  bun_conv_tm : [Γ |-[al] t ≅ u : A]
}.

Record ConvTermRedBun Γ A t u :=
{
  bun_conv_tm_red_ctx : [|-[de] Γ] ;
  bun_conv_tm_red_ty : [Γ |-[de] A] ;
  bun_conv_tm_red_wh_ty : isType A ;
  bun_conv_tm_red_l : [Γ |-[de] t : A] ;
  bun_conv_tm_red_wh_l : whnf t ;
  bun_conv_tm_red_r : [Γ |-[de] u : A] ;
  bun_conv_tm_red_wh_r : whnf u ;
  bun_conv_tm_red : [Γ |-[al] t ≅h u : A]
}.

Record ConvNeuBun Γ A m n :=
{
  bun_conv_ne_ctx : [|-[de] Γ] ;
  bun_conv_ne_l : well_typed (ta := de) Γ m ;
  bun_conv_ne_r : well_typed (ta := de) Γ n ;
  bun_conv_ne : [Γ |-[al] m ~ n ▹ A]
}.

Record ConvNeuRedBun Γ A m n :=
{
  bun_conv_ne_red_ctx : [|-[de] Γ] ;
  bun_conv_ne_red_l : well_typed (ta := de) Γ m ;
  bun_conv_ne_red_r : well_typed (ta := de) Γ n ;
  bun_conv_ne_red : [Γ |-[al] m ~h n ▹ A]
}.

Record ConvNeuConvBun Γ A m n :=
{
  bun_conv_ne_conv_ctx : [|-[de] Γ] ;
  bun_conv_ne_conv_l : well_typed (ta := de) Γ m ;
  bun_conv_ne_conv_r : well_typed (ta := de) Γ n ;
  bun_conv_ne_conv_ty : term ;
  bun_conv_ne_conv : [Γ |-[al] m ~ n ▹ bun_conv_ne_conv_ty] ;
  bun_conv_ne_conv_conv : [Γ |-[de] bun_conv_ne_conv_ty ≅ A]
}.

Record RedTypeBun Γ A B :=
{
  bun_red_ty_ctx : [|-[de] Γ] ;
  bun_red_ty_ty : [Γ |-[al] A] ;
  bun_red_ty : [A ⤳* B] ;
}.

Record OneStepRedTermBun Γ A t u :=
{
  bun_osred_tm_ctx : [|-[de] Γ] ;
  (** We do not have the instance yet, so we have to specify it by hand,
  but this really is [Γ |-[bn] t : A]. *)
  bun_osred_tm_tm : typing (ta := bn) (Typing := InferConvBun) Γ A t ;
  bun_osred_tm : [t ⤳ u]
}.

Record RedTermBun Γ A t u :=
{
  bun_red_tm_ctx : [|-[de] Γ] ;
  bun_red_tm_tm : typing (ta := bn) (Typing := InferConvBun) Γ A t ;
  bun_red_tm : [t ⤳* u] ;
}.

Record RedTypeBunI Γ A B :=
{
  buni_red_ty_ctx : [|-[de] Γ] ;
  buni_red_ty_ty : [Γ |-[de] A] ;
  buni_red_ty : [A ⤳* B] ;
}.

Record OneStepRedTermBunI Γ A t u :=
{
  buni_osred_tm_ctx : [|-[de] Γ] ;
  buni_osred_tm_tm : [Γ |-[de] t : A] ;
  buni_osred_tm : [t ⤳ u]
}.

Record RedTermBunI Γ A t u :=
{
  buni_red_tm_ctx : [|-[de] Γ] ;
  buni_red_tm_tm : [Γ |-[de] t : A] ;
  buni_red_tm : [t ⤳* u] ;
}.

(** ** Instances *)

(** We actually define two instances, one fully-algorithmic and one where only conversion
is algorithmic, but typing is not. This is needed because we cannot show right away that
(bundled) algorithmic typing has all the properties to be an instance of the generic interface.
The issue is that the logical relation does not give enough properties of neutrals, in particular
we cannot derive that neutral application is injective, ie if [tApp gr n u] and [tApp gr n' u'] are
convertible then [n] and [n'] are and so are [u] and [u']. Thus, we use the mixed instance, which
we can readily show, to gather more properties of conversion, enough to show the fully 
algorithmic one. *)

Module BundledTypingData.

  #[export] Instance WfContext_Bundle : WfContext bn := WfContextBun.
  #[export] Instance WfType_Bundle : WfType bn := WfTypeBun.
  #[export] Instance Inferring_Bundle : Inferring bn := InferBun. 
  #[export] Instance InferringRed_Bundle : InferringRed bn := InferRedBun.
  #[export] Instance Typing_Bundle : Typing bn := InferConvBun.
  #[export] Instance Checking_Bundle : Checking bn := CheckBun.
  #[export] Instance ConvType_Bundle : ConvType bn := ConvTypeBun.
  #[export] Instance ConvTypeRed_Bundle : ConvTypeRed bn :=  ConvTypeRedBun.
  #[export] Instance ConvTerm_Bundle : ConvTerm bn := ConvTermBun.
  #[export] Instance ConvTermRed_Bundle : ConvTermRed bn := ConvTermRedBun.
  #[export] Instance ConvNeu_Bundle : ConvNeu bn := ConvNeuBun.
  #[export] Instance ConvNeuRed_Bundle : ConvNeuRed bn := ConvNeuRedBun.
  #[export] Instance ConvNeuConv_Bundle : ConvNeuConv bn := ConvNeuConvBun.
  #[export] Instance RedType_Bundle : RedType bn := RedTypeBun.
  #[export] Instance OneStepRedTerm_Bundle : OneStepRedTerm bn := OneStepRedTermBun.
  #[export] Instance RedTerm_Bundle : RedTerm bn := RedTermBun.

  Ltac fold_bun :=
    change WfContextBun with (wf_context (ta := bn)) in *;
    change WfTypeBun with (wf_type (ta := bn)) in *;
    change InferBun with (inferring (ta := bn)) in * ;
    change InferRedBun with (infer_red (ta := bn)) in * ;
    change InferConvBun with (typing (ta := bn)) in * ;
    change CheckBun with (check (ta := bn)) in * ;
    change ConvTypeBun with (conv_type (ta := bn)) in * ;
    change ConvTermBun with (conv_term (ta := bn)) in * ;
    change ConvNeuBun with (conv_neu (ta := bn)) in * ;
    change ConvTypeRedBun with (conv_type_red (ta := bn)) in * ;
    change ConvTermRedBun with (conv_term_red (ta := bn)) in * ;
    change ConvNeuRedBun with (conv_neu_red (ta := bn)) in *;
    change ConvNeuConvBun with (conv_neu_ty (ta := bn)) in *;
    change RedTypeBun with (red_ty (ta := bn)) in * ;
    change OneStepRedTermBun with (osred_tm (ta := bn)) in * ;
    change RedTermBun with (red_tm (ta := bn)) in *.

  #[export,refine] Instance ConvImplies_Bundle
    `{ta : tag} `{ConvType ta} `{ConvTerm ta} `{i : !ConvImplies ta bn} : 
    `{ConvImplies ta al} := {}.
  Proof.
    all: now intros * []%i.
  Qed.

End BundledTypingData.

Import BundledTypingData.

Module BundledIntermediateData.

  #[export] Instance WfContext_BundleInt : WfContext bni := WfContextDecl.
  #[export] Instance WfType_BundleInt : WfType bni := WfTypeDecl.
  #[export] Instance Typing_BundleInt : Typing bni := TypingDecl.
  #[export] Instance ConvType_BundleInt : ConvType bni := ConvTypeBun.
  #[export] Instance ConvTerm_BundleInt : ConvTerm bni := ConvTermBun.
  #[export] Instance ConvNeuConv_BundleInt : ConvNeuConv bni := ConvNeuConvBun.
  #[export] Instance RedType_BundleInt : RedType bni := RedTypeBunI.
  #[export] Instance OneStepRedTerm_BundleInt : OneStepRedTerm bni := OneStepRedTermBunI.
  #[export] Instance RedTerm_BundleInt : RedTerm bni := RedTermBunI.

  Ltac unfold_bni :=
    change (wf_context (ta := bni)) with (wf_context (ta := de)) in *;
    change (wf_type (ta := bni)) with (wf_type (ta := de)) in *;
    change (typing (ta := bni)) with (typing (ta := de)) in * ;
    change (conv_type (ta := bni)) with (conv_type (ta := bn)) in * ;
    change (conv_term (ta := bni)) with (conv_term (ta := bn)) in * ;
    change (conv_neu_ty (ta := bni)) with (conv_neu_ty (ta := bn)) in *.

  #[export,refine] Instance ConvImplies_BundleInt
    `{ta : tag} `{ConvType ta} `{ConvTerm ta} `{i : !ConvImplies ta bni} : 
    `{ConvImplies ta al} := {}.
  Proof.
    all: now intros * []%i.
  Qed.

End BundledIntermediateData.

Set Universe Polymorphism.

(** ** Invariants of algorithmic typing (aka McBride discipline):
  for each rule,
  - assuming pre-conditions to the conclusion and post-conditions of previous premises
    implies the pre-condition of a premise;
  - assuming pre-conditions to the conclusion and post-conditions of all premises
    implies the post-condition of the conclusion.

  This is so regular that the statements used to be generated using meta-programming.
  This is not the case anymore to avoid a nasty dependency on MetaCoq which caused
  proof engineering problems in places, but might be added again in the future.
    
  These lemmas are proven one by one rather than "inlined" in a proof of soundness
  because they appear again and again, when working with the untyped algorithm, and
  the functions.

*)

Lemma prf_ty_inv Γ P :
  [Γ |-[de] tPrf P] -> [Γ |-[de] P : tProp].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst; easy.
Qed.

Lemma pFalse_wf Γ : [|-[de] Γ] -> [Γ |-[de] pFalse : tProp].
Proof.
  intros; unfold pFalse; econstructor.
  1: now econstructor.
  assert [|-[de] Γ,, tProp] by (econstructor; tea; now econstructor).
  eapply typing_meta_conv; [econstructor; tea; now econstructor|reflexivity].
Qed.

Section Invariants.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma typeConvRed_prem2 (Γ : context) (A A' B B' : term) :
    [A ⤳* A'] ->
    [B ⤳* B'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] B] ->
    [Γ |-[ de ] A'] × [Γ |-[ de ] B'].
  Proof.
    intros * HA HB [].
    eapply subject_reduction_type, reddecl_conv in HA, HB ; tea.
    split ; boundary.
  Qed.

  Lemma typeConvRed_concl (Γ : context) (A A' B B' : term) :
    [A ⤳* A'] ->
    [B ⤳* B'] ->
    [Γ |-[ de ] A' ≅ B'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] B] ->
    [Γ |-[ de ] A ≅ B].
  Proof.
    intros * HA HB IHA' [? ?].
    eapply subject_reduction_type, reddecl_conv in HA, HB ; tea.
    do 2 etransitivity ; tea.
    all: now econstructor.
  Qed.

  Lemma typePiCongAlg_prem0 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tProd gr A B] × [Γ |-[ de ] tProd gr A' B'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    now intros * [[]%prod_ty_inv []%prod_ty_inv].
  Qed.

  Lemma typePiCongAlg_prem1 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] tProd gr A B] × [Γ |-[ de ] tProd gr A' B'] ->
    [Γ,, A |-[ de ] B] × [Γ,, A |-[ de ] B'].
  Proof.
    intros * ? [[]%prod_ty_inv []%prod_ty_inv].
    split ; [gen_typing|..].
    now eapply stability1.
  Qed.
  
  Lemma typePiCongAlg_concl {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] tProd gr A B] × [Γ |-[ de ] tProd gr A' B'] ->
    [Γ |-[ de ] tProd gr A B ≅ tProd gr A' B'].
  Proof.
    intros * ?? _.
    econstructor ; tea.
    boundary.
  Qed.

  Lemma typeSigCongAlg_prem0 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tSig gr A B] × [Γ |-[ de ] tSig gr A' B'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    now intros * [[]%sig_ty_inv []%sig_ty_inv].
  Qed.

  Lemma typeSigCongAlg_prem1 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] tSig gr A B] × [Γ |-[ de ] tSig gr A' B'] ->
    [Γ,, A |-[ de ] B] × [Γ,, A |-[ de ] B'].
  Proof.
    intros * ? [[]%sig_ty_inv []%sig_ty_inv].
    split ; [gen_typing|..].
    now eapply stability1.
  Qed.
  
  Lemma typeSigCongAlg_concl {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] tSig gr A B] × [Γ |-[ de ] tSig gr A' B'] ->
    [Γ |-[ de ] tSig gr A B ≅ tSig gr A' B'].
  Proof.
    intros * ?? _.
    econstructor ; tea.
    boundary.
  Qed.

  Lemma typeSigWCongAlg_prem0 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tSigW gr A B] × [Γ |-[ de ] tSigW gr A' B'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    now intros * [[]%sigW_ty_inv []%sigW_ty_inv].
  Qed.

  Lemma typeSigWCongAlg_prem1 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] tSigW gr A B] × [Γ |-[ de ] tSigW gr A' B'] ->
    [Γ,, A |-[ de ] B] × [Γ,, A |-[ de ] B'].
  Proof.
    intros * ? [[]%sigW_ty_inv []%sigW_ty_inv].
    split ; [gen_typing|..].
    now eapply stability1.
  Qed.

  Lemma typeSigWCongAlg_concl {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] tSigW gr A B] × [Γ |-[ de ] tSigW gr A' B'] ->
    [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B'].
  Proof.
    intros * ?? _.
    econstructor ; tea.
    boundary.
  Qed.

  Lemma typeListCongAlg_prem0 (Γ : context) (A A' : term) :
    [Γ |-[ de ] tList A] × [Γ |-[ de ] tList A'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    now intros * [?%list_ty_inv ?%list_ty_inv].
  Qed.

  Lemma typeListCongAlg_concl (Γ : context) (A A' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] tList A] × [Γ |-[ de ] tList A'] ->
    [Γ |-[ de ] tList A ≅ tList A'].
  Proof.
    intros * ? _. now econstructor.
  Qed.

  Lemma typeIdCongAlg_prem0 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] tId A x y] × [Γ |-[ de ] tId A' x' y'] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    now intros * [[]%id_ty_inv []%id_ty_inv].
  Qed.
  
  Lemma typeIdCongAlg_prem1 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] tId A x y] × [Γ |-[ de ] tId A' x' y'] ->
    [Γ |-[ de ] x : A] × [Γ |-[ de ] x' : A].
  Proof.
    intros * ? [[]%id_ty_inv []%id_ty_inv].
    split ; [assumption|now econstructor].
  Qed.

  Lemma typeIdCongAlg_prem2 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] tId A x y] × [Γ |-[ de ] tId A' x' y'] ->
    [Γ |-[ de ] y : A] × [Γ |-[ de ] y' : A].
  Proof.
    intros * ?? [[]%id_ty_inv []%id_ty_inv].
    split ; [assumption|now econstructor].
  Qed.

  Lemma typeIdCongAlg_concl (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] y ≅ y' : A] ->
    [Γ |-[ de ] tId A x y] × [Γ |-[ de ] tId A' x' y'] ->
    [Γ |-[ de ] tId A x y ≅ tId A' x' y'].
  Proof.
    intros * ??? [[]%id_ty_inv []%id_ty_inv].
    now econstructor.
  Qed.


  Lemma typeNeuConvAlg_prem2 (Γ : context) (M N : term) :
    whne M -> whne N ->
    [Γ |-[ de ] M] × [Γ |-[ de ] N] ->
    well_typed (ta := de) Γ M × well_typed (ta := de) Γ N.
  Proof.
    intros * ?? [?%neutral_ty_inv ?%neutral_ty_inv] ; tea.
    now split ; eexists.
  Qed.

  Lemma typeNeuConvAlg_concl (Γ : context) (M N T : term) :
    whne M ->
    whne N ->
    [Γ |-[de] M ~ N : T] ->
    [Γ |-[ de ] M] × [Γ |-[ de ] N] -> [Γ |-[ de ] M ≅ N].
  Proof.
    intros * ?? Hconv [? HN%neutral_ty_inv] ; tea.
    eapply conv_neu_typing in HN ; tea.
    do 2 econstructor ; tea.
    now eapply conv_neu_sound.
  Qed.

  Lemma neuVarConvAlg_concl (Γ : context) (n : nat) (decl : term) :
    in_ctx Γ n decl ->
    well_typed (ta := de) Γ (tRel n) × well_typed (ta := de) Γ (tRel n) ->
    [Γ |-[de] tRel n ~ tRel n : decl].
  Proof.
    intros * Hin [_ []].
    econstructor ; tea.
    boundary.
  Qed.

  Lemma neuAppCongAlg_prem0 {gr} (Γ : context) (m n t u : term) :
    well_typed (ta := de) Γ (tApp gr m t) × well_typed (ta := de) Γ (tApp gr n u) ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    intros * [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuAppCongAlg_prem1 {gr} (Γ : context) (m n t u A B : term) :
    [Γ |-[ de ] m ~ n : tProd gr A B] ->
    well_typed (ta := de) Γ (tApp gr m t) × well_typed (ta := de) Γ (tApp gr n u) ->
    [Γ |-[ de ] t : A] × [Γ |-[ de ] u : A].
  Proof.
    intros * [? Hm Hn]%conv_neu_typing_unique [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    eapply prod_ty_inj in Hm as [] ; tea.
    eapply prod_ty_inj in Hn as [] ; tea.
    split ; now econstructor.
  Qed.

  Lemma neuAppCongAlg_concl {gr} (Γ : context) (m n t u A B : term) :
    [Γ |-[ de ] m ~ n : tProd gr A B] ->
    [Γ |-[ de ] t ≅ u : A] ->
    well_typed (ta := de) Γ (tApp gr m t) × well_typed (ta := de) Γ (tApp gr n u) ->
    [Γ |-[ de ] tApp gr m t ~ tApp gr n u : B[t..]].
  Proof.
    intros * Hne ? [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuNatElimCong_prem0 {gp gq}  (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    well_typed (ta := de) Γ (tNatElim gp gq P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim gp gq P' hz' hs' n') ->
    well_typed (ta := de) Γ n × well_typed (ta := de) Γ n'.
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuNatElimCong_prem1 {gp gq} (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    well_typed (ta := de) Γ (tNatElim gp gq P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim gp gq P' hz' hs' n') ->
    [Γ,, tNat |-[ de ] P] × [Γ,, tNat |-[ de ] P'].
  Proof.
    intros * ? [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now split.
  Qed.

  Lemma neuNatElimCong_prem2 {gp gq} (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    [Γ,, tNat |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tNatElim gp gq P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim gp gq P' hz' hs' n') ->
    [Γ |-[ de ] hz : P[tZero..]] × [Γ |-[ de ] hz' : P[tZero..]].
  Proof.
    intros * ? HP [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split.
    1: eassumption.
    econstructor ; tea.
    symmetry.
    eapply typing_subst1 ; tea.
    gen_typing.
  Qed.

  Lemma neuNatElimCong_prem3 {gp gq} (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    [Γ,, tNat |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hz ≅ hz' : P[tZero..]] ->
    well_typed (ta := de) Γ (tNatElim gp gq P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim gp gq P' hz' hs' n') ->
    [Γ |-[ de ] hs : elimSuccHypTy gp gq P] × [Γ |-[ de ] hs' : elimSuccHypTy gp gq P].
  Proof.
    intros * ? HP _ [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split.
    1: eassumption.
    econstructor ; tea.
    symmetry.
    eapply elimSuccHypTy_conv.
    all: gen_typing.
  Qed.

  Lemma neuNatElimCong_concl {gp gq} (Γ : context) (n n' P P' hz hz' hs hs' : term) :
    [Γ |-[ de ] n ~ n' : tNat] ->
    [Γ,, tNat |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hz ≅ hz' : P[tZero..]] ->
    [Γ |-[ de ] hs ≅ hs' : elimSuccHypTy gp gq P] ->
    well_typed (ta := de) Γ (tNatElim gp gq P hz hs n) ×
      well_typed (ta := de) Γ (tNatElim gp gq P' hz' hs' n') ->
    [Γ |-[ de ] tNatElim gp gq P hz hs n ~ tNatElim gp gq P' hz' hs' n' : P[n..]].
  Proof.
    intros * ? HP ? ? [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuEmptyElimCong_prem0 (Γ : context) (P P' e e' : term) :
    well_typed (ta := de) Γ (tEmptyElim P e) × well_typed (ta := de) Γ (tEmptyElim P' e') ->
    well_typed (ta := de) Γ e × well_typed (ta := de) Γ e'.
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuEmptyElimCong_prem1 (Γ : context) (P P' e e' : term) :
    [Γ |-[ de ] e ~ e' : tEmpty] ->
    well_typed (ta := de) Γ (tEmptyElim P e) × well_typed (ta := de) Γ (tEmptyElim P' e') ->
    [Γ,, tEmpty |-[ de ] P] × [Γ,, tEmpty |-[ de ] P'].
  Proof.
    intros * ? [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now split.
  Qed.

  Lemma neuEmptyElimCong_concl (Γ : context) (P P' e e' : term) :
    [Γ |-[ de ] e ~ e' : tEmpty] ->
    [Γ,, tEmpty |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tEmptyElim P e) × well_typed (ta := de) Γ (tEmptyElim P' e') ->
    [Γ |-[ de ] tEmptyElim P e ~ tEmptyElim P' e' : P[e..]].
  Proof.
    intros * ? HP [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuFstCongAlg_prem0 {gr} (Γ : context) (m n : term) :
    well_typed (ta := de) Γ (tFst gr m) × well_typed (ta := de) Γ (tFst gr n) ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    intros * [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuFstCongAlg_concl {gr} (Γ : context) (m n A B : term) :
    [Γ |-[ de ] m ~ n : tSig gr A B] ->
    well_typed (ta := de) Γ (tFst gr m) × well_typed (ta := de) Γ (tFst gr n) ->
    [Γ |-[ de ] tFst gr m ~ tFst gr n : A].
  Proof.
    intros * ? [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuSndCongAlg_prem0 {gr} (Γ : context) (m n : term) :
    well_typed (ta := de) Γ (tSnd gr m) × well_typed (ta := de) Γ (tSnd gr n) ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    intros * [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuSndCongAlg_concl {gr}  (Γ : context) (m n A B : term) :
    [Γ |-[ de ] m ~ n : tSig gr A B] ->
    well_typed (ta := de) Γ (tSnd gr m) × well_typed (ta := de) Γ (tSnd gr n) ->
    [Γ |-[ de ] tSnd gr m ~ tSnd gr n : B[(tFst gr m)..]].
  Proof.
    intros * ? [[? (?&(?&?&[->])&?)%termGen'] [? (?&(?&?&[->])&?)%termGen']].
    now econstructor.
  Qed.

  Lemma neuIdElimCong_prem0 (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term) :
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    well_typed (ta := de) Γ e × well_typed (ta := de) Γ e'.
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuIdElimCong_prem1 (Γ : context) (A A' A'' x x' x'' P P' hr hr' y y' y'' e e' : term) :
    [Γ |-[ de ] e ~ e' : tId A'' x'' y''] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P]
    × [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P'].
  Proof.
    intros * []%conv_neu_typing_unique [[Hwn Hwn'] [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']]]%dup.
    split.
    1: eassumption.
    epose proof (idElimConv Hwn Hwn') as (?&?&?&[]) ; tea.
    1: eapply TypeRefl ; refold ; boundary.
    1: constructor.
    eapply stability; tea.
    eapply idElimMotiveCtxConv; tea.
    1: eapply ctx_refl ; boundary.
    2: econstructor ; tea.
    all: now symmetry.
  Qed.

  Lemma neuIdElimCong_prem2 (Γ : context) (A A' A'' x x' x'' P P' hr hr' y y' y'' e e' : term) :
    [Γ |-[ de ] e ~ e' : tId A'' x'' y''] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] hr : P[(reflAt A x) .: x..]] × [Γ |-[ de ] hr' : P[(reflAt A x) .: x..]].
  Proof.
    intros * []%conv_neu_typing_unique HP [[Hwn Hwn'] [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']]]%dup.
    split.
    1: eassumption.
    epose proof (idElimConv Hwn Hwn') as (?&?&?&[]) ; tea.
    1: eapply TypeRefl ; refold ; boundary.
    1: constructor.
    econstructor ; tea.
    symmetry.
    eapply typing_subst2 ; tea.
    1: boundary.
    cbn; rewrite 2!wk1_ren_on, 2!shift_one_eq; now eapply obs_reflAt_conv.
  Qed.

  Lemma neuIdElimCong_concl (Γ : context) (A A' A'' x x' x'' P P' hr hr' y y' y'' e e' : term) :
    [Γ |-[ de ] e ~ e' : tId A'' x'' y''] ->
    [(Γ,, A),, tId A⟨wk1 (Γ := Γ) A⟩ x⟨wk1 (Γ := Γ) A⟩ (tRel 0) |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hr ≅ hr' : P[(reflAt A x) .: x..]] ->
    well_typed (ta := de) Γ (tIdElim A x P hr y e) ×
      well_typed (ta := de) Γ (tIdElim A' x' P' hr' y' e') ->
    [Γ |-[ de ] tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    intros * [Hconv []%conv_neu_typing_unique]%dup
      HP Hr [[Hwn Hwn'] [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']]]%dup.
    epose proof (idElimConv Hwn Hwn') as (?&?&?&[He]) ; tea.
    1: eapply TypeRefl ; refold ; boundary.
    1: constructor.
    constructor ; tea.
    econstructor ; tea.
    symmetry.
    now constructor.
  Qed.

  Lemma neuProdRecCong_prem0 {r gr} (Γ : context) (C C' n n' u u' : term) :
    well_typed (ta := de) Γ (tProdRec r gr C n u) × well_typed (ta := de) Γ (tProdRec r gr C' n' u') ->
    well_typed (ta := de) Γ n × well_typed (ta := de) Γ n'.
  Proof.
    intros * [[? (?&(?&?&[])&?)%termGen'] [? (?&(?&?&[])&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuProdRecCong_prem1 {r gr} (Γ : context) (A B C C' n n' u u' : term) :
    [Γ |-[ de ] n ~ n' : tSigW gr A B] ->
    well_typed (ta := de) Γ (tProdRec r gr C n u) × well_typed (ta := de) Γ (tProdRec r gr C' n' u') ->
    [Γ,, tSigW gr A B |-[ de ] C] × [Γ,, tSigW gr A B |-[ de ] C'].
  Proof.
    intros * [? Hu1 Hu2]%conv_neu_typing_unique
      [[? (?&(A0&B0&[? ? ? ? hn ?])&?)%termGen'] [? (?&(A1&B1&[? ? ? ? hn' ?])&?)%termGen']].
    pose proof (Hu1 _ hn) as hS0.
    pose proof (Hu2 _ hn') as hS1.
    assert [Γ |-[de] tSigW gr A B] by boundary.
    split.
    all: eapply stability1 ; [..|eassumption] ; tea.
    all: now constructor.
  Qed.

  Lemma neuProdRecCong_prem2 {r gr} (Γ : context) (A B C C' n n' u u' : term) :
    [Γ |-[ de ] n ~ n' : tSigW gr A B] ->
    [Γ,, tSigW gr A B |-[ de ] C ≅ C'] ->
    well_typed (ta := de) Γ (tProdRec r gr C n u) × well_typed (ta := de) Γ (tProdRec r gr C' n' u') ->
    [Γ,, A,, B |-[ de ] u : prodRecMotive gr A B C] × [Γ,, A,, B |-[ de ] u' : prodRecMotive gr A B C].
  Proof.
    intros * [? Hu1 Hu2]%conv_neu_typing_unique HC
      [[? (?&(A0&B0&[? ? ? ? hn ?])&?)%termGen'] [? (?&(A1&B1&[? ? ? ? hn' ?])&?)%termGen']].
    pose proof (Hu1 _ hn) as hS0.
    pose proof (Hu2 _ hn') as hS1.
    assert [Γ |-[de] tSigW gr A B] as HΣ by boundary.
    pose proof HΣ as [HA HB]%sigW_ty_inv.
    pose proof hS0 as [eA0 eB0]%sigW_ty_inj.
    pose proof hS1 as [eA1 eB1]%sigW_ty_inj.
    split.
    - eapply wfTermConv.
      + eapply stability ; [eassumption|].
        eapply conv_ccons ; [eapply conv_ccons|] ; tea.
        1: eapply ctx_refl ; boundary.
      + eapply TypeSym, prodRecMotive_conv_annot ; tea.
        eapply TypeRefl, stability1 ; [..|eassumption] ; tea.
    - eapply wfTermConv.
      + eapply stability ; [eassumption|].
        eapply conv_ccons ; [eapply conv_ccons|] ; tea.
        1: eapply ctx_refl ; boundary.
      + eapply TypeSym, prodRecMotive_conv_annot ; tea.
  Qed.

  Lemma neuProdRecCong_concl {r gr} (Γ : context) (A B C C' n n' u u' : term) :
    [Γ |-[ de ] n ~ n' : tSigW gr A B] ->
    [Γ,, tSigW gr A B |-[ de ] C ≅ C'] ->
    [Γ,, A,, B |-[ de ] u ≅ u' : prodRecMotive gr A B C] ->
    well_typed (ta := de) Γ (tProdRec r gr C n u) × well_typed (ta := de) Γ (tProdRec r gr C' n' u') ->
    [Γ |-[ de ] tProdRec r gr C n u ~ tProdRec r gr C' n' u' : C[n..]].
  Proof.
    intros.
    now econstructor.
  Qed.

  (** The annotations of two [listrec]s whose scrutinees are neutrally convertible. *)
  Lemma listElim_neu_annot {gp gq gr} (Γ : context) (A A' A'' P P' hn hn' hc hc' n n' : term) :
    [Γ |-[ de ] n ~ n' : tList A''] ->
    well_typed (ta := de) Γ (tListElim gp gq gr A P hn hc n) ×
      well_typed (ta := de) Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    [× [Γ |-[ de ] A'' ≅ A], [Γ |-[ de ] A ≅ A'], [Γ |-[ de ] A],
      [Γ,, tList A |-[ de ] P], [Γ,, tList A' |-[ de ] P'],
      [Γ |-[ de ] hn : P[(tNil A)..]], [Γ |-[ de ] hn' : P'[(tNil A')..]],
      [Γ |-[ de ] hc : elimConsHypTy gp gq gr A P]
      & [Γ |-[ de ] hc' : elimConsHypTy gp gq gr A' P']].
  Proof.
    intros * [? Hu1 Hu2]%conv_neu_typing_unique
      [[? (?&[-> HA HP Hhn Hhc Hn]&?)%termGen'] [? (?&[-> HA' HP' Hhn' Hhc' Hn']&?)%termGen']].
    pose proof (list_ty_inj (Hu1 _ Hn)) as e1.
    pose proof (list_ty_inj (Hu2 _ Hn')) as e2.
    split; tea.
    eapply TypeTrans; [eapply TypeSym|]; eassumption.
  Qed.

  Lemma neuListElimCong_prem0 {gp gq gr} (Γ : context) (A A' P P' hn hn' hc hc' n n' : term) :
    well_typed (ta := de) Γ (tListElim gp gq gr A P hn hc n) ×
      well_typed (ta := de) Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    well_typed (ta := de) Γ n × well_typed (ta := de) Γ n'.
  Proof.
    intros * [[? (?&[->]&?)%termGen'] [? (?&[->]&?)%termGen']].
    split ; now eexists.
  Qed.

  Lemma neuListElimCong_prem1 {gp gq gr} (Γ : context) (A A' A'' P P' hn hn' hc hc' n n' : term) :
    [Γ |-[ de ] n ~ n' : tList A''] ->
    well_typed (ta := de) Γ (tListElim gp gq gr A P hn hc n) ×
      well_typed (ta := de) Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    [Γ,, tList A |-[ de ] P] × [Γ,, tList A |-[ de ] P'].
  Proof.
    intros * Hn Hw.
    destruct (listElim_neu_annot Γ A A' A'' P P' hn hn' hc hc' n n' Hn Hw) as [? HAA' HA HP HP'].
    split; [assumption|].
    assert [Γ |-[de] A'] by boundary.
    eapply stability1 ; [..|eassumption] ; tea.
    all: now constructor.
  Qed.

  Lemma neuListElimCong_prem2 {gp gq gr} (Γ : context) (A A' A'' P P' hn hn' hc hc' n n' : term) :
    [Γ |-[ de ] n ~ n' : tList A''] ->
    [Γ,, tList A |-[ de ] P ≅ P'] ->
    well_typed (ta := de) Γ (tListElim gp gq gr A P hn hc n) ×
      well_typed (ta := de) Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    [Γ |-[ de ] hn : P[(tNil A)..]] × [Γ |-[ de ] hn' : P[(tNil A)..]].
  Proof.
    intros * Hn HPP' Hw.
    destruct (listElim_neu_annot Γ A A' A'' P P' hn hn' hc hc' n n' Hn Hw) as [? HAA' HA HP HP' Hhn Hhn'].
    split; [assumption|].
    eapply wfTermConv; [eassumption|].
    eapply TypeSym. eapply typing_subst1; [|exact HPP'].
    eapply TermNilCong; tea. now eapply TypeRefl.
  Qed.

  Lemma neuListElimCong_prem3 {gp gq gr} (Γ : context) (A A' A'' P P' hn hn' hc hc' n n' : term) :
    [Γ |-[ de ] n ~ n' : tList A''] ->
    [Γ,, tList A |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hn ≅ hn' : P[(tNil A)..]] ->
    well_typed (ta := de) Γ (tListElim gp gq gr A P hn hc n) ×
      well_typed (ta := de) Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    [Γ |-[ de ] hc : elimConsHypTy gp gq gr A P] × [Γ |-[ de ] hc' : elimConsHypTy gp gq gr A P].
  Proof.
    intros * Hn HPP' _ Hw.
    destruct (listElim_neu_annot Γ A A' A'' P P' hn hn' hc hc' n n' Hn Hw) as [? HAA' HA HP HP' Hhn Hhn' Hhc Hhc'].
    split; [assumption|].
    eapply wfTermConv; [eassumption|].
    eapply TypeSym. now eapply elimConsHypTy_conv.
  Qed.

  Lemma neuListElimCong_concl {gp gq gr} (Γ : context) (A A' A'' P P' hn hn' hc hc' n n' : term) :
    [Γ |-[ de ] n ~ n' : tList A''] ->
    [Γ,, tList A |-[ de ] P ≅ P'] ->
    [Γ |-[ de ] hn ≅ hn' : P[(tNil A)..]] ->
    [Γ |-[ de ] hc ≅ hc' : elimConsHypTy gp gq gr A P] ->
    well_typed (ta := de) Γ (tListElim gp gq gr A P hn hc n) ×
      well_typed (ta := de) Γ (tListElim gp gq gr A' P' hn' hc' n') ->
    [Γ |-[ de ] tListElim gp gq gr A P hn hc n ~ tListElim gp gq gr A' P' hn' hc' n' : P[n..]].
  Proof.
    intros * Hn HPP' ? ? Hw.
    destruct (listElim_neu_annot Γ A A' A'' P P' hn hn' hc hc' n n' Hn Hw) as [e1 HAA' HA].
    econstructor; tea.
    eapply neuConvConv; [eassumption|]. now constructor.
  Qed.

  Lemma neuConvRed_prem0 (Γ : context) (m n : term) :
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    easy.
  Qed.

  Lemma neuConvRed_concl (Γ : context) (m n A A' : term) :
    [Γ |-[ de ] m ~ n : A] ->
    [A ⤳* A'] ->
    whnf A' ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n ->
    [Γ |-[ de ] m ~ n : A'].
  Proof.
    eintros * ? ?%subject_reduction_type%reddecl_conv ? [] ; refold.
    2: boundary.
    now econstructor.
  Qed.

  Lemma termConvRed_prem3 (Γ : context) (t t' u u' A A' : term) :
    [A ⤳* A'] ->
    [t ⤳* t'] ->
    [u ⤳* u'] ->
    [Γ |-[ de ] t : A] × [Γ |-[ de ] u : A] -> [Γ |-[ de ] t' : A'] × [Γ |-[ de ] u' : A'].
  Proof.
    eintros * HA Ht Hu [].
    eapply subject_reduction_type, reddecl_conv in HA.
    2: boundary.
    eapply subject_reduction in Ht ; tea.
    eapply subject_reduction in Hu ; tea.
    split.
    all: econstructor ; tea.
    all: boundary.
  Qed.

  Lemma termConvRed_concl (Γ : context) (t t' u u' A A' : term) :
    [A ⤳* A'] ->
    [t ⤳* t'] ->
    [u ⤳* u'] ->
    [Γ |-[ de ] t' ≅ u' : A'] -> [Γ |-[ de ] t : A] × [Γ |-[ de ] u : A] -> [Γ |-[ de ] t ≅ u : A].
  Proof.
    eintros * HA Ht Hu ? [].
    eapply subject_reduction_type, reddecl_conv in HA.
    2: boundary.
    eapply subject_reduction, RedConvTeC in Ht ; tea.
    eapply subject_reduction, RedConvTeC in Hu ; tea.
    etransitivity ; tea.
    etransitivity.
    1: now econstructor.
    now symmetry.
  Qed.

  Lemma termPiCongAlg_prem0 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tProd gr A B : U] × [Γ |-[ de ] tProd gr A' B' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    intros * [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    now split.
  Qed.

  Lemma termPiCongAlg_prem1 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tProd gr A B : U] × [Γ |-[ de ] tProd gr A' B' : U] ->
    [Γ,, A |-[ de ] B : U] × [Γ,, A |-[ de ] B' : U].
  Proof.
    intros * ? [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    split.
    1: eassumption.
    eapply stability1 ; tea.
    now constructor.
  Qed.

  Lemma termPiCongAlg_concl {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ,, A |-[ de ] B ≅ B' : U] ->
    [Γ |-[ de ] tProd gr A B : U] × [Γ |-[ de ] tProd gr A' B' : U] ->
    [Γ |-[ de ] tProd gr A B ≅ tProd gr A' B' : U].
  Proof.
    intros.
    constructor ; tea.
    boundary.
  Qed.

  Lemma termSuccCongAlg_prem0 (Γ : context) (t t' : term) :
    [Γ |-[ de ] tSucc t : tNat] × [Γ |-[ de ] tSucc t' : tNat] ->
    [Γ |-[ de ] t : tNat] × [Γ |-[ de ] t' : tNat].
  Proof.
    now intros * [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
  Qed.
  
  Lemma termSuccCongAlg_concl (Γ : context) (t t' : term) :
    [Γ |-[ de ] t ≅ t' : tNat] ->
    [Γ |-[ de ] tSucc t : tNat] × [Γ |-[ de ] tSucc t' : tNat] ->
    [Γ |-[ de ] tSucc t ≅ tSucc t' : tNat].
  Proof.
    now constructor.
  Qed.

  Lemma termFunConvAlg_prem2 {gr} (Γ : context) (f g A B : term) :
    whnf f ->
    whnf g ->
    [Γ |-[ de ] f : tProd gr A B] × [Γ |-[ de ] g : tProd gr A B] ->
    [Γ,, A |-[ de ] tApp gr f⟨↑⟩ (tRel 0) : B] × [Γ,, A |-[ de ] tApp gr g⟨↑⟩ (tRel 0) : B].
  Proof.
    intros * ?? [?%typing_eta' ?%typing_eta'].
    now split.
  Qed.

  Lemma termFunConvAlg_concl {gr} (Γ : context) (f g A B : term) :
    whnf f ->
    whnf g ->
    [Γ,, A |-[ de ] tApp gr f⟨↑⟩ (tRel 0) ≅ tApp gr g⟨↑⟩ (tRel 0) : B] ->
    [Γ |-[ de ] f : tProd gr A B] × [Γ |-[ de ] g : tProd gr A B] -> [Γ |-[ de ] f ≅ g : tProd gr A B].
  Proof.
    intros * ?? ? [].
    etransitivity; [|now eapply TermFunEta].
    etransitivity; [symmetry; now eapply TermFunEta|].
    econstructor ; tea.
    2-3: constructor.
    all: boundary.
  Qed.

  Lemma termSigCongAlg_prem0 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tSig gr A B : U] × [Γ |-[ de ] tSig gr A' B' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    intros * [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    now split.
  Qed.

  Lemma termSigCongAlg_prem1 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tSig gr A B : U] × [Γ |-[ de ] tSig gr A' B' : U] ->
    [Γ,, A |-[ de ] B : U] × [Γ,, A |-[ de ] B' : U].
  Proof.
    intros * ? [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    split.
    1: eassumption.
    eapply stability1 ; tea.
    now constructor.
  Qed.

  Lemma termSigCongAlg_concl {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ,, A |-[ de ] B ≅ B' : U] ->
    [Γ |-[ de ] tSig gr A B : U] × [Γ |-[ de ] tSig gr A' B' : U] ->
    [Γ |-[ de ] tSig gr A B ≅ tSig gr A' B' : U].
  Proof.
    intros.
    constructor ; tea.
    boundary.
  Qed.

  Lemma termPairConvAlg_prem2 {gr} (Γ : context) (p q A B : term) :
    whnf p ->
    whnf q ->
    [Γ |-[ de ] p : tSig gr A B] × [Γ |-[ de ] q : tSig gr A B] ->
    [Γ |-[ de ] tFst gr p : A] × [Γ |-[ de ] tFst gr q : A].
  Proof.
    intros * ?? [].
    split.
    all: now econstructor.
  Qed.

  Lemma termPairConvAlg_prem3 {gr} (Γ : context) (p q A B : term) :
    whnf p ->
    whnf q ->
    [Γ |-[ de ] tFst gr p ≅ tFst gr q : A] ->
    [Γ |-[ de ] p : tSig gr A B] × [Γ |-[ de ] q : tSig gr A B] ->
    [Γ |-[ de ] tSnd gr p : B[(tFst gr p)..]] × [Γ |-[ de ] tSnd gr q : B[(tFst gr p)..]].
  Proof.
    intros * ?? ? [Hp ].
    split.
    1: now econstructor.
    econstructor.
    1: now econstructor.
    eapply typing_subst1.
    1: now symmetry.
    constructor.
    now eapply boundary, sig_ty_inv in Hp as [].
  Qed.

  Lemma termPairConvAlg_concl {gr} (Γ : context) (p q A B : term) :
    whnf p ->
    whnf q ->
    [Γ |-[ de ] tFst gr p ≅ tFst gr q : A] ->
    [Γ |-[ de ] tSnd gr p ≅ tSnd gr q : B[(tFst gr p)..]] ->
    [Γ |-[ de ] p : tSig gr A B] × [Γ |-[ de ] q : tSig gr A B] -> [Γ |-[ de ] p ≅ q : tSig gr A B].
  Proof.
    intros * ?? ? ? [Hp].
    etransitivity; [|now eapply TermPairEta].
    etransitivity; [symmetry; now eapply TermPairEta|].
    eapply boundary, sig_ty_inv in Hp as [].
    econstructor ; tea.
    all: constructor ; boundary.
  Qed.

  Lemma termIdCongAlg_prem0 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    now intros * [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
  Qed.
  
  Lemma termIdCongAlg_prem1 (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] x : A] × [Γ |-[ de ] x' : A].
  Proof.
    intros * ? [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    split.
    1: assumption.
    econstructor ; tea.
    now constructor. 
  Qed.

  Lemma termIdCongAlg_prem2  (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] y : A] × [Γ |-[ de ] y' : A].
  Proof.
    intros * ?? [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    split.
    1: assumption.
    econstructor ; tea.
    now constructor. 
  Qed.

  Lemma termIdCongAlg_concl (Γ : context) (A A' x x' y y' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] x ≅ x' : A] ->
    [Γ |-[ de ] y ≅ y' : A] ->
    [Γ |-[ de ] tId A x y : U] × [Γ |-[ de ] tId A' x' y' : U] ->
    [Γ |-[ de ] tId A x y ≅ tId A' x' y' : U].
  Proof.
    intros * ??? [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
    now econstructor.
  Qed.

  Lemma termIdReflCong_concl (Γ : context) (A A' A'' x x' y y' z z' p p' : term) :
    [Γ |-[ de ] tRefl A x y p : tId A'' z z'] × [Γ |-[ de ] tRefl A' x' y' p' : tId A'' z z'] ->
    [Γ |-[ de ] tRefl A x y p ≅ tRefl A' x' y' p' : tId A'' z z'].
  Proof.
    intros * [[? [[-> ? ? ? ?] Hid]]%termGen' [? [[-> ? ? ? ?] Hid']]%termGen'].
    pose proof Hid as [eA ex ey]%id_ty_inj.
    pose proof Hid' as [eA' ex' ey']%id_ty_inj.
    assert (eAA' : [Γ |-[de] A ≅ A']) by (eapply TypeTrans; [exact eA|now eapply TypeSym]).
    eapply TermConv; [|exact Hid].
    eapply TermReflCong; tea.
    - eapply TermTrans; [exact ex|].
      eapply TermSym; eapply TermConv; [exact ex'|now eapply TypeSym].
    - eapply TermTrans; [exact ey|].
      eapply TermSym; eapply TermConv; [exact ey'|now eapply TypeSym].
  Qed.

  Lemma termSigWCongAlg_prem0 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] tSigW gr A B : U] × [Γ |-[ de ] tSigW gr A' B' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    intros * [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    now split.
  Qed.

  Lemma termSigWCongAlg_prem1 {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tSigW gr A B : U] × [Γ |-[ de ] tSigW gr A' B' : U] ->
    [Γ,, A |-[ de ] B : U] × [Γ,, A |-[ de ] B' : U].
  Proof.
    intros * ? [[? [[->] _]]%termGen' [? [[->] _]]%termGen'].
    split.
    1: eassumption.
    eapply stability1 ; tea.
    now constructor.
  Qed.

  Lemma termSigWCongAlg_concl {gr} (Γ : context) (A B A' B' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ,, A |-[ de ] B ≅ B' : U] ->
    [Γ |-[ de ] tSigW gr A B : U] × [Γ |-[ de ] tSigW gr A' B' : U] ->
    [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B' : U].
  Proof.
    intros.
    constructor ; tea.
    boundary.
  Qed.

  Lemma termPairWCongAlg_prem0 {gr} (Γ : context) (A B A' B' A'' B'' a a' b b' : term) :
    [Γ |-[ de ] tPairW gr A' B' a b : tSigW gr A B] × [Γ |-[ de ] tPairW gr A'' B'' a' b' : tSigW gr A B] ->
    [Γ |-[ de ] a : A] × [Γ |-[ de ] a' : A].
  Proof.
    intros * [[? [[->] e1]]%termGen' [? [[->] e2]]%termGen'].
    eapply sigW_ty_inj in e1 as [], e2 as [].
    split ; now eapply wfTermConv.
  Qed.

  Lemma termPairWCongAlg_prem1 {gr} (Γ : context) (A B A' B' A'' B'' a a' b b' : term) :
    [Γ |-[ de ] a ≅ a' : A] ->
    [Γ |-[ de ] tPairW gr A' B' a b : tSigW gr A B] × [Γ |-[ de ] tPairW gr A'' B'' a' b' : tSigW gr A B] ->
    [Γ |-[ de ] b : B[a..]] × [Γ |-[ de ] b' : B[a..]].
  Proof.
    intros * ha [[? [[-> ?? ha1 hb1] e1]]%termGen' [? [[-> ?? ha2 hb2] e2]]%termGen'].
    assert [Γ |-[de] tSigW gr A B] as [? HB]%sigW_ty_inv by boundary.
    eapply sigW_ty_inj in e1 as [], e2 as [].
    split.
    - eapply wfTermConv ; tea.
      eapply typing_subst1 ; tea.
      now eapply TermRefl.
    - eapply wfTermConv ; tea.
      eapply TypeTrans.
      + eapply typing_subst1 ; tea.
        now eapply TermRefl.
      + eapply typing_subst1.
        1: now eapply TermSym.
        eapply TypeRefl ; boundary.
  Qed.

  Lemma termPairWCongAlg_concl {gr} (Γ : context) (A B A' B' A'' B'' a a' b b' : term) :
    [Γ |-[ de ] a ≅ a' : A] ->
    [Γ |-[ de ] b ≅ b' : B[a..]] ->
    [Γ |-[ de ] tPairW gr A' B' a b : tSigW gr A B] × [Γ |-[ de ] tPairW gr A'' B'' a' b' : tSigW gr A B] ->
    [Γ |-[ de ] tPairW gr A' B' a b ≅ tPairW gr A'' B'' a' b' : tSigW gr A B].
  Proof.
    intros * ha hb [[? [[-> ?? ha1 hb1] e1]]%termGen' [? [[-> ?? ha2 hb2] e2]]%termGen'].
    assert [Γ |-[de] tSigW gr A B] as [] %sigW_ty_inv by boundary.
    eapply TermPairWCong ; tea.
    all: now eapply TypeSym.
  Qed.

  Lemma termListCongAlg_prem0 (Γ : context) (A A' : term) :
    [Γ |-[ de ] tList A : U] × [Γ |-[ de ] tList A' : U] ->
    [Γ |-[ de ] A : U] × [Γ |-[ de ] A' : U].
  Proof.
    now intros * [(?&[->]&?)%termGen' (?&[->]&?)%termGen'].
  Qed.

  Lemma termListCongAlg_concl (Γ : context) (A A' : term) :
    [Γ |-[ de ] A ≅ A' : U] ->
    [Γ |-[ de ] tList A : U] × [Γ |-[ de ] tList A' : U] ->
    [Γ |-[ de ] tList A ≅ tList A' : U].
  Proof.
    intros. now constructor.
  Qed.

  Lemma termNilCongAlg_concl (Γ : context) (A A' A'' : term) :
    [Γ |-[ de ] tNil A' : tList A] × [Γ |-[ de ] tNil A'' : tList A] ->
    [Γ |-[ de ] tNil A' ≅ tNil A'' : tList A].
  Proof.
    intros * [[? [[-> ?] e1%list_ty_inj]]%termGen' [? [[-> ?] e2%list_ty_inj]]%termGen'].
    eapply TermNilCong.
    - refold; boundary.
    - now eapply TypeSym.
    - now eapply TypeSym.
  Qed.

  Lemma termConsCongAlg_prem0 (Γ : context) (A A' A'' hd hd' tl tl' : term) :
    [Γ |-[ de ] tCons A' hd tl : tList A] × [Γ |-[ de ] tCons A'' hd' tl' : tList A] ->
    [Γ |-[ de ] hd : A] × [Γ |-[ de ] hd' : A].
  Proof.
    intros * [[? [[-> ? ? ?] e1%list_ty_inj]]%termGen' [? [[-> ? ? ?] e2%list_ty_inj]]%termGen'].
    split; now eapply wfTermConv.
  Qed.

  Lemma termConsCongAlg_prem1 (Γ : context) (A A' A'' hd hd' tl tl' : term) :
    [Γ |-[ de ] hd ≅ hd' : A] ->
    [Γ |-[ de ] tCons A' hd tl : tList A] × [Γ |-[ de ] tCons A'' hd' tl' : tList A] ->
    [Γ |-[ de ] tl : tList A] × [Γ |-[ de ] tl' : tList A].
  Proof.
    intros * _ [[? [[-> ? ? ?] e1]]%termGen' [? [[-> ? ? ?] e2]]%termGen'].
    split; now eapply wfTermConv.
  Qed.

  Lemma termConsCongAlg_concl (Γ : context) (A A' A'' hd hd' tl tl' : term) :
    [Γ |-[ de ] hd ≅ hd' : A] ->
    [Γ |-[ de ] tl ≅ tl' : tList A] ->
    [Γ |-[ de ] tCons A' hd tl : tList A] × [Γ |-[ de ] tCons A'' hd' tl' : tList A] ->
    [Γ |-[ de ] tCons A' hd tl ≅ tCons A'' hd' tl' : tList A].
  Proof.
    intros * ? ? [[? [[-> ? ? ?] e1%list_ty_inj]]%termGen' [? [[-> ? ? ?] e2%list_ty_inj]]%termGen'].
    eapply TermConsCong; tea.
    - refold; boundary.
    - now eapply TypeSym.
    - now eapply TypeSym.
  Qed.

  Lemma termNeuConvAlg_prem0 (Γ : context) (m n P : term) :
    [Γ |-[ de ] m : P] × [Γ |-[ de ] n : P] ->
    well_typed (ta := de) Γ m × well_typed (ta := de) Γ n.
  Proof.
    intros * [].
    split ; now eexists.
  Qed.

  Lemma termNeuConvAlg_concl (Γ : context) (m n T P : term) :
    [Γ |-[ de ] m ~ n : T] ->
    isPosType P -> [Γ |-[ de ] m : P] × [Γ |-[ de ] n : P] -> [Γ |-[ de ] m ≅ n : P].
  Proof.
    intros * ? ? [].
    apply conv_neu_sound.
    econstructor ; tea.
    now eapply conv_neu_typing.
  Qed.

  Lemma typePrfCongAlg_prem0 (Γ : context) (P P' : term) :
    [Γ |-[ de ] tPrf P] × [Γ |-[ de ] tPrf P'] ->
    [Γ |-[ de ] P : tProp] × [Γ |-[ de ] P' : tProp].
  Proof.
    now intros [?%prf_ty_inv ?%prf_ty_inv].
  Qed.

  Lemma typePrfCongAlg_concl (Γ : context) (P P' : term) :
    [Γ |-[ de ] P ≅ P' : tProp] ->
    [Γ |-[ de ] tPrf P] × [Γ |-[ de ] tPrf P'] ->
    [Γ |-[ de ] tPrf P ≅ tPrf P'].
  Proof.
    intros ? _; now constructor.
  Qed.

  Lemma neuPAbsurdCongAlg_prem0 (Γ : context) (A A' e e' : term) :
    well_typed (ta := de) Γ (tPAbsurd A e) × well_typed (ta := de) Γ (tPAbsurd A' e') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros [[? (?&[-> ??]&?)%termGen'] [? (?&[-> ??]&?)%termGen']]; now split.
  Qed.

  Lemma neuPAbsurdCongAlg_concl (Γ : context) (A A' e e' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ (tPAbsurd A e) × well_typed (ta := de) Γ (tPAbsurd A' e') ->
    [Γ |-[ de ] tPAbsurd A e ~ tPAbsurd A' e' : A].
  Proof.
    intros ? [[? (?&[-> ??]&?)%termGen'] [? (?&[-> ??]&?)%termGen']].
    now econstructor.
  Qed.

  (** *** Stage OB: stuck equalities and casts *)

  (** The pre-condition of the conclusion comes first in these lemmas: it fixes every variable,
      so that [eauto] in the discipline below closes the remaining premises without guessing. *)

  Lemma obs_neu_ty_conv (Γ : context) (A A' : term) :
    [Γ |-[ de ] A ~ A' : U] -> [Γ |-[ de ] A ≅ A'].
  Proof.
    intros h; exact (convUniv (conv_neu_sound _ _ _ _ h)).
  Qed.

  Lemma obs_neu_retype_l (Γ : context) (T T' m n : term) :
    [Γ |-[ de ] m ~ n : T] -> [Γ |-[ de ] m : T'] -> [Γ |-[ de ] m ~ n : T'].
  Proof.
    intros h hm; pose proof h as [_ hu _]%conv_neu_typing_unique.
    eapply neuConvConv; [exact h|now eapply hu].
  Qed.

  Lemma obs_pairW_grade {Γ g0 gr A0 B0 a1 a2 A B} :
    [Γ |-[ de ] tPairW g0 A0 B0 a1 a2 : tSigW gr A B] -> g0 = gr.
  Proof.
    intros [? [[->] e]]%termGen'; now eapply sigW_ty_inj_grade in e.
  Qed.

  Lemma obs_sigW_conv {gr} (Γ : context) (A A' B B' : term) :
    [Γ |-[ de ] A ≅ A'] -> [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B'].
  Proof.
    intros; econstructor; tea; boundary.
  Qed.

  (** Pre-conditions of stuck equalities. *)

  Lemma obs_eq_wt_ty (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros [[? (?&[-> ? ? ?]&?)%termGen'] [? (?&[-> ? ? ?]&?)%termGen']]; now split.
  Qed.

  Lemma obs_eq_wt_inv (Γ : context) (A A' a a' b b' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    [× [Γ |-[ de ] a : A], [Γ |-[ de ] a' : A], [Γ |-[ de ] b : A] & [Γ |-[ de ] b' : A]].
  Proof.
    intros HA [[? (?&[-> ? ? ?]&?)%termGen'] [? (?&[-> ? ? ?]&?)%termGen']].
    split; first [eassumption | eapply wfTermConv; [eassumption|now eapply TypeSym]].
  Qed.

  Lemma obs_eq_wt_left (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    well_typed (ta := de) Γ a × well_typed (ta := de) Γ a'.
  Proof.
    intros [[? (?&[-> ? ha ?]&?)%termGen'] [? (?&[-> ? ha' ?]&?)%termGen']].
    split; eexists; [exact ha|exact ha'].
  Qed.

  (** [H] is the post-condition of the previous premise, only there to be consumed. *)
  Lemma obs_eq_wt_right {X : Type} (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    X ->
    well_typed (ta := de) Γ b × well_typed (ta := de) Γ b'.
  Proof.
    intros [[? (?&[-> ? ? hb]&?)%termGen'] [? (?&[-> ? ? hb']&?)%termGen']] _.
    split; eexists; [exact hb|exact hb'].
  Qed.

  Lemma neuEqCongAlg_prem2 (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    whne A -> whne A' ->
    well_typed (ta := de) Γ A × well_typed (ta := de) Γ A'.
  Proof.
    intros []%obs_eq_wt_ty ??.
    split; eexists; now eapply neutral_ty_inv.
  Qed.

  Lemma neuEqCongAlg_prem3 (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    [Γ |-[ de ] A ~ A' : U] ->
    [Γ |-[ de ] a : A] × [Γ |-[ de ] a' : A].
  Proof.
    intros Hw HA%obs_neu_ty_conv.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HA Hw) as []; now split.
  Qed.

  Lemma neuEqCongAlg_prem4 (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    [Γ |-[ de ] A ~ A' : U] ->
    [Γ |-[ de ] a ≅ a' : A] ->
    [Γ |-[ de ] b : A] × [Γ |-[ de ] b' : A].
  Proof.
    intros Hw HA%obs_neu_ty_conv _.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HA Hw) as []; now split.
  Qed.

  Lemma neuEqCongAlg_concl (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq A a b) × well_typed (ta := de) Γ (tEq A' a' b') ->
    [Γ |-[ de ] A ~ A' : U] ->
    [Γ |-[ de ] a ≅ a' : A] ->
    [Γ |-[ de ] b ≅ b' : A] ->
    [Γ |-[ de ] tEq A a b ~ tEq A' a' b' : tProp].
  Proof.
    intros; now eapply neuConvEq.
  Qed.

  Lemma neuEqNatLAlg_prem1 (Γ : context) (a a' b b' : term) :
    well_typed (ta := de) Γ (tEq tNat a b) × well_typed (ta := de) Γ (tEq tNat a' b') ->
    [Γ |-[ de ] a ~ a' : tNat] ->
    [Γ |-[ de ] b : tNat] × [Γ |-[ de ] b' : tNat].
  Proof.
    intros [[? (?&[-> ? ? ?]&?)%termGen'] [? (?&[-> ? ? ?]&?)%termGen']] _; now split.
  Qed.

  Lemma neuEqNatLAlg_concl (Γ : context) (a a' b b' : term) :
    well_typed (ta := de) Γ (tEq tNat a b) × well_typed (ta := de) Γ (tEq tNat a' b') ->
    [Γ |-[ de ] a ~ a' : tNat] ->
    [Γ |-[ de ] b ≅ b' : tNat] ->
    [Γ |-[ de ] tEq tNat a b ~ tEq tNat a' b' : tProp].
  Proof.
    intros; now eapply neuConvEqNatL.
  Qed.

  Lemma neuEqNatZeroRAlg_concl (Γ : context) (b b' : term) :
    well_typed (ta := de) Γ (tEq tNat tZero b) × well_typed (ta := de) Γ (tEq tNat tZero b') ->
    [Γ |-[ de ] b ~ b' : tNat] ->
    [Γ |-[ de ] tEq tNat tZero b ~ tEq tNat tZero b' : tProp].
  Proof.
    intros; now eapply neuConvEqNatZeroR.
  Qed.

  Lemma neuEqNatSuccRAlg_prem0 (Γ : context) (m m' b b' : term) :
    well_typed (ta := de) Γ (tEq tNat (tSucc m) b) × well_typed (ta := de) Γ (tEq tNat (tSucc m') b') ->
    [Γ |-[ de ] m : tNat] × [Γ |-[ de ] m' : tNat].
  Proof.
    intros [[? (?&[-> ? hm ?]&?)%termGen'] [? (?&[-> ? hm' ?]&?)%termGen']].
    split; eapply obs_succ_inv; eassumption.
  Qed.

  Lemma neuEqNatSuccRAlg_concl (Γ : context) (m m' b b' : term) :
    well_typed (ta := de) Γ (tEq tNat (tSucc m) b) × well_typed (ta := de) Γ (tEq tNat (tSucc m') b') ->
    [Γ |-[ de ] m ≅ m' : tNat] ->
    [Γ |-[ de ] b ~ b' : tNat] ->
    [Γ |-[ de ] tEq tNat (tSucc m) b ~ tEq tNat (tSucc m') b' : tProp].
  Proof.
    intros; now eapply neuConvEqNatSuccR.
  Qed.

  Lemma obs_eqList_wt_ty (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) a b) × well_typed (ta := de) Γ (tEq (tList A') a' b') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros [?%list_ty_inv ?%list_ty_inv]%obs_eq_wt_ty; now split.
  Qed.

  Lemma neuEqListLAlg_prem1 (Γ : context) (A A' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) a b) × well_typed (ta := de) Γ (tEq (tList A') a' b') ->
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ a × well_typed (ta := de) Γ a'.
  Proof.
    intros Hw _; now eapply obs_eq_wt_left.
  Qed.

  Lemma neuEqListLAlg_prem2 (Γ : context) (A A' A'' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) a b) × well_typed (ta := de) Γ (tEq (tList A') a' b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] a ~ a' : tList A''] ->
    [Γ |-[ de ] b : tList A] × [Γ |-[ de ] b' : tList A].
  Proof.
    intros Hw HA _.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ (TypeListCong HA) Hw) as []; now split.
  Qed.

  Lemma neuEqListLAlg_concl (Γ : context) (A A' A'' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) a b) × well_typed (ta := de) Γ (tEq (tList A') a' b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] a ~ a' : tList A''] ->
    [Γ |-[ de ] b ≅ b' : tList A] ->
    [Γ |-[ de ] tEq (tList A) a b ~ tEq (tList A') a' b' : tProp].
  Proof.
    intros Hw HA Ha Hb.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ (TypeListCong HA) Hw) as [].
    eapply neuConvEqListL.
    - now eapply TypeListCong.
    - eapply obs_neu_retype_l; eassumption.
    - exact Hb.
  Qed.

  Lemma neuEqListNilRAlg_prem1 (Γ : context) (A A' A0 A0' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) (tNil A0) b) ×
      well_typed (ta := de) Γ (tEq (tList A') (tNil A0') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    well_typed (ta := de) Γ b × well_typed (ta := de) Γ b'.
  Proof.
    now eapply obs_eq_wt_right.
  Qed.

  Lemma neuEqListNilRAlg_concl (Γ : context) (A A' A'' A0 A0' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) (tNil A0) b) ×
      well_typed (ta := de) Γ (tEq (tList A') (tNil A0') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] b ~ b' : tList A''] ->
    [Γ |-[ de ] tEq (tList A) (tNil A0) b ~ tEq (tList A') (tNil A0') b' : tProp].
  Proof.
    intros Hw HA Hb.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ (TypeListCong HA) Hw) as [].
    eapply neuConvEqListNilR.
    - now eapply TypeListCong.
    - eapply termNilCongAlg_concl; split; eassumption.
    - eapply obs_neu_retype_l; eassumption.
  Qed.

  Lemma neuEqListConsRAlg_prem1 (Γ : context) (A A' A0 A0' h h' t t' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) (tCons A0 h t) b) ×
      well_typed (ta := de) Γ (tEq (tList A') (tCons A0' h' t') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] h : A] × [Γ |-[ de ] h' : A].
  Proof.
    intros Hw HA.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ (TypeListCong HA) Hw) as [].
    eapply termConsCongAlg_prem0; split; eassumption.
  Qed.

  Lemma neuEqListConsRAlg_prem2 (Γ : context) (A A' A0 A0' h h' t t' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) (tCons A0 h t) b) ×
      well_typed (ta := de) Γ (tEq (tList A') (tCons A0' h' t') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] h ≅ h' : A] ->
    [Γ |-[ de ] t : tList A] × [Γ |-[ de ] t' : tList A].
  Proof.
    intros Hw HA Hh.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ (TypeListCong HA) Hw) as [].
    eapply termConsCongAlg_prem1; [exact Hh|split; eassumption].
  Qed.

  Lemma neuEqListConsRAlg_prem3 (Γ : context) (A A' A0 A0' h h' t t' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) (tCons A0 h t) b) ×
      well_typed (ta := de) Γ (tEq (tList A') (tCons A0' h' t') b') ->
    [Γ |-[ de ] t ≅ t' : tList A] ->
    well_typed (ta := de) Γ b × well_typed (ta := de) Γ b'.
  Proof.
    now eapply obs_eq_wt_right.
  Qed.

  Lemma neuEqListConsRAlg_concl (Γ : context) (A A' A'' A0 A0' h h' t t' b b' : term) :
    well_typed (ta := de) Γ (tEq (tList A) (tCons A0 h t) b) ×
      well_typed (ta := de) Γ (tEq (tList A') (tCons A0' h' t') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] h ≅ h' : A] ->
    [Γ |-[ de ] t ≅ t' : tList A] ->
    [Γ |-[ de ] b ~ b' : tList A''] ->
    [Γ |-[ de ] tEq (tList A) (tCons A0 h t) b ~ tEq (tList A') (tCons A0' h' t') b' : tProp].
  Proof.
    intros Hw HA Hh Ht Hb.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ (TypeListCong HA) Hw) as [].
    eapply neuConvEqListConsR.
    - now eapply TypeListCong.
    - eapply termConsCongAlg_concl; [exact Hh|exact Ht|split; eassumption].
    - eapply obs_neu_retype_l; eassumption.
  Qed.

  Lemma obs_eqSigW_wt_ty {gr} (Γ : context) (A A' B B' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) a b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') a' b') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros [[]%sigW_ty_inv []%sigW_ty_inv]%obs_eq_wt_ty; now split.
  Qed.

  Lemma obs_eqSigW_wt_ty1 {gr} (Γ : context) (A A' B B' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) a b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') a' b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B] × [Γ,, A |-[ de ] B'].
  Proof.
    intros [[]%sigW_ty_inv []%sigW_ty_inv]%obs_eq_wt_ty ?.
    split; [assumption|].
    now eapply stability1.
  Qed.

  Lemma neuEqSigWLAlg_prem2 {gr} (Γ : context) (A A' B B' a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) a b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') a' b') ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    well_typed (ta := de) Γ a × well_typed (ta := de) Γ a'.
  Proof.
    intros Hw _; now eapply obs_eq_wt_left.
  Qed.

  Lemma neuEqSigWLAlg_prem3 {gr} (Γ : context) (A A' B B' T a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) a b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') a' b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] a ~ a' : T] ->
    [Γ |-[ de ] b : tSigW gr A B] × [Γ |-[ de ] b' : tSigW gr A B].
  Proof.
    intros Hw HA HB _.
    assert (HS : [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B']) by now eapply obs_sigW_conv.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HS Hw) as []; now split.
  Qed.

  Lemma neuEqSigWLAlg_concl {gr} (Γ : context) (A A' B B' T a a' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) a b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') a' b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] a ~ a' : T] ->
    [Γ |-[ de ] b ≅ b' : tSigW gr A B] ->
    [Γ |-[ de ] tEq (tSigW gr A B) a b ~ tEq (tSigW gr A' B') a' b' : tProp].
  Proof.
    intros Hw HA HB Ha Hb.
    assert (HS : [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B']) by now eapply obs_sigW_conv.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HS Hw) as [].
    eapply neuConvEqSigWL.
    - exact HS.
    - eapply obs_neu_retype_l; eassumption.
    - exact Hb.
  Qed.

  Lemma neuEqSigWRAlg_prem2 {gr g0 g0'} (Γ : context) (A A' B B' A0 A0' B0 B0' a1 a1' a2 a2' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] a1 : A] × [Γ |-[ de ] a1' : A].
  Proof.
    intros Hw HA HB.
    assert (HS : [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B']) by now eapply obs_sigW_conv.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HS Hw) as [h1 h2 _ _].
    pose proof (obs_pairW_grade h1); pose proof (obs_pairW_grade h2); subst.
    eapply termPairWCongAlg_prem0; split; eassumption.
  Qed.

  Lemma neuEqSigWRAlg_prem3 {gr g0 g0'} (Γ : context) (A A' B B' A0 A0' B0 B0' a1 a1' a2 a2' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] a1 ≅ a1' : A] ->
    [Γ |-[ de ] a2 : B[a1..]] × [Γ |-[ de ] a2' : B[a1..]].
  Proof.
    intros Hw HA HB Ha1.
    assert (HS : [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B']) by now eapply obs_sigW_conv.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HS Hw) as [h1 h2 _ _].
    pose proof (obs_pairW_grade h1); pose proof (obs_pairW_grade h2); subst.
    eapply termPairWCongAlg_prem1; [exact Ha1|split; eassumption].
  Qed.

  Lemma neuEqSigWRAlg_prem4 {gr g0 g0'} (Γ : context) (A A' B B' A0 A0' B0 B0' a1 a1' a2 a2' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b') ->
    [Γ |-[ de ] a2 ≅ a2' : B[a1..]] ->
    well_typed (ta := de) Γ b × well_typed (ta := de) Γ b'.
  Proof.
    now eapply obs_eq_wt_right.
  Qed.

  Lemma neuEqSigWRAlg_concl {gr g0 g0'} (Γ : context) (A A' B B' T A0 A0' B0 B0' a1 a1' a2 a2' b b' : term) :
    well_typed (ta := de) Γ (tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b) ×
      well_typed (ta := de) Γ (tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b') ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] a1 ≅ a1' : A] ->
    [Γ |-[ de ] a2 ≅ a2' : B[a1..]] ->
    [Γ |-[ de ] b ~ b' : T] ->
    [Γ |-[ de ] tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b
      ~ tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b' : tProp].
  Proof.
    intros Hw HA HB Ha1 Ha2 Hb.
    assert (HS : [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B']) by now eapply obs_sigW_conv.
    pose proof (obs_eq_wt_inv _ _ _ _ _ _ _ HS Hw) as [h1 h2 ? ?].
    pose proof (obs_pairW_grade h1); pose proof (obs_pairW_grade h2); subst.
    eapply neuConvEqSigWR.
    - exact HS.
    - eapply termPairWCongAlg_concl; [exact Ha1|exact Ha2|split; eassumption].
    - eapply obs_neu_retype_l; eassumption.
  Qed.

  (** Pre-conditions of stuck type equalities. *)

  Lemma obs_eqTy_wt (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    [× [Γ |-[ de ] A], [Γ |-[ de ] A'], [Γ |-[ de ] B] & [Γ |-[ de ] B']].
  Proof.
    intros [[? (?&[-> ? ?]&?)%termGen'] [? (?&[-> ? ?]&?)%termGen']]; now split.
  Qed.

  Lemma neuEqTyLAlg_prem2 (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    whne A -> whne A' ->
    well_typed (ta := de) Γ A × well_typed (ta := de) Γ A'.
  Proof.
    intros []%obs_eqTy_wt ??.
    split; eexists; now eapply neutral_ty_inv.
  Qed.

  Lemma neuEqTyLAlg_prem3 (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    [Γ |-[ de ] A ~ A' : U] ->
    [Γ |-[ de ] B] × [Γ |-[ de ] B'].
  Proof.
    intros []%obs_eqTy_wt _; now split.
  Qed.

  Lemma neuEqTyLAlg_concl (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    [Γ |-[ de ] A ~ A' : U] ->
    [Γ |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] tEqTy A B ~ tEqTy A' B' : tProp].
  Proof.
    intros; now eapply neuConvEqTyL.
  Qed.

  Lemma neuEqTyRAlg_prem2 (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros []%obs_eqTy_wt; now split.
  Qed.

  Lemma neuEqTyRAlg_prem5 (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    [Γ |-[ de ] A ≅ A'] ->
    whne B -> whne B' ->
    well_typed (ta := de) Γ B × well_typed (ta := de) Γ B'.
  Proof.
    intros []%obs_eqTy_wt _ ??.
    split; eexists; now eapply neutral_ty_inv.
  Qed.

  Lemma neuEqTyRAlg_concl (Γ : context) (A A' B B' : term) :
    well_typed (ta := de) Γ (tEqTy A B) × well_typed (ta := de) Γ (tEqTy A' B') ->
    isHeadType A -> isHeadType A' ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] B ~ B' : U] ->
    [Γ |-[ de ] tEqTy A B ~ tEqTy A' B' : tProp].
  Proof.
    intros; now eapply neuConvEqTyR.
  Qed.

  (** Pre-conditions of stuck casts. *)

  Lemma obs_cast_wt1 (Γ : context) (A B e t : term) :
    well_typed (ta := de) Γ (tCast A B e t) ->
    [× [Γ |-[ de ] A], [Γ |-[ de ] B], [Γ |-[ de ] e : tPrf (tEqTy A B)] & [Γ |-[ de ] t : A]].
  Proof.
    intros [? (?&[-> ? ? ? ?]&?)%termGen']; now split.
  Qed.

  Lemma obs_castA_wt (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros [[]%obs_cast_wt1 []%obs_cast_wt1]; now split.
  Qed.

  Lemma obs_castA_wt_whne (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    whne A -> whne A' ->
    well_typed (ta := de) Γ A × well_typed (ta := de) Γ A'.
  Proof.
    intros [[]%obs_cast_wt1 []%obs_cast_wt1] ??.
    split; eexists; now eapply neutral_ty_inv.
  Qed.

  Lemma obs_castB_wt {X : Type} (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    X ->
    [Γ |-[ de ] B] × [Γ |-[ de ] B'].
  Proof.
    intros [[]%obs_cast_wt1 []%obs_cast_wt1] _; now split.
  Qed.

  Lemma obs_castB_wt_whne (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    [Γ |-[ de ] A ≅ A'] ->
    whne B -> whne B' ->
    well_typed (ta := de) Γ B × well_typed (ta := de) Γ B'.
  Proof.
    intros [[]%obs_cast_wt1 []%obs_cast_wt1] _ ??.
    split; eexists; now eapply neutral_ty_inv.
  Qed.

  Lemma obs_castt_wt {X : Type} (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    X ->
    well_typed (ta := de) Γ t × well_typed (ta := de) Γ t'.
  Proof.
    intros [[? ? ? ht]%obs_cast_wt1 [? ? ? ht']%obs_cast_wt1] _.
    split; eexists; [exact ht|exact ht'].
  Qed.

  Lemma obs_castt_conv {X : Type} (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    [Γ |-[ de ] A ≅ A'] ->
    X ->
    [Γ |-[ de ] t : A] × [Γ |-[ de ] t' : A].
  Proof.
    intros [[? ? ? ht]%obs_cast_wt1 [? ? ? ht']%obs_cast_wt1] HA _.
    split; [exact ht|].
    eapply wfTermConv; [exact ht'|now eapply TypeSym].
  Qed.

  Lemma neuCastLAlg_concl (Γ : context) (A A' B B' T e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    whne (tCast A B e t) -> whne (tCast A' B' e' t') ->
    [Γ |-[ de ] A ~ A' : U] ->
    [Γ |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] t ~ t' : T] ->
    [Γ |-[ de ] tCast A B e t ~ tCast A' B' e' t' : B].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 [? ? ? ?]%obs_cast_wt1] ?? HA HB Ht.
    eapply neuConvCastL; tea.
    eapply obs_neu_retype_l; eassumption.
  Qed.

  Lemma neuCastRAlg_concl (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    isHeadType A -> isHeadType A' ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] B ~ B' : U] ->
    [Γ |-[ de ] t ≅ t' : A] ->
    [Γ |-[ de ] tCast A B e t ~ tCast A' B' e' t' : B].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 [? ? ? ?]%obs_cast_wt1] ?????.
    now eapply neuConvCastR.
  Qed.

  Lemma neuCastHeadAlg_concl (Γ : context) (A A' B B' e e' t t' : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ (tCast A' B' e' t') ->
    isHeadType A -> isHeadType B -> head_eqb A B = false ->
    isHeadType A' -> isHeadType B' -> head_eqb A' B' = false ->
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] B ≅ B'] ->
    [Γ |-[ de ] t ≅ t' : A] ->
    [Γ |-[ de ] tCast A B e t ~ tCast A' B' e' t' : B].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 [? ? ? ?]%obs_cast_wt1] ?????????.
    now eapply neuConvCastHead.
  Qed.

  Lemma neuCastSigWAlg_concl {gr} (Γ : context) (A A' B B' C C' D D' T e e' t t' : term) :
    well_typed (ta := de) Γ (tCast (tSigW gr A B) (tSigW gr C D) e t) ×
      well_typed (ta := de) Γ (tCast (tSigW gr A' B') (tSigW gr C' D') e' t') ->
    [Γ |-[ de ] tSigW gr A B ≅ tSigW gr A' B'] ->
    [Γ |-[ de ] tSigW gr C D ≅ tSigW gr C' D'] ->
    [Γ |-[ de ] t ~ t' : T] ->
    [Γ |-[ de ] tCast (tSigW gr A B) (tSigW gr C D) e t
      ~ tCast (tSigW gr A' B') (tSigW gr C' D') e' t' : tSigW gr C D].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 [? ? ? ?]%obs_cast_wt1] ?? Ht.
    eapply neuConvCastSigW; tea.
    eapply obs_neu_retype_l; eassumption.
  Qed.

  Lemma neuCastListAlg_concl (Γ : context) (A A' C C' T e e' t t' : term) :
    well_typed (ta := de) Γ (tCast (tList A) (tList C) e t) ×
      well_typed (ta := de) Γ (tCast (tList A') (tList C') e' t') ->
    [Γ |-[ de ] tList A ≅ tList A'] ->
    [Γ |-[ de ] tList C ≅ tList C'] ->
    [Γ |-[ de ] t ~ t' : T] ->
    [Γ |-[ de ] tCast (tList A) (tList C) e t ~ tCast (tList A') (tList C') e' t' : tList C].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 [? ? ? ?]%obs_cast_wt1] ?? Ht.
    eapply neuConvCastList; tea.
    eapply obs_neu_retype_l; eassumption.
  Qed.

  Lemma neuCastIdAlg_concl (Γ : context) (A A' x x' y y' C C' u u' v v' T e e' t t' : term) :
    well_typed (ta := de) Γ (tCast (tId A x y) (tId C u v) e t) ×
      well_typed (ta := de) Γ (tCast (tId A' x' y') (tId C' u' v') e' t') ->
    [Γ |-[ de ] tId A x y ≅ tId A' x' y'] ->
    [Γ |-[ de ] tId C u v ≅ tId C' u' v'] ->
    [Γ |-[ de ] t ~ t' : T] ->
    [Γ |-[ de ] tCast (tId A x y) (tId C u v) e t ~ tCast (tId A' x' y') (tId C' u' v') e' t'
      : tId C u v].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 [? ? ? ?]%obs_cast_wt1] ?? Ht.
    eapply neuConvCastId; tea.
    eapply obs_neu_retype_l; eassumption.
  Qed.

  (** Cast-Refl. *)

  Lemma neuCastReflLAlg_prem1 (Γ : context) (A B e t u : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ u ->
    [Γ |-[ de ] A] × [Γ |-[ de ] B].
  Proof.
    intros [[]%obs_cast_wt1 _]; now split.
  Qed.

  Lemma neuCastReflLAlg_prem2 (Γ : context) (A B e t u : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ u ->
    [Γ |-[ de ] A ≅ B] ->
    well_typed (ta := de) Γ t × well_typed (ta := de) Γ u.
  Proof.
    intros [[? ? ? ht]%obs_cast_wt1 ?] _.
    split; [eexists; exact ht|assumption].
  Qed.

  Lemma neuCastReflLAlg_concl (Γ : context) (A B T e t u : term) :
    well_typed (ta := de) Γ (tCast A B e t) × well_typed (ta := de) Γ u ->
    whne (tCast A B e t) ->
    [Γ |-[ de ] A ≅ B] ->
    [Γ |-[ de ] t ~ u : T] ->
    [Γ |-[ de ] tCast A B e t ~ u : B].
  Proof.
    intros [[? ? ? ?]%obs_cast_wt1 _] ? ? Ht.
    eapply neuConvCastReflL; tea.
    eapply obs_neu_retype_l; eassumption.
  Qed.

  Lemma neuCastReflRAlg_prem1 (Γ : context) (A B e t u : term) :
    well_typed (ta := de) Γ u × well_typed (ta := de) Γ (tCast A B e t) ->
    [Γ |-[ de ] A] × [Γ |-[ de ] B].
  Proof.
    intros [_ []%obs_cast_wt1]; now split.
  Qed.

  Lemma neuCastReflRAlg_prem2 (Γ : context) (A B e t u : term) :
    well_typed (ta := de) Γ u × well_typed (ta := de) Γ (tCast A B e t) ->
    [Γ |-[ de ] A ≅ B] ->
    well_typed (ta := de) Γ u × well_typed (ta := de) Γ t.
  Proof.
    intros [? [? ? ? ht]%obs_cast_wt1] _.
    split; [assumption|eexists; exact ht].
  Qed.

  Lemma neuCastReflRAlg_concl (Γ : context) (A B T e t u : term) :
    well_typed (ta := de) Γ u × well_typed (ta := de) Γ (tCast A B e t) ->
    whne (tCast A B e t) ->
    [Γ |-[ de ] A ≅ B] ->
    [Γ |-[ de ] u ~ t : T] ->
    [Γ |-[ de ] u ~ tCast A B e t : T].
  Proof.
    intros [_ [? ? ? ht]%obs_cast_wt1] ? HAB Hu.
    pose proof Hu as [_ _ hu]%conv_neu_typing_unique.
    assert (HT : [Γ |-[ de ] T ≅ A]) by now eapply hu.
    eapply neuConvConv.
    - eapply neuConvCastReflR; tea.
      eapply neuConvConv; [exact Hu|exact HT].
    - eapply TypeTrans; eapply TypeSym; [exact HAB|exact HT].
  Qed.


  Lemma termPrfCongAlg_prem0 (Γ : context) (P P' : term) :
    [Γ |-[ de ] tPrf P : U] × [Γ |-[ de ] tPrf P' : U] ->
    [Γ |-[ de ] P : tProp] × [Γ |-[ de ] P' : tProp].
  Proof.
    intros [(?&[]&?)%termGen' (?&[]&?)%termGen']; now split.
  Qed.

  Lemma termPrfCongAlg_concl (Γ : context) (P P' : term) :
    [Γ |-[ de ] P ≅ P' : tProp] ->
    [Γ |-[ de ] tPrf P : U] × [Γ |-[ de ] tPrf P' : U] ->
    [Γ |-[ de ] tPrf P ≅ tPrf P' : U].
  Proof.
    intros ? _; now constructor.
  Qed.

  Lemma termPallCongAlg_prem0 (Γ : context) (A A' B B' : term) :
    [Γ |-[ de ] tPall A B : tProp] × [Γ |-[ de ] tPall A' B' : tProp] ->
    [Γ |-[ de ] A] × [Γ |-[ de ] A'].
  Proof.
    intros [(?&[]&?)%termGen' (?&[]&?)%termGen']; now split.
  Qed.

  Lemma termPallCongAlg_prem1 (Γ : context) (A A' B B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ |-[ de ] tPall A B : tProp] × [Γ |-[ de ] tPall A' B' : tProp] ->
    [Γ,, A |-[ de ] B : tProp] × [Γ,, A |-[ de ] B' : tProp].
  Proof.
    intros ? [(?&[]&?)%termGen' (?&[]&?)%termGen']; split; tea.
    now eapply stability1.
  Qed.

  Lemma termPallCongAlg_concl (Γ : context) (A A' B B' : term) :
    [Γ |-[ de ] A ≅ A'] ->
    [Γ,, A |-[ de ] B ≅ B' : tProp] ->
    [Γ |-[ de ] tPall A B : tProp] × [Γ |-[ de ] tPall A' B' : tProp] ->
    [Γ |-[ de ] tPall A B ≅ tPall A' B' : tProp].
  Proof.
    intros ?? _; econstructor; tea; boundary.
  Qed.

  Lemma termPrfIrrAlg_concl (Γ : context) (P t u : term) :
    [Γ |-[ de ] t : tPrf P] × [Γ |-[ de ] u : tPrf P] ->
    [Γ |-[ de ] t ≅ u : tPrf P].
  Proof.
    intros []; econstructor; tea.
    eapply prf_ty_inv; boundary.
  Qed.

End Invariants.

(** ** Induction principle for bundled algorithmic conversion *)

(** We show an induction principle tailored for the bundled predicates: it threads the invariants
of the algorithm through the derivation, giving us stronger hypothesis in the minor premises,
corresponding to both the pre-conditions being true, and the post-conditions of the induction
hypotheses holding. *)

Section BundledConv.
  Universe u.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.


  Context (PTyEq PTyRedEq : context -> term -> term -> Type@{u})
  (PNeEq PNeRedEq PTmEq PTmRedEq : context -> term -> term -> term -> Type@{u}).

  (** Rather than writing by hand the various large statements of the induction principles,
  we use Ltac to derive them generically. Hopefully, there is no need to touch any part of
  this code when extending modifying the language with more features. *)
  #[local] Ltac pre_cond Hyp :=
    lazymatch Hyp with
    | context [PTyEq ?Γ ?A ?B] =>
        constr:([Γ |-[de] A] × [Γ |-[de] B] -> Hyp)
    | context [PTyRedEq ?Γ ?A ?B] =>
        constr:([Γ |-[de] A] × [Γ |-[de] B] -> Hyp)
    | context [PNeEq ?Γ ?A ?t ?u] =>
        constr:((well_typed (ta := de) Γ t) × (well_typed (ta := de) Γ u) -> Hyp)
    | context [PNeRedEq ?Γ ?A ?t ?u] =>
        constr:((well_typed (ta := de) Γ t) × (well_typed (ta := de) Γ u) -> Hyp)
    | context [PTmEq ?Γ ?A ?t ?u] =>
        constr:(([Γ |-[de] t : A]) × ([Γ |-[de] u : A]) -> Hyp)
    | context [PTmRedEq ?Γ ?A ?t ?u] =>
        constr:(([Γ |-[de] t : A]) × ([Γ |-[de] u : A]) -> Hyp)
    end.

  #[local] Ltac post_cond Hyp :=
    lazymatch Hyp with
    | context C [PTyEq ?Γ ?A ?B] =>
        context C [PTyEq Γ A B × [Γ |-[de] A ≅ B]]
    | context C [PTyRedEq ?Γ ?A ?B] =>
        context C [PTyRedEq Γ A B × [Γ |-[de] A ≅ B]]
    | context C [PNeEq ?Γ ?A ?m ?n] =>
        context C [PNeEq Γ A m n × [Γ |-[de] m ~ n : A]]
    | context C [PNeRedEq ?Γ ?A ?m ?n] =>
        context C [PNeRedEq Γ A m n × [Γ |-[de] m ~ n : A]]
    | context C [PTmEq ?Γ ?A ?t ?u] =>
        context C [PTmEq Γ A t u × [Γ |-[de] t ≅ u : A]]
    | context C [PTmRedEq ?Γ ?A ?t ?u] =>
        context C [PTmRedEq Γ A t u × [Γ |-[de] t ≅ u : A]]
    | ?Hyp' => Hyp'
    end.

  #[local] Ltac bundle Hyp :=
    lazymatch Hyp with
      | [?Γ |-[al] ?A ≅ ?B] => constr:([Γ |-[bn] A ≅ B])
      | [?Γ |-[al] ?A ≅h ?B] => constr:([Γ |-[bn] A ≅h B])
      | [?Γ |-[al] ?t ≅ ?u : ?A] => constr:([Γ |-[bn] t ≅ u : A])
      | [?Γ |-[al] ?t ≅h ?u : ?A] => constr:([Γ |-[bn] t ≅h u : A])
      | [?Γ |-[al] ?m ~ ?n ▹ ?A] => constr:([Γ |-[bn] m ~ n ▹ A])
      | [?Γ |-[al] ?m ~h ?n ▹ ?A] => constr:([Γ |-[bn] m ~h n ▹ A])
      | ?Hyp' => constr:(Hyp')
    end.

  #[local] Ltac strong_step step :=
    lazymatch step with
      | ?Hyp -> ?T => let Hyp' := (post_cond Hyp) with T' := (strong_step T) in constr:(Hyp' -> T')
      | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
      let T' := ltac:(eval hnf in (T x)) in let T'' := strong_step T' in exact T''))
      | ?T => (pre_cond T)
    end.

  #[local] Ltac weak_concl concl :=
    lazymatch concl with
    | ?Hyp -> ?T => let T' := weak_concl T in let Hyp' := bundle Hyp in constr:(Hyp' -> T')
    | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
      let T' := ltac:(eval hnf in (T x)) in let T'' := weak_concl T' in exact T''))
    | ?T => constr:(T)
    end.

  #[local] Ltac strong_concl concl :=
  lazymatch concl with
  | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
    let T' := ltac:(eval hnf in (T x)) in let T'' := strong_concl T' in exact T''))
  | ?T => let T' := (post_cond T) in let T'' := (pre_cond T') in constr:(T'')
  end.

  #[local] Ltac strong_statement T :=
    lazymatch T with
      | ?Step -> ?T => let Step' := strong_step Step in let T' := strong_statement T in constr:(Step' -> T')
      | ?Chd × ?Ctl => let Chd' := strong_concl Chd in let Ctl' := strong_statement Ctl in constr:(Chd' × Ctl')
      | ?Cend => let Cend' := strong_concl Cend in constr:(Cend')
    end.

  #[local] Ltac weak_statement T :=
  lazymatch T with
    | ?Step -> ?T => let Step' := strong_step Step in let T' := weak_statement T in constr:(Step' -> T')
    | ?Chd × ?Ctl => let Chd' := weak_concl Chd in let Ctl' := weak_statement Ctl in constr:(Chd' × Ctl')
    | ?Chd × ?Ctl => let Chd' := weak_concl Chd in let Ctl' := weak_statement Ctl in constr:(Chd' × Ctl')
    | ?Cend => let Cend' := weak_concl Cend in constr:(Cend')
  end.

  #[local] Definition algo_conv_discipline_stmt := 
    ltac:(
      let t := (type of (AlgoConvInduction PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq)) in
      let ind := strong_statement t in
      exact ind).

  (** The main theorem *)
  Theorem algo_conv_discipline : algo_conv_discipline_stmt.
  Proof.
    unfold algo_conv_discipline_stmt; intros.
    apply AlgoConvInduction.
    - intros * ?? ? IHA [? Hconcl]%dup.
      eapply typeConvRed_prem2, IHA in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply typeConvRed_concl in Hpre2 ; eauto.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply typePiCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply typePiCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply typePiCongAlg_concl in Hpre1 ; eauto.
    - intros * [].
      split ; [now eauto|..].
      now constructor.
    - intros * [].
      split ; [now eauto|..].
      now constructor.
    - intros * [].
      split ; [now eauto|..].
      now constructor.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply typeSigCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply typeSigCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply typeSigCongAlg_concl in Hpre1 ; eauto.
    - intros * ? IHA ? IHx ? IHy [? Hconcl]%dup.
      eapply typeIdCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply typeIdCongAlg_prem1, IHx in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply typeIdCongAlg_prem2, IHy in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply typeIdCongAlg_concl in Hpre2 ; eauto 20.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply typeSigWCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply typeSigWCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply typeSigWCongAlg_concl in Hpre1 ; eauto.
    - intros * ? IHA [? Hconcl]%dup.
      eapply typeListCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply typeListCongAlg_concl in Hpre0 ; eauto.
    - intros * ?? Hconv IH [? Hconcl]%dup.
      eapply typeNeuConvAlg_prem2, IH in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply typeNeuConvAlg_concl in Hpre2 ; eauto.
    - intros * [].
      split ; [now eauto|..].
      now constructor.
    - intros * ? IHP [? Hconcl]%dup.
      eapply typePrfCongAlg_prem0, IHP in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply typePrfCongAlg_concl in Hpre0 ; eauto.
    - intros * ? [? Hconcl]%dup.
      eapply neuVarConvAlg_concl in Hconcl ; eauto.
    - intros * ? IHm ? IHt [? Hconcl]%dup.
      eapply neuAppCongAlg_prem0, IHm in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuAppCongAlg_prem1, IHt in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuAppCongAlg_concl in Hpre1 ; eauto.
    - intros * ? IHn ? IHP ? IHz ? IHs [? Hconcl]%dup.
      eapply neuNatElimCong_prem0, IHn in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuNatElimCong_prem1, IHP in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuNatElimCong_prem2, IHz in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuNatElimCong_prem3, IHs in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuNatElimCong_concl in Hpre3 ; eauto 20.
    - intros * ? IHe ? IHP [? Hconcl]%dup.
      eapply neuEmptyElimCong_prem0, IHe in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuEmptyElimCong_prem1, IHP in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEmptyElimCong_concl in Hpre1 ; eauto.
    - intros * ? IH [? Hconcl]%dup.
      eapply neuFstCongAlg_prem0, IH in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuFstCongAlg_concl in Hpre0 ; eauto.
    - intros * ? IH [? Hconcl]%dup.
      eapply neuSndCongAlg_prem0, IH in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuSndCongAlg_concl in Hpre0 ; eauto.
    - intros * ? IHn ? IHP ? IHe [? Hconcl]%dup.
      eapply neuIdElimCong_prem0, IHn in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuIdElimCong_prem1, IHP in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuIdElimCong_prem2, IHe in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuIdElimCong_concl in Hpre2 ; eauto 20.
    - intros * ? IHn ? IHC ? IHu [? Hconcl]%dup.
      eapply neuProdRecCong_prem0, IHn in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuProdRecCong_prem1, IHC in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuProdRecCong_prem2, IHu in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuProdRecCong_concl in Hpre2 ; eauto 20.
    - intros * ? IHn ? IHP ? IHhn ? IHhc [? Hconcl]%dup.
      eapply neuListElimCong_prem0, IHn in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuListElimCong_prem1, IHP in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuListElimCong_prem2, IHhn in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuListElimCong_prem3, IHhc in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuListElimCong_concl in Hpre3 ; eauto 20.
    - intros * ? IHA [? Hconcl]%dup.
      eapply neuPAbsurdCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuPAbsurdCongAlg_concl in Hpre0 ; eauto.
    - intros * ?? ? IHA ? IHa ? IHb [? Hconcl]%dup.
      eapply neuEqCongAlg_prem2, IHA in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqCongAlg_prem3, IHa in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuEqCongAlg_prem4, IHb in Hpre3 as [? [? Hpre4]%dup] ; eauto.
      eapply neuEqCongAlg_concl in Hpre4 ; eauto 20.
    - intros * ? IHa ? IHb [? Hconcl]%dup.
      eapply obs_eq_wt_left, IHa in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuEqNatLAlg_prem1, IHb in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqNatLAlg_concl in Hpre1 ; eauto 20.
    - intros * ? IHb [? Hconcl]%dup.
      eapply obs_eq_wt_right, IHb in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuEqNatZeroRAlg_concl in Hpre0 ; eauto 20.
    - intros * ? IHm ? IHb [? Hconcl]%dup.
      eapply neuEqNatSuccRAlg_prem0, IHm in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply obs_eq_wt_right, IHb in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqNatSuccRAlg_concl in Hpre1 ; eauto 20.
    - intros * ? IHA ? IHa ? IHb [? Hconcl]%dup.
      eapply obs_eqList_wt_ty, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuEqListLAlg_prem1, IHa in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqListLAlg_prem2, IHb in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqListLAlg_concl in Hpre2 ; eauto 20.
    - intros * ? IHA ? IHb [? Hconcl]%dup.
      eapply obs_eqList_wt_ty, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuEqListNilRAlg_prem1, IHb in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqListNilRAlg_concl in Hpre1 ; eauto 20.
    - intros * ? IHA ? IHh ? IHt ? IHb [? Hconcl]%dup.
      eapply obs_eqList_wt_ty, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply neuEqListConsRAlg_prem1, IHh in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqListConsRAlg_prem2, IHt in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqListConsRAlg_prem3, IHb in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuEqListConsRAlg_concl in Hpre3 ; eauto 20.
    - intros * ? IHA ? IHB ? IHa ? IHb [? Hconcl]%dup.
      eapply obs_eqSigW_wt_ty, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply obs_eqSigW_wt_ty1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqSigWLAlg_prem2, IHa in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqSigWLAlg_prem3, IHb in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuEqSigWLAlg_concl in Hpre3 ; eauto 20.
    - intros * ? IHA ? IHB ? IHa1 ? IHa2 ? IHb [? Hconcl]%dup.
      eapply obs_eqSigW_wt_ty, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply obs_eqSigW_wt_ty1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply neuEqSigWRAlg_prem2, IHa1 in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqSigWRAlg_prem3, IHa2 in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuEqSigWRAlg_prem4, IHb in Hpre3 as [? [? Hpre4]%dup] ; eauto.
      eapply neuEqSigWRAlg_concl in Hpre4 ; eauto 20.
    - intros * ?? ? IHA ? IHB [? Hconcl]%dup.
      eapply neuEqTyLAlg_prem2, IHA in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqTyLAlg_prem3, IHB in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply neuEqTyLAlg_concl in Hpre3 ; eauto 20.
    - intros * ?? ? IHA ?? ? IHB [? Hconcl]%dup.
      eapply neuEqTyRAlg_prem2, IHA in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply neuEqTyRAlg_prem5, IHB in Hpre2 as [? [? Hpre5]%dup] ; eauto.
      eapply neuEqTyRAlg_concl in Hpre5 ; eauto 20.
    - intros * ???? ? IHA ? IHB ? IHt [? Hconcl]%dup.
      eapply obs_castA_wt_whne, IHA in Hconcl as [? [? Hpre4]%dup] ; eauto.
      eapply obs_castB_wt, IHB in Hpre4 as [? [? Hpre5]%dup] ; eauto.
      eapply obs_castt_wt, IHt in Hpre5 as [? [? Hpre6]%dup] ; eauto.
      eapply neuCastLAlg_concl in Hpre6 ; eauto 20.
    - intros * ?? ? IHA ?? ? IHB ? IHt [? Hconcl]%dup.
      eapply obs_castA_wt, IHA in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply obs_castB_wt_whne, IHB in Hpre2 as [? [? Hpre5]%dup] ; eauto.
      eapply obs_castt_conv, IHt in Hpre5 as [? [? Hpre6]%dup] ; eauto.
      eapply neuCastRAlg_concl in Hpre6 ; eauto 20.
    - intros * ?????? ? IHA ? IHB ? IHt [? Hconcl]%dup.
      eapply obs_castA_wt, IHA in Hconcl as [? [? Hpre6]%dup] ; eauto.
      eapply obs_castB_wt, IHB in Hpre6 as [? [? Hpre7]%dup] ; eauto.
      eapply obs_castt_conv, IHt in Hpre7 as [? [? Hpre8]%dup] ; eauto.
      eapply neuCastHeadAlg_concl in Hpre8 ; eauto 20.
    - intros * ? IHA ? IHC ? IHt [? Hconcl]%dup.
      eapply obs_castA_wt, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply obs_castB_wt, IHC in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply obs_castt_wt, IHt in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuCastSigWAlg_concl in Hpre2 ; eauto 20.
    - intros * ? IHA ? IHC ? IHt [? Hconcl]%dup.
      eapply obs_castA_wt, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply obs_castB_wt, IHC in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply obs_castt_wt, IHt in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuCastListAlg_concl in Hpre2 ; eauto 20.
    - intros * ? IHA ? IHC ? IHt [? Hconcl]%dup.
      eapply obs_castA_wt, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply obs_castB_wt, IHC in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply obs_castt_wt, IHt in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuCastIdAlg_concl in Hpre2 ; eauto 20.
    - intros * ? ? IHAB ? IHt [? Hconcl]%dup.
      eapply neuCastReflLAlg_prem1, IHAB in Hconcl as [? [? Hpre1]%dup] ; eauto.
      eapply neuCastReflLAlg_prem2, IHt in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuCastReflLAlg_concl in Hpre2 ; eauto 20.
    - intros * ? ? IHAB ? IHt [? Hconcl]%dup.
      eapply neuCastReflRAlg_prem1, IHAB in Hconcl as [? [? Hpre1]%dup] ; eauto.
      eapply neuCastReflRAlg_prem2, IHt in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply neuCastReflRAlg_concl in Hpre2 ; eauto 20.
    - intros * ? IHm ?? [? Hconcl]%dup.
      eapply IHm in Hconcl as [? [? Hpre0]]%dup.
      eapply neuConvRed_concl in Hpre0 as [? Hconcl]%dup ; eauto.
    - intros * ??? ? IH [? Hconcl]%dup.
      eapply termConvRed_prem3, IH in Hconcl as [? [? Hpre3]%dup] ; eauto.
      eapply termConvRed_concl in Hpre3 ; eauto.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply termPiCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termPiCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termPiCongAlg_concl in Hpre1 ; eauto.
    - intros.
      split ; [eauto|..].
      now econstructor.
    - intros.
      split ; [eauto|..].
      now econstructor.
    - intros * ? IHt [? Hconcl]%dup.
      eapply termSuccCongAlg_prem0, IHt in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termSuccCongAlg_concl in Hpre0 ; eauto.
    - intros.
      split ; [eauto|..].
      now econstructor. 
    - intros * ??? IH [? Hconcl]%dup.
      eapply termFunConvAlg_prem2, IH in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termFunConvAlg_concl in Hpre0 ; eauto.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply termSigCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termSigCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termSigCongAlg_concl in Hpre1 ; eauto.
    - intros * ??? IHf ? IHs [? Hconcl]%dup.
      eapply termPairConvAlg_prem2, IHf in Hconcl as [? [? Hpre2]%dup] ; eauto.
      eapply termPairConvAlg_prem3, IHs in Hpre2 as [? [? Hpre3]%dup] ; eauto.
      eapply termPairConvAlg_concl in Hpre3 ; eauto.
    - intros * ? IHA ? IHx ? IHy [? Hconcl]%dup.
      eapply termIdCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termIdCongAlg_prem1, IHx in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termIdCongAlg_prem2, IHy in Hpre1 as [? [? Hpre2]%dup] ; eauto.
      eapply termIdCongAlg_concl in Hpre2 ; eauto 20.
    - intros * [? Hconcl]%dup.
      eapply termIdReflCong_concl in Hconcl ; eauto.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply termSigWCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termSigWCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termSigWCongAlg_concl in Hpre1 ; eauto.
    - intros * ? IHa ? IHb [? Hconcl]%dup.
      eapply termPairWCongAlg_prem0, IHa in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termPairWCongAlg_prem1, IHb in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termPairWCongAlg_concl in Hpre1 ; eauto.
    - intros * ? IHA [? Hconcl]%dup.
      eapply termListCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termListCongAlg_concl in Hpre0 ; eauto.
    - intros * [? Hconcl]%dup.
      eapply termNilCongAlg_concl in Hconcl ; eauto.
    - intros * ? IHh ? IHt [? Hconcl]%dup.
      eapply termConsCongAlg_prem0, IHh in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termConsCongAlg_prem1, IHt in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termConsCongAlg_concl in Hpre1 ; eauto.
    - intros * ? IH ? [? Hconcl]%dup.
      eapply termNeuConvAlg_prem0, IH in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termNeuConvAlg_concl in Hpre0 ; eauto.
    - intros * ? IHP [? Hconcl]%dup.
      eapply termPrfCongAlg_prem0, IHP in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termPrfCongAlg_concl in Hpre0 ; eauto.
    - intros * ? IHA ? IHB [? Hconcl]%dup.
      eapply termPallCongAlg_prem0, IHA in Hconcl as [? [? Hpre0]%dup] ; eauto.
      eapply termPallCongAlg_prem1, IHB in Hpre0 as [? [? Hpre1]%dup] ; eauto.
      eapply termPallCongAlg_concl in Hpre1 ; eauto.
    - intros * wt wu ft IHt fu IHu [Ht Hu].
      split.
      2: now eapply termPrfIrrAlg_concl.
      match goal with H : context [PTmRedEq _ (tPrf _) _ _] |- _ => eapply H end ; tea.
      + intros w ; eapply IHt ; tea ; split ; now eexists.
      + intros w ; eapply IHu ; tea ; split ; now eexists.
      + now split.
Qed.

  Definition BundledConvInductionConcl : Type :=
    ltac:(let t := eval red in (AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq) in
      let t' := weak_statement t in exact t').

  (** As a corollary, we get the desired induction principle. The difference with the above one
  is that we do not get the post-condition of the algorithm in the conclusion, but this is
  in general not necessary. *)
  Corollary BundledConvInduction :
    ltac:(
      let t := (type of (AlgoConvInduction PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq)) in
      let ind := weak_statement t in
      exact ind).
  Proof.
    intros.
    repeat split.
    all: intros * [].
    all: now apply algo_conv_discipline.
  Qed.

End BundledConv.

(** ** Soundness of algorithmic conversion *)

(** Contrarily to the induction principle above, if we instantiate the main principle with
only constant true predicates, we get only the post-conditions, ie a soundness theorem: bundled algorithmic conversion judgments imply their declarative counterparts. *)

Section ConvSoundness.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) :=
    [Γ |-[de] A] ->
    [Γ |-[de] B] ->
    [Γ |-[de] A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) :=
    [Γ |-[de] t : A] -> [Γ |-[de] u : A] ->
    [Γ |-[de] t ≅ u : A].
  Let PNeEq (Γ : context) (A : term) (m n : term) :=
    (well_typed (ta := de) Γ m) ->
    (well_typed (ta := de) Γ n) ->
    [Γ |-[de] m ~ n : A].

  Theorem algo_conv_sound : AlgoConvInductionConcl PTyEq PTyEq PNeEq PNeEq PTmEq PTmEq.
  Proof.
    subst PTyEq PTmEq PNeEq.
    red.
    pose proof (algo_conv_discipline 
      (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ _ => True)
      (fun _ _ _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => True)) as [H' H] ;
    cycle -1.
    1:{
      repeat (split ; [intros ; apply H' ; eauto |..] ; clear H' ; try destruct H as [H' H]).
      intros ; apply H ; eauto. 
    }
    all: now constructor.
  Qed.

  Corollary algo_conv_sound_ty Γ A B :
    [Γ |-[ de ] A] -> [Γ |-[ de ] B] -> [Γ |-[al] A ≅ B] -> [Γ |-[ de ] A ≅ B].
  Proof.
    now intros ???%algo_conv_sound.
  Qed.

End ConvSoundness.

Theorem bn_conv_sound
  `{!TypingSubst de}
  `{!TypeConstructorsInj de} :

  BundledConvInductionConcl
    (fun Γ A B => [Γ |-[de] A ≅ B])
    (fun Γ A B => [Γ |-[de] A ≅ B])
    (fun Γ A t u => [Γ |-[de] t ≅ u : A])
    (fun Γ A t u => [Γ |-[de] t ≅ u : A])
    (fun Γ A t u => [Γ |-[de] t ≅ u : A])
    (fun Γ A t u => [Γ |-[de] t ≅ u : A]).
Proof.
  red.
  prod_splitter.
  all: intros * [].
  all: match goal with H : context [al] |- _ => eapply algo_conv_sound in H end.
  all: prod_hyp_splitter.
  all: try eassumption.
  all: now eapply conv_neu_sound.
Qed.

(** ** Induction principle for bundled algorithmic typing *)

(** This is repeating the same ideas as before, but for typing. *)

Section BundledTyping.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de}.
  Context `{ta : tag} `{ConvType ta}.

  Context (PTy : context -> term -> Type)
    (PInf PInfRed PCheck : context -> term -> term -> Type).

  #[local] Ltac pre_cond Hyp :=
    lazymatch Hyp with
    | context [PTy ?Γ ?A] =>
        constr:([|-[de] Γ] -> Hyp)
    | context [PInf ?Γ ?A ?t] =>
        constr:([|-[de] Γ] -> Hyp)
    | context [PInfRed ?Γ ?A ?t] =>
        constr:([|-[de] Γ] -> Hyp)
    | context [PCheck ?Γ ?A ?t] =>
        constr:([|-[de] Γ] -> [Γ |-[de] A] -> Hyp)
    end.

  #[local] Ltac post_cond Hyp :=
    lazymatch Hyp with
    | context C [PTy ?Γ ?A] =>
        context C [PTy Γ A × [Γ |-[de] A]]
    | context C [PInf ?Γ ?A ?t] =>
        context C [PInf Γ A t ×
          ([Γ |-[de] t : A] × forall T, [Γ |-[de] t : T] -> [Γ |-[de] A ≅ T])]
    | context C [PInfRed ?Γ ?A ?t] =>
        context C [PInfRed Γ A t × 
          ([Γ |-[de] t : A] × forall T, [Γ |-[de] t : T] -> [Γ |-[de] A ≅ T])]
    | context C [PCheck ?Γ ?A ?t] =>
        context C [PCheck Γ A t × [Γ |-[de] t : A]]
    | ?Hyp' => Hyp'
    end.

  #[local] Ltac bundle Hyp :=
    lazymatch Hyp with
      | [?Γ |-[ta] ?A] => constr:([Γ |-[bn] A])
      | [?Γ |-[ta] ?t ▹ ?A] => constr:([Γ |-[bn] t ▹ A])
      | [?Γ |-[ta] ?t ▹h ?A] => constr:([Γ |-[bn] t ▹h A])
      | [?Γ |-[ta] ?t ◃ ?A] => constr:([Γ |-[bn] t ◃ A])
      | ?Hyp' => constr:(Hyp')
    end.

  #[local] Ltac strong_step step :=
    lazymatch step with
      | ?Hyp -> ?T => let Hyp' := (post_cond Hyp) with T' := (strong_step T) in constr:(Hyp' -> T')
      | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
      let T' := ltac:(eval hnf in (T x)) in let T'' := strong_step T' in exact T''))
      | ?T => (pre_cond T)
    end.

  #[local] Ltac weak_concl concl :=
    lazymatch concl with
    | ?Hyp -> ?T => let T' := weak_concl T in let Hyp' := bundle Hyp in constr:(Hyp' -> T')
    | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
      let T' := ltac:(eval hnf in (T x)) in let T'' := weak_concl T' in exact T''))
    | ?T => constr:(T)
    end.

  #[local] Ltac strong_concl concl :=
  lazymatch concl with
  | forall x : ?Hyp, @?T x => constr:(forall x : Hyp, ltac:(
    let T' := ltac:(eval hnf in (T x)) in let T'' := strong_concl T' in exact T''))
  | ?T => let T' := (post_cond T) in let T'' := (pre_cond T') in constr:(T'')
  end.

  #[local] Ltac strong_statement T :=
    lazymatch T with
      | ?Step -> ?T => let Step' := strong_step Step in let T' := strong_statement T in constr:(Step' -> T')
      | ?Chd × ?Ctl => let Chd' := strong_concl Chd in let Ctl' := strong_statement Ctl in constr:(Chd' × Ctl')
      | ?Cend => let Cend' := strong_concl Cend in constr:(Cend')
    end.

  #[local] Ltac weak_statement T :=
  lazymatch T with
    | ?Step -> ?T => let Step' := strong_step Step in let T' := weak_statement T in constr:(Step' -> T')
    | ?Chd × ?Ctl => let Chd' := weak_concl Chd in let Ctl' := weak_statement Ctl in constr:(Chd' × Ctl')
    | ?Chd × ?Ctl => let Chd' := weak_concl Chd in let Ctl' := weak_statement Ctl in constr:(Chd' × Ctl')
    | ?Cend => let Cend' := weak_concl Cend in constr:(Cend')
  end.

  #[local] Ltac crush := repeat unshelve (
    match reverse goal with
      | IH : context [prod] |- _ => destruct IH as (?&IH) ; [..|shelve] ; prod_hyp_splitter ; gen_typing
    end) ;
  split ; prod_splitter ; [idtac|econstructor|..] ; eauto.

  (** The main theorem *)
  Theorem algo_typing_discipline : ltac:(
    let t := (type of (AlgoTypingInduction PTy PInf PInfRed PCheck)) in
    let ind := strong_statement t in
    exact (
      (forall Γ A A', [Γ |-[de] A] -> [Γ |-[de] A'] -> [Γ |-[ta] A ≅ A'] -> [Γ |-[de] A ≅ A']) ->
      ind)).
  Proof.
    intros Hconv **.
    apply AlgoTypingInduction.
    1-9: intros ; crush.
    1-2: intros ; crush.

    - intros * Hin ? ; crush.

      intros ? (?&(?&[-> ])&?)%termGen'.
      eapply in_ctx_inj in Hin ; tea ; subst.
      assumption.

    - intros * ? IHA ? IHB ? ; crush.
      1: eauto 10.

      intros ? (?&[-> ]&?)%termGen'.
      assumption.

    - intros * ? IHA ? IHt ? ; crush.
      
      intros ? (?&(?&[-> ])&?)%termGen'.
      etransitivity ; tea.
      constructor ; eauto.
      now eapply TypeRefl.

    - intros * ? IHI ? IHC ?.
    
      destruct IHI as [? [IHt]] ; tea.
      destruct IHC ; tea.
      1: now eapply boundary, prod_ty_inv in IHt as [].
      split ; [|split ; [econstructor|]] ; eauto.

      intros ? (?&(?&?&[->])&?)%termGen'.
      etransitivity ; tea.
      eapply typing_subst1 ; tea.
      1: now eapply TermRefl.
      now eapply prod_ty_inj.

    - intros.
      split ; [eauto|..].
      split ; [now econstructor|].
      now intros ? (?&[]&?)%termGen'.
    - intros.
      split ; [eauto|..].
      split ; [now econstructor|].
      now intros ? (?&[]&?)%termGen'.
    - intros.
      split ; [eauto|..].
      split ; [now econstructor|].
      now intros ? (?&[->]&?)%termGen'.
    
    - intros Γ gp gq * ? IHn ? IHP ? IHz ? IHs ?.
      assert [|-[de] Γ,, tNat]
        by (econstructor ; tea ; now econstructor).
      assert [Γ |-[ de ] P[tZero..]].
      {
        eapply typing_subst1.
        1: now econstructor.
        now eapply IHP.
      }
      assert [Γ |-[de] elimSuccHypTy gp gq P]
        by now eapply elimSuccHypTy_ty.
      split ; [eauto 10 |..].
      split ; [econstructor|].
      + now eapply IHP.
      + now eapply IHz.
      + now eapply IHs.
      + now eapply IHn.
      + now intros ? (?&[->]&?)%termGen'.
    - intros.
      split ; [eauto|..].
      split ; [now econstructor|].
      now intros ? (?&->&?)%termGen'.
    - intros * ? IHe ? IHP ?.
      assert [|-[de] Γ,, tEmpty]
        by (econstructor ; tea ; now econstructor).
      split ; [eauto|..].
      split ; [econstructor|].
      + now eapply IHP.
      + now eapply IHe.
      + now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ?.
      edestruct ihA as (?&?&?); tea.
      edestruct ihB as (?&?&?).
      1: gen_typing.
      split; [eauto|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ? iha ? ihb ?.
      edestruct ihA as []; tea.
      edestruct ihB as [].
      1: gen_typing.
      edestruct iha as []; tea.
      edestruct ihb as []; tea.
      1: now eapply typing_subst1.
      split;[eauto 10|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ih ?.
      edestruct ih as (?&?&?); tea.
      split;[eauto|..].
      split ; [econstructor|..] ; eauto.
      intros ? (?&(?&?&[->])&?)%termGen'.
      etransitivity ; tea.
      now eapply sig_ty_inj.
    - intros * ? ih ?.
      edestruct ih as (?&?&?); tea.
      split;[eauto|..].
      split ; [econstructor|..] ; eauto.
      intros ? (?&(?&?&[->])&?)%termGen'.
      etransitivity ; tea.
      eapply typing_subst1.
      1: now eapply TermRefl ; econstructor.
      now eapply sig_ty_inj.
    - intros * ? ihA ? ihx ? ihy ?.
      edestruct ihA as []; tea.
      assert [Γ |-[de] A] by now econstructor.
      split; [eauto|].
      split.
      1: econstructor; [now eapply ihA | now eapply ihx | now eapply ihy].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihx ? ihy ? ihp ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [Γ |-[de] x : A] by now eapply ihx.
      assert [Γ |-[de] y : A] by now eapply ihy.
      assert [Γ |-[de] tPrf (tEq A x y)] by (econstructor; now econstructor).
      split; [eauto 10|].
      split ; [econstructor; tea; now eapply ihp|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihx ? ihP ? ihhr ? ihy ? ihe ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [Γ |-[de] x : A] by now eapply ihx.
      assert [ |-[ de ] (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)] by now eapply idElimMotiveCtx.
      assert [Γ |-[de] P[(reflAt A x) .: x..]].
      1:{
          eapply typing_subst2; tea;[| now eapply ihP].
          cbn;rewrite 2!wk1_ren_on, 2!shift_one_eq; now eapply obs_reflAt.
      }
      assert [Γ |-[de] tId A x y] by now econstructor.
      split. 1:eauto 10.
      split ; [econstructor; tea; [eapply ihP| eapply ihhr| eapply ihy | eapply ihe]; eauto|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ?.
      edestruct ihA as (?&?&?); tea.
      edestruct ihB as (?&?&?).
      1: gen_typing.
      split; [eauto|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ? iha ? ihb ?.
      edestruct ihA as []; tea.
      edestruct ihB as [].
      1: gen_typing.
      edestruct iha as []; tea.
      edestruct ihb as []; tea.
      1: now eapply typing_subst1.
      split;[eauto 10|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? iht ? ihC ? ihu ?.
      edestruct iht as (?&?&?); tea.
      assert [Γ |-[de] tSigW gr A B] as [HA HB]%dup by boundary.
      eapply sigW_ty_inv in HB as [HA' HB].
      assert [|-[de] Γ,, tSigW gr A B] by now econstructor.
      edestruct ihC as []; tea.
      assert [|-[de] Γ,, A,, B] by (econstructor ; tea ; now econstructor).
      assert [Γ,, A,, B |-[de] prodRecMotive gr A B C] by now eapply prodRecMotive_ty.
      edestruct ihu as []; tea.
      split;[eauto 10|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&(?&?&[->])&?)%termGen'.
    - intros * ? ihA ?.
      edestruct ihA as (?&?&?); tea.
      split; [eauto|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ?.
      edestruct ihA as []; tea.
      split; [eauto|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihh ? iht ?.
      edestruct ihA as []; tea.
      assert [Γ |-[de] tList A] by now econstructor.
      edestruct ihh as []; tea.
      edestruct iht as []; tea.
      split;[eauto 10|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihP ? ihn ? ihc ? ihl ?.
      edestruct ihA as []; tea.
      assert [|-[de] Γ,, tList A] by (econstructor ; tea ; now econstructor).
      edestruct ihP as []; tea.
      assert [Γ |-[ de ] P[(tNil A)..]] by (eapply typing_subst1; tea; now econstructor).
      assert [Γ |-[de] elimConsHypTy gp gq gr A P] by now eapply elimConsHypTy_ty.
      assert [Γ |-[de] tList A] by now econstructor.
      edestruct ihn as []; tea.
      edestruct ihc as []; tea.
      edestruct ihl as []; tea.
      split;[eauto 10|..].
      split ; [econstructor|..] ; eauto.
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihP ?.
      edestruct ihP as []; tea.
      1: now econstructor.
      split; [eauto|..].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ?.
      edestruct ihA as []; tea.
      assert [|-[de] Γ,, A] by now econstructor.
      edestruct ihB as []; tea.
      1: now econstructor.
      split; [eauto|..].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? iht ?.
      edestruct ihA as []; tea.
      assert [|-[de] Γ,, A] by now econstructor.
      edestruct iht as [? [Ht Htu]]; tea.
      assert [Γ,, A |-[de] B : tProp] by (eapply prf_ty_inv; boundary).
      split; [eauto|..].
      split ; [now econstructor|..].
      intros ? (?&(B0&[-> ? ? Ht0])&Hcv)%termGen'.
      etransitivity; [|exact Hcv].
      eapply Htu in Ht0.
      pose proof (ty_conv_inj _ _ _ PrfType PrfType Ht0) as h; cbn in h.
      constructor; econstructor; tea.
      now eapply TypeRefl.
    - intros * ? ihf hred ? iha ?.
      edestruct ihf as [? [Hf Hfu]]; tea.
      assert (HP : [Γ |-[de] P : tProp]) by (eapply prf_ty_inv; boundary).
      assert (HPconv : [Γ |-[de] P ≅ tPall A B : tProp])
        by (eapply RedConvTeC, subject_reduction; tea).
      assert [Γ |-[de] tPall A B : tProp] as (?&[? HA HB]&?)%termGen' by boundary.
      assert (Hf' : [Γ |-[de] f : tPrf (tPall A B)]) by (econstructor; tea; now constructor).
      edestruct iha as [? Ha]; tea.
      split; [eauto 10|..].
      split; [now econstructor|].
      intros ? (?&(A0&B0&[-> HA' HB' Hf'' Ha'])&Hcv)%termGen'.
      etransitivity; [|exact Hcv].
      eapply Hfu in Hf''.
      pose proof (ty_conv_inj _ _ _ PrfType PrfType Hf'') as h1; cbn in h1.
      assert (h2 : [Γ |-[de] tPall A B ≅ tPall A0 B0 : tProp])
        by (etransitivity; [symmetry; exact HPconv| exact h1]).
      pose proof (prop_conv_inj _ _ _ PallProp PallProp h2) as [hA hB]; cbn in *.
      constructor.
      replace tProp with tProp[a..] by reflexivity.
      eapply typing_subst1; [now eapply TermRefl|exact hB].
    - intros * ? ihA ? ihe ?.
      edestruct ihA as []; tea.
      edestruct ihe as []; tea.
      1: now econstructor; eapply pFalse_wf.
      split; [eauto|..].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? iha ? ihb ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [Γ |-[de] a : A] by now eapply iha.
      assert [Γ |-[de] b : A] by now eapply ihb.
      split; [eauto 10|].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [Γ |-[de] B] by now eapply ihB.
      split; [eauto 10|].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? iha ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [Γ |-[de] a : A] by now eapply iha.
      split; [eauto 10|].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ?.
      assert [Γ |-[de] A] by now eapply ihA.
      split; [eauto 10|].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? iha ? ihP ? ihb ? ihe ? ihd ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [|-[de] Γ,, A] by now econstructor.
      assert [Γ,, A |-[de] tProp] by now econstructor.
      assert [Γ |-[de] a : A] by now eapply iha.
      assert [Γ,, A |-[de] P : tProp] by now eapply ihP.
      assert [Γ |-[de] b : A] by now eapply ihb.
      assert [Γ |-[de] tPrf (tEq A a b)] by (econstructor; now econstructor).
      assert [Γ |-[de] e : tPrf (tEq A a b)] by now eapply ihe.
      assert [Γ |-[de] P[a..] : tProp]
        by (replace tProp with tProp[a..] by reflexivity; now eapply typing_subst1).
      assert [Γ |-[de] tPrf P[a..]] by now econstructor.
      assert [Γ |-[de] d : tPrf P[a..]] by now eapply ihd.
      split; [eauto 15|].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - intros * ? ihA ? ihB ? ihe ? iht ?.
      assert [Γ |-[de] A] by now eapply ihA.
      assert [Γ |-[de] B] by now eapply ihB.
      assert [Γ |-[de] tPrf (tEqTy A B)] by (econstructor; now econstructor).
      assert [Γ |-[de] e : tPrf (tEqTy A B)] by now eapply ihe.
      assert [Γ |-[de] t : A] by now eapply iht.
      split; [eauto 10|].
      split ; [now econstructor|..].
      now intros ? (?&[->]&?)%termGen'.
    - eintros * ? IH [HA ?]%dup ? ?.
      destruct IH as (?&?&?) ; tea.
      eapply subject_reduction_type, reddecl_conv in HA ; refold.
      2: boundary.
      split ; [eauto|..].
      split ; [econstructor ; tea|..].
      
      intros.
      etransitivity ; eauto.
      now symmetry.

    - intros * ? IHt HA ?.
      destruct IHt as (?&?&?) ; eauto.
      split ; [eauto|].
      econstructor ; tea.
      eapply Hconv in HA ; tea.
      now boundary.
  Qed.

  Definition BundledTypingInductionConcl : Type :=
    ltac:(let t := eval red in (AlgoTypingInductionConcl PTy PInf PInfRed PCheck) in
      let t' := weak_statement t in exact t').

  Definition BundledTypingInduction_stmt :=
    ltac:(
      let t := (type of (AlgoTypingInduction PTy PInf PInfRed PCheck)) in
      let ind := weak_statement t in
      exact ind).

End BundledTyping.

Corollary BundledTypingInduction `{!TypingSubst de} `{!TypeConstructorsInj de}
  `{!PropConstructorsInj de} PTy PInf PInfRed PCheck :
  BundledTypingInduction_stmt (ta := al) PTy PInf PInfRed PCheck.
Proof.
  red.
  intros.
  repeat match goal with |- prod _ _ => split end.
  all: intros * [].
  all: apply (algo_typing_discipline (ta := al) PTy PInf PInfRed PCheck) ;
    auto using algo_conv_sound_ty.
Qed.

Section TypingSoundness.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!PropConstructorsInj de}.
  Context `{ta : tag} `{conv : ConvType ta}.
  Hypothesis conv_sound :
    forall Γ A A', [Γ |-[de] A] -> [Γ |-[de] A'] -> [Γ |-[ta] A ≅ A'] -> [Γ |-[de] A ≅ A'].

  Let PTy (Γ : context) (A : term) :=
    [|-[de] Γ] -> [Γ |-[de] A].
  Let PInf (Γ : context) (A t : term) :=
    [|-[de] Γ] ->
    [Γ |-[de] t : A].
  Let PCheck (Γ : context) (A t : term) :=
    [Γ |-[de] A] ->
    [Γ |-[de] t : A].

  Theorem algo_typing_sound_generic : AlgoTypingInductionConcl PTy PInf PInf PCheck.
  Proof.
    subst PTy PInf PCheck.
    red.
    pose proof (algo_typing_discipline
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)) as [H' H] 
      ;
    cycle -1.
    1: repeat (split ; [
      intros ; apply H' ; tea ; match goal with H : sigT _ |- _ => destruct H | _ => idtac end ; gen_typing 
      | ..] ; clear H' ; try destruct H as [H' H]).
    1: now intros ; apply H ; gen_typing.
    all: tea ; now constructor.
  Qed.

  Theorem algo_infer_unique Γ A T t :
    [|-[de] Γ] ->
    [Γ |-[de] t : T] ->
    ([Γ |-[ta] t ▹ A] -> [Γ |-[de] A ≅ T]) × ([Γ |-[ta] t ▹h A] -> [Γ |-[de] A ≅ T]).
  Proof.
    pose proof (algo_typing_discipline 
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)) as [H' H] 
      ;
    cycle -1.
    1: shelve.
    all: easy.
    Unshelve.
    intros ; split ; intros Hal.
    all: eapply H in Hal ; eauto.
    all: now prod_hyp_splitter.
  Qed.

  Corollary algo_context_sound Γ : [|-[ta] Γ] -> [|-[de] Γ ].
  Proof.
    induction 1 as [| ???? HA] ; constructor ; tea.
    now eapply algo_typing_sound_generic in HA.
  Qed.

End TypingSoundness.

Definition algo_typing_sound `{!TypingSubst de} `{!TypeConstructorsInj de}
  `{!PropConstructorsInj de} :=
  algo_typing_sound_generic (ta := al) algo_conv_sound_ty.

Theorem bn_alg_typing_sound
  `{!TypingSubst de}
  `{!TypeConstructorsInj de}
  `{!PropConstructorsInj de} :

  BundledTypingInductionConcl
    (fun Γ A => [Γ |-[de] A])
    (fun Γ A t => [Γ |-[de] t : A])
    (fun Γ A t => [Γ |-[de] t : A])
    (fun Γ A t => [Γ |-[de] t : A]).
Proof.
  red.
  prod_splitter.
  all: intros * [].
  all: match goal with H : context [al] |- _ => eapply (algo_typing_sound_generic (ta := al)) in H end ;
    auto using algo_conv_sound_ty.
Qed.

Lemma bn_typing_sound 
  `{!TypingSubst de}
  `{!TypeConstructorsInj de}
  `{!PropConstructorsInj de}
  Γ t A :
  [Γ |-[bn] t : A] -> [Γ |-[de] t : A].
Proof.
  intros [???Hty?].
  econstructor ; tea.
  eapply algo_typing_sound_generic in Hty ; eauto using algo_conv_sound_ty.
Qed.

Corollary inf_conv_decl
  `{!TypingSubst de}
  `{!TypeConstructorsInj de}
  `{!PropConstructorsInj de}
  Γ t A A' :
  [Γ |-[al] t ▹ A] ->
  [Γ |-[de] A ≅ A'] ->
  [Γ |-[de] t : A'].
Proof.
  intros Ht Hconv.
  apply algo_typing_sound in Ht.
  all: gen_typing.
Qed.