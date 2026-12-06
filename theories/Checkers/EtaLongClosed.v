(** * Stage J8, closed: η-long normal forms with every hypothesis discharged

    The results of [EtaLong] are stated over the abstract properties of declarative typing
    used by the algorithmic conversion (substitution, completeness of reduction, injectivity
    of type constructors, completeness of bundled conversion).  The logical relation provides
    all of them, so the results hold outright. *)
From Stdlib Require Import Lia.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping AlgorithmicJudgments
  Bundled TypedConvProperties TypedConvInstances AlgorithmicTypingProperties PropertiesDefinition
  NeutralConvProperties NormalisationConsequences LogRelConsequences.
From LogRel.Checkers Require Import EtaLong.

From LogRel.TypingProperties Require Import DeclarativeProperties NeutralConvProperties.
Import AlgorithmicTypingProperties AlgorithmicTypedConvData DeclarativeTypingProperties.
Import IntermediateTypingProperties BundledTypingData.

#[local] Existing Instances
  TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel
  TermConstructorsInjLogRel PropConstructorsInjLogRel ConvNeutralConvPosLogRel
  ConvImpliesLogRel CompleteAlgoNormalisation.

Theorem nf_ty_total_closed {Γ A} : [Γ |-[de] A] -> ∑ v, NfTy Γ A v.
Proof. exact nf_ty_total. Qed.

Theorem nf_tm_total_closed {Γ A t} : [Γ |-[de] t : A] -> ∑ v, NfTm Γ A t v.
Proof. exact nf_tm_total. Qed.

Theorem nf_ty_conv_iff_closed {Γ A B v w} : [Γ |-[de] A] -> [Γ |-[de] B] ->
  NfTy Γ A v -> NfTy Γ B w -> ([Γ |-[de] A ≅ B] -> v = w) × (v = w -> [Γ |-[de] A ≅ B]).
Proof. exact nf_ty_conv_iff. Qed.

Theorem nf_tm_conv_iff_closed {Γ A t u v w} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] ->
  NfTm Γ A t v -> NfTm Γ A u w ->
  ([Γ |-[de] t ≅ u : A] -> v = w) × (v = w -> [Γ |-[de] t ≅ u : A]).
Proof. exact nf_tm_conv_iff. Qed.

Theorem nf_fuel_total_closed {Γ A t} : [Γ |-[de] t : A] ->
  ∑ k v, forall k', k <= k' -> nf_fuel k' Γ A t = Some v.
Proof. exact nf_fuel_total. Qed.

Theorem nf_fuel_decides_conv_closed {Γ A t u} : [Γ |-[de] t : A] -> [Γ |-[de] u : A] ->
  ∑ k v w, [× nf_fuel k Γ A t = Some v, nf_fuel k Γ A u = Some w &
    ([Γ |-[de] t ≅ u : A] -> v = w) × (v = w -> [Γ |-[de] t ≅ u : A])].
Proof. exact nf_fuel_decides_conv. Qed.

Theorem nf_ty_fuel_decides_conv_closed {Γ A B} : [Γ |-[de] A] -> [Γ |-[de] B] ->
  ∑ k v w, [× nf_ty_fuel k Γ A = Some v, nf_ty_fuel k Γ B = Some w &
    ([Γ |-[de] A ≅ B] -> v = w) × (v = w -> [Γ |-[de] A ≅ B])].
Proof. exact nf_ty_fuel_decides_conv. Qed.

(** η-long shapes and the normaliser's soundness and completeness need no hypothesis. *)
Print Assumptions nf_ty_total_closed.
Print Assumptions nf_tm_total_closed.
Print Assumptions nf_ty_conv_iff_closed.
Print Assumptions nf_tm_conv_iff_closed.
Print Assumptions nf_fuel_total_closed.
Print Assumptions nf_fuel_decides_conv_closed.
Print Assumptions nf_ty_fuel_decides_conv_closed.
Print Assumptions nf_ty_det.
Print Assumptions nf_tm_det.
Print Assumptions nf_fuel_sound.
Print Assumptions nf_fuel_complete.
Print Assumptions nf_tm_pi_shape.
Print Assumptions nf_tm_sig_shape.
Print Assumptions nf_tm_prf_shape.
