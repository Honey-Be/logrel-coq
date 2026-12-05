(** * Stage J7: the truth model discharges the consistency hypothesis of the generic metatheory

    [NormalisationConsequences] states consistency ([consistency]: no closed inhabitant of
    [Empty]) and canonicity up to conversion ([nat_canonicity]) under the hypothesis
    [PropConsistency de], no closed proof of [pFalse]: such a proof would give, through
    [tPAbsurd], a closed neutral of every type, and normalisation alone cannot exclude it
    because proofs never compute.  [truth_consistent] discharges it
    ([PropConsistencyTruth]), so both results hold with every hypothesis discharged
    ([logrel_consistency], [logrel_nat_canonicity]). *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping
  AlgorithmicJudgments Bundled TypedConvProperties TypedConvInstances
  AlgorithmicTypingProperties PropertiesDefinition NeutralConvProperties NormalisationConsequences
  LogRelConsequences.
From LogRel.PropModel Require Import TruthConseq.
From LogRel.Graded Require Import ErasureFund.

Import DeclarativeTypingData.

#[export] Instance PropConsistencyTruth : PropConsistency de :=
  {| prop_consistency e := truth_consistent e |}.

Section Generic.
  Import AlgorithmicTypingProperties AlgorithmicTypedConvData DeclarativeTypingProperties.
  Import IntermediateTypingProperties BundledTypingData.
  #[local] Existing Instances
    TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel
    TermConstructorsInjLogRel PropConstructorsInjLogRel ConvNeutralConvPosLogRel
    ConvImpliesLogRel CompleteAlgoNormalisation NormalisationLogRel.

  Corollary logrel_consistency t : [ε |-[de] t : tEmpty] -> False.
  Proof. exact (consistency (t := t)). Qed.

  Corollary logrel_nat_canonicity t : [ε |-[de] t : tNat] ->
    ∑ n : nat, [ε |-[de] t ≅ Nat.iter n tSucc tZero : tNat].
  Proof. exact (nat_canonicity (t := t)). Qed.
End Generic.

Print Assumptions logrel_consistency.
Print Assumptions logrel_nat_canonicity.
