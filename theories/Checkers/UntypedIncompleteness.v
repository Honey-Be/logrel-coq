(** * LogRel.Checkers.UntypedIncompleteness: in J, the untyped checker rejects convertible types. *)
From Stdlib Require Import Nat Lia Arith.
From Equations Require Import Equations.
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping AlgorithmicJudgments.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties NormalisationDefinition.
From LogRel.Algorithmic Require Import Bundled TypedConvProperties AlgorithmicTypingProperties UntypedConvSoundness UntypedTypedConv.

From LogRel.Checkers Require Import Functions Views Soundness CtxAccessCorrectness ReductionCorrectness UntypedTermination.
From PartialFun Require Import Monad PartialFun MonadExn.

Set Universe Polymorphism.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

(** Upstream proves negative soundness of the untyped checker: when it fails, the two types are
  not convertible. Its proof assumes [ConvNeutralConv de] (structural neutral conversion is
  complete at every type), which is false in J ([conv_neutral_conv_false]): two distinct proof
  variables of one proposition are convertible by proof irrelevance, and the untyped checker
  compares them structurally. Here the statement itself is refuted: in the context
  [P : tProp, x : tPrf P, y : tPrf P], the types [Id (Prf P) y y] and [Id (Prf P) y x] are
  convertible, and the untyped checker terminates on them with an exception. The typed checker
  ([Decidability.check]) decides typing; only the untyped one is incomplete. *)

Definition inc_T : term := tId (tPrf (tRel 2)) (tRel 0) (tRel 0).
Definition inc_V : term := tId (tPrf (tRel 2)) (tRel 0) (tRel 1).

Lemma inc_prf_ty : [prf_ctx |-[de] tPrf (tRel 2)].
Proof.
  eapply DeclarativeTyping.wfTypePrf, prf_ctx_prop.
Qed.

Lemma inc_T_ty : [prf_ctx |-[de] inc_T].
Proof.
  destruct prf_ctx_vars.
  eapply DeclarativeTyping.wftTypeId ; tea.
  exact inc_prf_ty.
Qed.

Lemma inc_V_ty : [prf_ctx |-[de] inc_V].
Proof.
  destruct prf_ctx_vars.
  eapply DeclarativeTyping.wftTypeId ; tea.
  exact inc_prf_ty.
Qed.

Lemma inc_conv : [prf_ctx |-[de] inc_T ≅ inc_V].
Proof.
  destruct prf_ctx_vars.
  eapply DeclarativeTyping.TypeIdCong.
  - eapply TypeRefl, inc_prf_ty.
  - now eapply TermRefl.
  - exact prf_ctx_vars_conv.
Qed.

(** The untyped algorithmic conversion does not relate them: it compares [tRel 0] with [tRel 1]. *)
Lemma inc_not_uconv : [inc_T ≅ inc_V] -> False.
Proof.
  unfold inc_T, inc_V.
  intros h ; inversion h as [? ? ? ? r r' h'] ; subst.
  eapply red_whnf in r ; [|constructor].
  eapply red_whnf in r' ; [|constructor].
  subst.
  inversion h' ; subst.
  all: first
    [ match goal with H : UConvAlg (tRel 0) (tRel 1) |- _ => exact (prf_ctx_vars_not_uconv H) end
    | match goal with H : UConvNeuAlg _ _ |- _ => inversion H end
    | match goal with H : isPrfHead _ |- _ => inversion H end ].
Qed.

Section UntypedIncomplete.

  Context `{!TypingSubst de} `{!TypeConstructorsInj de} `{!TypeReductionComplete de}
    `{!ConvImplies de al} `{!Normalisation de} `{!DeepNormalisation de}.

  (** The untyped checker terminates on these types (they are well-formed), and cannot succeed,
    since success implies untyped algorithmic conversion ([implem_uconv_sound]). *)
  Theorem uconv_rejects_convertible :
    [prf_ctx |-[de] inc_T ≅ inc_V] ×
    exists e, graph uconv (prf_ctx, inc_T, inc_V) (exception e).
  Proof.
    split ; [exact inc_conv|].
    destruct (uconv_terminates prf_ctx inc_T inc_V inc_T_ty inc_V_ty) as [[[]|e] Hg].
    - exfalso. eapply inc_not_uconv, implem_uconv_sound.
      exact Hg.
    - now exists e.
  Qed.

  (** Negative soundness of the untyped checker is false in J. *)
  Corollary uconv_negative_soundness_false :
    ~ (forall Γ T V e, graph uconv (Γ,T,V) (exception e) ->
        [Γ |-[de] T] -> [Γ |-[de] V] -> [Γ |-[de] T ≅ V] -> False).
  Proof.
    intros H.
    destruct uconv_rejects_convertible as [Hc [e He]].
    eapply H ; tea.
    - exact inc_T_ty.
    - exact inc_V_ty.
  Qed.

End UntypedIncomplete.
