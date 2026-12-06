(** * LogRel.LogicalRelation.Definition.Id : Definition of the logical relation for indentity types *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Logical relation for Identity types *)

Module IdRedTyPack.

  Record IdRedTyPack@{i} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term}
  : Type :=
  {
    tyL : term ;
    tyR : term ;
    lhsL : term ;
    lhsR : term ;
    rhsL : term ;
    rhsR : term ;
    redL : [Γ |- A :⤳*: tId tyL lhsL rhsL] ;
    redR : [Γ |- B :⤳*: tId tyR lhsR rhsR] ;
    eq : [Γ |- tId tyL lhsL rhsL ≅ tId tyR lhsR rhsR] ;
    tyRed : LRPack@{i} Γ tyL tyR ;
    lhsRed : [ tyRed | Γ ||- lhsL ≅ lhsR : _ ] ;
    rhsRed : [ tyRed | Γ ||- rhsL ≅ rhsR : _ ] ;
    (* Bake in PER property for reducible conversion at ty  to cut dependency cycles *)
    tyPER : PER tyRed.(LRPack.eqTm) ;
    (** Stage OB: the propositions [Eq] of the two sides are convertible.  Reflexivity proofs are
        typed at the parameters of the left side, and this moves them to the right side; it is
        baked in, like [tyPER], because the congruence of [tEq] is a theorem about the logical
        relation (it needs the reducibility of casts), not a rule of the generic interface. *)
    eqPrf : [Γ |- tPrf (tEq tyL lhsL rhsL) ≅ tPrf (tEq tyR lhsR rhsR)] ;
  }.

  Record IdRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term} {R : RedRel@{i j}} {IA : IdRedTyPack@{i} (Γ:=Γ) (A:=A) (B:=B)} :=
    {
      tyAd : LRPackAdequate@{i j} R IA.(tyRed) ;
    }.

  Arguments IdRedTyPack {_ _ _ _ _}.
  Arguments IdRedTyAdequate {_ _ _ _ _ _ _ _}.

  Definition outTy `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta} {Γ A B} : IdRedTyPack Γ A B -> term :=
    fun IA => tId IA.(tyL) IA.(lhsL) IA.(rhsL).

  Arguments outTy {_ _ _ _ _ _ _ _} _ /.

End IdRedTyPack.

Export IdRedTyPack(IdRedTyPack, Build_IdRedTyPack, IdRedTyAdequate, Build_IdRedTyAdequate).


Module IdRedTmEq.
Section IdRedTmEq.
  Universe i.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {A B: term} {IA : IdRedTyPack@{i} Γ A B}.

  Inductive IdPropEq : term -> term -> Type :=
  (** Stage OB: [tRefl] is Forded, [tRefl A x y p : Id A x y] with [p : Prf (Eq A x y)], so its
      endpoints are related to the two endpoints of the identity type separately.  Both proofs
      are typed at the parameters of the identity type (its left side), where the reductions of
      cast and J on a reflexivity proof need them ([eqPrf] moves them to the right side), and at
      their own parameters, which the typing of a reflexivity proof needs: the generic interface
      has no inversion, and relating two reflexivity proofs with different parameters
      ([convtm_refl]) uses both. *)
  | reflReq {A A' x x' y y' p p'} :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- x : A] ->
    [Γ |- x' : A'] ->
    [Γ |- y : A] ->
    [Γ |- y' : A'] ->
    [Γ |- p : tPrf (tEq IA.(IdRedTyPack.tyL) IA.(IdRedTyPack.lhsL) IA.(IdRedTyPack.rhsL))] ->
    [Γ |- p' : tPrf (tEq IA.(IdRedTyPack.tyL) IA.(IdRedTyPack.lhsL) IA.(IdRedTyPack.rhsL))] ->
    [Γ |- p : tPrf (tEq A x y)] ->
    [Γ |- p' : tPrf (tEq A' x' y')] ->
    [Γ |- IA.(IdRedTyPack.tyL) ≅ A] ->
    [Γ |- IA.(IdRedTyPack.tyL) ≅ A'] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.lhsL) ≅ x : _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.lhsL) ≅ x' : _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.rhsL) ≅ y : _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.rhsL) ≅ y' : _ ] ->
    IdPropEq (tRefl A x y p) (tRefl A' x' y' p')
  | neReq {ne ne'} : [Γ ||-NeNf ne ≅ ne' : IdRedTyPack.outTy IA] -> IdPropEq ne ne'.


  Record IdRedTmEq  {t u : term} : Type :=
    Build_IdRedTmEq {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : IdRedTyPack.outTy IA ] ;
      redR : [Γ |- u :⤳*: nfR : IdRedTyPack.outTy IA ] ;
      eq : [Γ |- nfL ≅ nfR : IdRedTyPack.outTy IA] ;
      prop : IdPropEq nfL nfR ;
  }.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma IdPropEq_isId {t t'} : IdPropEq t t' -> isId t × isId t'.
    Proof.
      intros [|?? []]; split; constructor.
      all: eapply convneu_whne; eassumption + now symmetry.
    Defined.

    Definition whnfL {t u} : IdPropEq t u -> whnf t.
    Proof. intros []%IdPropEq_isId ; now eapply isId_whnf. Qed.

    Definition whnfR {t u} : IdPropEq t u -> whnf u.
    Proof. intros []%IdPropEq_isId ; now eapply isId_whnf. Qed.

    Definition whredL {t u} : @IdRedTmEq t u -> [Γ |- t ↘ IdRedTyPack.outTy IA].
    Proof. intros []; econstructor; tea; now eapply whnfL. Defined.

    Definition whredR {t u} : @IdRedTmEq t u -> [Γ |- u ↘ IdRedTyPack.outTy IA].
    Proof. intros []; econstructor; tea; now eapply whnfR. Defined.
  End Def.

End IdRedTmEq.
Arguments IdRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments IdPropEq {_ _ _ _ _ _ _ _ _ _}.
End IdRedTmEq.

Export IdRedTmEq(IdRedTmEq,Build_IdRedTmEq, IdPropEq, IdPropEq_isId).
