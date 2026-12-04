(** * LogRel.LogicalRelation.Definition.List : Definition of the logical relation for lists
    (graded fork, stage I4).  The type part follows the identity type (a parameter that is
    reducible in the same context, with its PER baked in); the term part follows the natural
    numbers (a mutual inductive closed under [cons]). *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of list types *)

Module ListRedTyPack.

  Record ListRedTyPack@{i} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term}
  : Type :=
  {
    parL : term ;
    parR : term ;
    redL : [Γ |- A :⤳*: tList parL] ;
    redR : [Γ |- B :⤳*: tList parR] ;
    eq : [Γ |- tList parL ≅ tList parR] ;
    parRed : LRPack@{i} Γ parL parR ;
    (* Bake in PER property for reducible conversion at the parameter, as for identity types *)
    parPER : PER parRed.(LRPack.eqTm) ;
  }.

  Record ListRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta}
    {Γ : context} {A B : term} {R : RedRel@{i j}} {LA : ListRedTyPack@{i} (Γ:=Γ) (A:=A) (B:=B)} :=
    {
      parAd : LRPackAdequate@{i j} R LA.(parRed) ;
    }.

  Arguments ListRedTyPack {_ _ _ _ _}.
  Arguments ListRedTyAdequate {_ _ _ _ _ _ _ _}.

  Definition outTy `{ta : tag} `{WfContext ta} `{WfType ta} `{RedType ta} `{ConvType ta} {Γ A B} : ListRedTyPack Γ A B -> term :=
    fun LA => tList LA.(parL).

  Arguments outTy {_ _ _ _ _ _ _ _} _ /.

End ListRedTyPack.

Export ListRedTyPack(ListRedTyPack, Build_ListRedTyPack, ListRedTyAdequate, Build_ListRedTyAdequate).


Module ListRedTmEq.
Section ListRedTmEq.
  Universe i.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {A B: term} {LA : ListRedTyPack@{i} Γ A B}.

  Inductive ListRedTmEq : term -> term -> Type :=
  | Build_ListRedTmEq {t u}
    (nfL nfR : term)
    (redL : [Γ |- t :⤳*: nfL : ListRedTyPack.outTy LA])
    (redR : [Γ |- u :⤳*: nfR : ListRedTyPack.outTy LA])
    (eq : [Γ |- nfL ≅ nfR : ListRedTyPack.outTy LA])
    (prop : ListPropEq nfL nfR) : ListRedTmEq t u

  with ListPropEq : term -> term -> Type :=
  | nilReq {P P'} :
    [Γ |- P] ->
    [Γ |- P'] ->
    [Γ |- LA.(ListRedTyPack.parL) ≅ P] ->
    [Γ |- LA.(ListRedTyPack.parL) ≅ P'] ->
    ListPropEq (tNil P) (tNil P')
  | consReq {P P' hd hd' tl tl'} :
    [Γ |- P] ->
    [Γ |- P'] ->
    [Γ |- LA.(ListRedTyPack.parL) ≅ P] ->
    [Γ |- LA.(ListRedTyPack.parL) ≅ P'] ->
    [LA.(ListRedTyPack.parRed) | _ ||- hd ≅ hd' : _ ] ->
    ListRedTmEq tl tl' ->
    ListPropEq (tCons P hd tl) (tCons P' hd' tl')
  | neReq {ne ne'} : [Γ ||-NeNf ne ≅ ne' : ListRedTyPack.outTy LA] -> ListPropEq ne ne'.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma ListPropEq_isList {t t' : term} :
      ListPropEq t t' -> isList t × isList t'.
    Proof.
      intros [| |?? []]; split; constructor.
      all: eapply convneu_whne; eassumption + now symmetry.
    Defined.

    Definition whnfL {t u} : ListPropEq t u -> whnf t.
    Proof. intros []%ListPropEq_isList; now eapply isList_whnf. Qed.

    Definition whnfR {t u} : ListPropEq t u -> whnf u.
    Proof. intros []%ListPropEq_isList; now eapply isList_whnf. Qed.

    Definition whredL {t u} : ListRedTmEq t u -> [Γ |- t ↘ ListRedTyPack.outTy LA].
    Proof.
      intros []; econstructor; tea; now eapply whnfL.
    Defined.

    Definition whredR {t u} : ListRedTmEq t u -> [Γ |- u ↘ ListRedTyPack.outTy LA].
    Proof.
      intros []; econstructor; tea; now eapply whnfR.
    Defined.

  End Def.

Scheme ListRedTmEq_mut_rect := Induction for ListRedTmEq Sort Type with
    ListPropEq_mut_rect := Induction for ListPropEq Sort Type.

Combined Scheme _ListRedEqInduction from
  ListRedTmEq_mut_rect,
  ListPropEq_mut_rect.

Let _ListRedEqInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := _ListRedEqInduction);
      let ind_ty := type of ind in
      exact ind_ty).

Let ListRedEqInductionType :=
  ltac: (let ind := eval cbv delta [_ListRedEqInductionType] zeta
    in _ListRedEqInductionType in
    let ind' := polymorphise ind in
  exact ind').

Lemma ListRedEqInduction : ListRedEqInductionType.
Proof.
  intros PRedEq PPropEq **; split; now apply (_ListRedEqInduction PRedEq PPropEq).
Defined.

End ListRedTmEq.
Arguments ListRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments ListPropEq {_ _ _ _ _ _ _ _ _ _ _ _}.
End ListRedTmEq.

Export ListRedTmEq(ListRedTmEq, Build_ListRedTmEq, ListPropEq, ListRedEqInduction, ListPropEq_isList).
