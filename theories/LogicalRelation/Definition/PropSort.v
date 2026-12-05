(** * LogRel.LogicalRelation.Definition.PropSort : Definition of the logical relation for the sort of
  impredicative propositions [tProp] and for the types of proofs [tPrf P] (stage J). *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of the sort of propositions *)

(** Propositions are terms of type [tProp]. Their reducibility is opaque: a reducible proposition
  reduces to a weak-head normal proposition, and the two sides are convertible. Since a proposition
  is never decoded as a set of terms (the proofs of every proposition are related by typing only,
  see [PrfRedTmEq] below), impredicative quantification never enters the logical relation. *)

Module PropRedTy.

  Record PropRedTy `{ta : tag} `{WfType ta} `{RedType ta}
    {Γ : context} {A B : term}
  : Set :=
  {
    redL : [Γ |- A :⤳*: tProp] ;
    redR : [Γ |- B :⤳*: tProp]
  }.

  Arguments PropRedTy {_ _ _}.
  Section PropRedTy.
  Context `{ta : tag} `{WfType ta} `{RedType ta}.

  Definition whredL {Γ A B} : PropRedTy Γ A B -> [Γ |- A ↘].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR {Γ A B} : PropRedTy Γ A B -> [Γ |- B ↘].
  Proof. intros []; econstructor; tea; constructor. Defined.

  End PropRedTy.
End PropRedTy.

Export PropRedTy(PropRedTy, Build_PropRedTy).
Notation "[ Γ ||-Prop A ≅ B ]" := (PropRedTy Γ A B) (at level 0, Γ, A at level 50).

#[program]
Instance WhRedTyPropRedTy `{GenericTypingProperties} {Γ} : WhRedTyRel Γ (PropRedTy Γ) :=
  {|
    whredtyL := fun A B RAB => PropRedTy.whredL RAB ;
    whredtyR := fun A B RAB => PropRedTy.whredR RAB ;
  |}.
Next Obligation.
  destruct h as [[] _]; cbn.
  eapply convty_propsort; gtyping.
Qed.

Module PropRedTmEq.
Section PropRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta}.

  Record PropRedTmEq {Γ t u} : Set :=
    {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : tProp] ;
      redR : [Γ |- u :⤳*: nfR : tProp ] ;
      propL : isProp nfL ;
      propR : isProp nfR ;
      eq : [Γ |- nfL ≅ nfR : tProp]
  }.
  Arguments PropRedTmEq : clear implicits.

  Definition whredL {Γ t u} : PropRedTmEq Γ t u -> [Γ |- t ↘ tProp].
  Proof.
    intros []; econstructor; tea; now eapply isProp_whnf.
  Defined.

  Definition whredR {Γ t u} : PropRedTmEq Γ t u -> [Γ |- u ↘ tProp].
  Proof.
    intros []; econstructor; tea; now eapply isProp_whnf.
  Defined.

End PropRedTmEq.
Arguments PropRedTmEq {_ _ _ _}.
End PropRedTmEq.

Export PropRedTmEq(PropRedTmEq,Build_PropRedTmEq).

Notation "[ Γ ||-Prop t ≅ u :Prop]" := (PropRedTmEq Γ t u).

#[program]
Instance PropRedTmEqWhRed `{GenericTypingProperties} {Γ} : WhRedTmRel Γ tProp (PropRedTmEq Γ) :=
  {| whredtmL := fun t u Rtu => PropRedTmEq.whredL Rtu ;
    whredtmR := fun t u Rtu => PropRedTmEq.whredR Rtu |}.
Next Obligation.
  now destruct h.
Qed.

(** ** Reducibility of the types of proofs *)

Module PrfRedTy.

  Record PrfRedTy `{ta : tag} `{WfType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta}
    {Γ : context} {A B : term}
  : Set :=
  {
    propL : term ;
    propR : term ;
    redL : [Γ |- A :⤳*: tPrf propL] ;
    redR : [Γ |- B :⤳*: tPrf propR] ;
    wfL : [Γ |- propL : tProp] ;
    wfR : [Γ |- propR : tProp] ;
    eq : [Γ |- propL ≅ propR : tProp]
  }.

  Arguments PrfRedTy {_ _ _ _ _}.
  Section PrfRedTy.
  Context `{ta : tag} `{WfType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta}.

  Definition outTy {Γ A B} (RA : PrfRedTy Γ A B) : term := tPrf RA.(propL).

  Definition whredL {Γ A B} : PrfRedTy Γ A B -> [Γ |- A ↘].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR {Γ A B} : PrfRedTy Γ A B -> [Γ |- B ↘].
  Proof. intros []; econstructor; tea; constructor. Defined.

  End PrfRedTy.
End PrfRedTy.

Export PrfRedTy(PrfRedTy, Build_PrfRedTy).
Arguments PrfRedTy.outTy _ /.
Notation "[ Γ ||-Prf A ≅ B ]" := (PrfRedTy Γ A B) (at level 0, Γ, A at level 50).

#[program]
Instance WhRedTyPrfRedTy `{GenericTypingProperties} {Γ} : WhRedTyRel Γ (PrfRedTy Γ) :=
  {|
    whredtyL := fun A B RAB => PrfRedTy.whredL RAB ;
    whredtyR := fun A B RAB => PrfRedTy.whredR RAB ;
  |}.
Next Obligation.
  destruct h; cbn.
  eapply convty_term, convtm_prf; tea.
Qed.

(** Proofs are related by typing only (definitional proof irrelevance); we still record that they
  reduce to a weak-head normal form, so that normalisation covers proofs too. *)
Module PrfRedTmEq.
Section PrfRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta}.

  Record PrfRedTmEq {Γ A B} {RA : PrfRedTy Γ A B} {t u} : Set :=
    {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : PrfRedTy.outTy RA] ;
      redR : [Γ |- u :⤳*: nfR : PrfRedTy.outTy RA] ;
      whL : whnf nfL ;
      whR : whnf nfR
  }.
  Arguments PrfRedTmEq : clear implicits.

  Definition whredL {Γ A B RA t u} : PrfRedTmEq Γ A B RA t u -> [Γ |- t ↘ PrfRedTy.outTy RA].
  Proof.
    intros []; econstructor; tea.
  Defined.

  Definition whredR {Γ A B RA t u} : PrfRedTmEq Γ A B RA t u -> [Γ |- u ↘ PrfRedTy.outTy RA].
  Proof.
    intros []; econstructor; tea.
  Defined.

End PrfRedTmEq.
Arguments PrfRedTmEq {_ _ _ _ _ _}.
End PrfRedTmEq.

Export PrfRedTmEq(PrfRedTmEq,Build_PrfRedTmEq).

Notation "[ Γ ||-Prf t ≅ u : A | RA ]" := (PrfRedTmEq Γ A _ RA t u).

#[program]
Instance PrfRedTmEqWhRed `{GenericTypingProperties} {Γ A B} (RA : [Γ ||-Prf A ≅ B])
  : WhRedTmRel Γ (PrfRedTy.outTy RA) (PrfRedTmEq Γ A B RA) :=
  {| whredtmL := fun t u Rtu => PrfRedTmEq.whredL Rtu ;
    whredtmR := fun t u Rtu => PrfRedTmEq.whredR Rtu |}.
Next Obligation.
  destruct h as [?? [] [] ??]; cbn.
  eapply convtm_irrelevance; tea.
  apply RA.
Qed.
