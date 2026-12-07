(** * LogRel.LogicalRelation.Definition.Pi : Definition of the logical relation for dependent products *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Poly.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of product types *)

Definition PiRedTyPack `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta} :=
  ParamRedTyPack (T:=tProd).

Definition PiRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (R : RedRel@{i j}) (ΠA : PiRedTyPack@{i} Γ A B)
  : Type@{j} := PolyRedPackAdequate R ΠA.

Module PiRedTyPack := ParamRedTyPack.

Inductive isLRFun `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΠA : PiRedTyPack Γ A B) : term -> Type :=
| LamLRFun : forall A' t : term,
    [Γ |- A'] ->
    [Γ |-  ΠA.(PiRedTyPack.domL) ≅ A'] ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(PiRedTyPack.domL)⟨ρ⟩ ]),
      [ΠA.(PolyRedPack.posRed) ρ h ha | Δ ||- t[a .: (ρ >> tRel)] ≅ t[b .: (ρ >> tRel)] : ΠA.(PiRedTyPack.codL)[a .: (ρ >> tRel)]]) ->
  isLRFun ΠA (tLambda ΠA.(PiRedTyPack.grd) A' t)
| NeLRFun : forall f : term, [Γ |- f ~ f : PiRedTyPack.outTy ΠA] -> isLRFun ΠA f.

Module PiRedTmEq.

  Import PiRedTyPack.

  Definition appRed `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ A B} (ΠA : PiRedTyPack Γ A B) (nfL nfR : term) Δ a b :=
    forall (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (hab : [ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(domL)⟨ρ⟩ ] ),
      [ ΠA.(PolyRedPack.posRed) ρ h hab | Δ ||- tApp ΠA.(grd) nfL⟨ρ⟩ a ≅ tApp ΠA.(grd) nfR⟨ρ⟩ b : _ ].

  Arguments appRed /.

  Record PiRedTm `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B} {ΠA : PiRedTyPack Γ A B} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : outTy ΠA ];
    isfun : isLRFun ΠA nf;
  }.

  Arguments PiRedTm {_ _ _ _ _ _ _ _ _ _ _ _}.

  Definition whred `{GenericTypingProperties}
    {Γ : context} {A B} {ΠA : PiRedTyPack Γ A B} {t : term} :
    PiRedTm ΠA t -> [Γ |- t ↘  outTy ΠA].
  Proof.
    intros [?? isfun]; econstructor; tea; destruct isfun.
    1: gtyping.
    constructor; now eapply convneu_whne.
  Defined.

  Record PiRedTmEq `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {ΠA : PiRedTyPack Γ A B} {t u : term}
  : Type := {
    redL : PiRedTm ΠA t ;
    redR : PiRedTm ΠA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : outTy ΠA ];
    eqApp {Δ a b} : appRed ΠA redL.(nf) redR.(nf) Δ a b;
  }.

  Arguments PiRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

  Definition whredL `{GenericTypingProperties}
    {Γ : context} {A B} {ΠA : PiRedTyPack Γ A B} {t u : term} :
    PiRedTmEq ΠA t u -> [Γ |- t ↘  outTy ΠA].
  Proof. intros []; now eapply whred. Defined.

  Definition whredR `{GenericTypingProperties}
    {Γ : context} {A B} {ΠA : PiRedTyPack Γ A B} {t u : term} :
    PiRedTmEq ΠA t u -> [Γ |- u ↘  outTy ΠA].
  Proof. intros []; now eapply whred. Defined.

End PiRedTmEq.

Export PiRedTmEq(PiRedTm,Build_PiRedTm,PiRedTmEq,Build_PiRedTmEq).

(** Graded fork: the grade of a reducible λ is the projection [PiRedTyPack.grd];
    unification does not always see through it, so we state it as an equation. *)
Lemma LamLRFun' `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΠA : PiRedTyPack Γ A B) (g : grade) (A' t : term) :
    g = ΠA.(PiRedTyPack.grd) ->
    [Γ |- A'] ->
    [Γ |-  ΠA.(PiRedTyPack.domL) ≅ A'] ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(PiRedTyPack.domL)⟨ρ⟩ ]),
      [ΠA.(PolyRedPack.posRed) ρ h ha | Δ ||- t[a .: (ρ >> tRel)] ≅ t[b .: (ρ >> tRel)] : ΠA.(PiRedTyPack.codL)[a .: (ρ >> tRel)]]) ->
  isLRFun ΠA (tLambda g A' t).
Proof. intros ->; now constructor. Qed.

Ltac lam_lrfun := eapply LamLRFun'; try (match goal with |- @eq grade _ _ => reflexivity end).

(** ** Stage O: reducibility of grade-0 product types *)

(** A grade-0 product [tProd g dom cod⟨↑⟩] (with [is0 g = true]) has a codomain formed in
    [Γ].  Its functions ignore their argument: applying one function to any two reducible
    arguments gives reducibly equal results, and two functions are equal when their
    applications to any two reducible arguments are.  The last clause contains the
    application of [f] to [a] and of [g] to the same [a] (b := a), and, for [f = g], the
    irrelevance [f·a ≅ f·b]. *)

Definition PiRedTyPack0 `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta} :=
  ParamRedTyPack0 (T:=tProd).

Definition PiRedTyAdequate0@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (R : RedRel@{i j}) (ΠA : PiRedTyPack0@{i} Γ A B)
  : Type@{j} := ArrRedPackAdequate R ΠA.

Module PiRedTyPack0 := ParamRedTyPack0.

Inductive isLRFun0 `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΠA : PiRedTyPack0 Γ A B) : term -> Type :=
| LamLRFun0 : forall A' t : term,
    [Γ |- A'] ->
    [Γ |-  ΠA.(PiRedTyPack0.domL) ≅ A'] ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(ArrRedPack.shpRed) ρ h | Δ ||- a ≅ a : ΠA.(PiRedTyPack0.domL)⟨ρ⟩ ])
      (hb : [ ΠA.(ArrRedPack.shpRed) ρ h | Δ ||- b ≅ b : ΠA.(PiRedTyPack0.domL)⟨ρ⟩ ]),
      [ΠA.(ArrRedPack.posRed) ρ h | Δ ||- t[a .: (ρ >> tRel)] ≅ t[b .: (ρ >> tRel)] : ΠA.(PiRedTyPack0.codL)⟨ρ⟩]) ->
  isLRFun0 ΠA (tLambda ΠA.(PiRedTyPack0.grd) A' t)
| NeLRFun0 : forall f : term, [Γ |- f ~ f : PiRedTyPack0.outTy0 ΠA] -> isLRFun0 ΠA f.

Module PiRedTmEq0.

  Import PiRedTyPack0.

  Definition appRed0 `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ A B} (ΠA : PiRedTyPack0 Γ A B) (nfL nfR : term) Δ a b :=
    forall (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ΠA.(ArrRedPack.shpRed) ρ h | Δ ||- a ≅ a : ΠA.(domL)⟨ρ⟩ ])
      (hb : [ΠA.(ArrRedPack.shpRed) ρ h | Δ ||- b ≅ b : ΠA.(domL)⟨ρ⟩ ]),
      [ ΠA.(ArrRedPack.posRed) ρ h | Δ ||- tApp ΠA.(grd) nfL⟨ρ⟩ a ≅ tApp ΠA.(grd) nfR⟨ρ⟩ b : ΠA.(codL)⟨ρ⟩ ].

  Arguments appRed0 /.

  Record PiRedTm0 `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B} {ΠA : PiRedTyPack0 Γ A B} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : outTy0 ΠA ];
    isfun : isLRFun0 ΠA nf;
  }.

  Arguments PiRedTm0 {_ _ _ _ _ _ _ _ _ _ _ _}.

  Definition whred `{GenericTypingProperties}
    {Γ : context} {A B} {ΠA : PiRedTyPack0 Γ A B} {t : term} :
    PiRedTm0 ΠA t -> [Γ |- t ↘  outTy0 ΠA].
  Proof.
    intros [?? isfun]; econstructor; tea; destruct isfun.
    1: gtyping.
    constructor; now eapply convneu_whne.
  Defined.

  Record PiRedTmEq0 `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {ΠA : PiRedTyPack0 Γ A B} {t u : term}
  : Type := {
    redL : PiRedTm0 ΠA t ;
    redR : PiRedTm0 ΠA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : outTy0 ΠA ];
    eqApp {Δ a b} : appRed0 ΠA redL.(nf) redR.(nf) Δ a b;
  }.

  Arguments PiRedTmEq0 {_ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

  Definition whredL `{GenericTypingProperties}
    {Γ : context} {A B} {ΠA : PiRedTyPack0 Γ A B} {t u : term} :
    PiRedTmEq0 ΠA t u -> [Γ |- t ↘  outTy0 ΠA].
  Proof. intros []; now eapply whred. Defined.

  Definition whredR `{GenericTypingProperties}
    {Γ : context} {A B} {ΠA : PiRedTyPack0 Γ A B} {t u : term} :
    PiRedTmEq0 ΠA t u -> [Γ |- u ↘  outTy0 ΠA].
  Proof. intros []; now eapply whred. Defined.

End PiRedTmEq0.

Export PiRedTmEq0(PiRedTm0,Build_PiRedTm0,PiRedTmEq0,Build_PiRedTmEq0).

(** See [LamLRFun']. *)
Lemma LamLRFun0' `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΠA : PiRedTyPack0 Γ A B) (g : grade) (A' t : term) :
    g = ΠA.(PiRedTyPack0.grd) ->
    [Γ |- A'] ->
    [Γ |-  ΠA.(PiRedTyPack0.domL) ≅ A'] ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(ArrRedPack.shpRed) ρ h | Δ ||- a ≅ a : ΠA.(PiRedTyPack0.domL)⟨ρ⟩ ])
      (hb : [ ΠA.(ArrRedPack.shpRed) ρ h | Δ ||- b ≅ b : ΠA.(PiRedTyPack0.domL)⟨ρ⟩ ]),
      [ΠA.(ArrRedPack.posRed) ρ h | Δ ||- t[a .: (ρ >> tRel)] ≅ t[b .: (ρ >> tRel)] : ΠA.(PiRedTyPack0.codL)⟨ρ⟩]) ->
  isLRFun0 ΠA (tLambda g A' t).
Proof. intros ->; now constructor. Qed.

Ltac lam_lrfun0 := eapply LamLRFun0'; try (match goal with |- @eq grade _ _ => reflexivity end).
