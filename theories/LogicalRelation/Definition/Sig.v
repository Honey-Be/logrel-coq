(** * LogRel.LogicalRelation.Definition.Sig : Definition of the logical relation for dependent sums *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Poly.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of dependent sum types *)

Definition SigRedTyPack `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta} :=
  ParamRedTyPack (T:=tSig).

Definition SigRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (R : RedRel@{i j}) (ΣA : SigRedTyPack@{i} Γ A B)
  : Type@{j} := PolyRedPackAdequate R ΣA.

Module SigRedTyPack := ParamRedTyPack.

Inductive isLRPair `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΣA : SigRedTyPack Γ A B) : term -> Type :=
| PairLRPair : forall (A' B' a b : term)
      (wtydom : [Γ |- A'])
      (convtydom : [Γ |- SigRedTyPack.domL ΣA ≅ A'])
      (wtycod : [Γ |- B'[a..]])
      (convtycod : [Γ |- (SigRedTyPack.codL ΣA)[a..] ≅ B'[a..]])
  (rfst : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.shpRed) ρ h | Δ ||- a⟨ρ⟩ ≅ a⟨ρ⟩ : (SigRedTyPack.domL ΣA)⟨ρ⟩])
  (rsnd : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.posRed) ρ h (rfst ρ h) | Δ ||- b⟨ρ⟩ ≅ b⟨ρ⟩ : (SigRedTyPack.codL ΣA)[a⟨ρ⟩ .: (ρ >> tRel)] ]),

  isLRPair ΣA (tPair (SigRedTyPack.grd ΣA) A' B' a b)

| NeLRPair : forall p : term, [Γ |- p ~ p : SigRedTyPack.outTy ΣA] -> isLRPair ΣA p.

Module SigRedTmEq.

  Record SigRedTm `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {ΣA : SigRedTyPack Γ A B} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : SigRedTyPack.outTy ΣA ];
    ispair : isLRPair ΣA nf;
  }.

  Arguments SigRedTm {_ _ _ _ _ _ _ _ _ _ _ _}.

  Lemma whnf `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t} :
    forall (red : SigRedTm ΣA t), whnf (nf red).
  Proof.
    intros [? ? ispair]; simpl; destruct ispair; constructor; tea.
    now eapply convneu_whne.
  Qed.

  Definition whred `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t} :
    SigRedTm ΣA t -> [Γ |- t ↘  SigRedTyPack.outTy ΣA].
  Proof.
    intros [?? ispair]; econstructor; tea.
    destruct ispair; constructor; now eapply convneu_whne.
  Defined.

  Record SigRedTmEq `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {ΣA : SigRedTyPack Γ A B} {t u : term}
  : Type := {
    redL : SigRedTm ΣA t ;
    redR : SigRedTm ΣA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : SigRedTyPack.outTy ΣA ];
    eqFst [Δ] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
      [ΣA.(PolyRedPack.shpRed) ρ h | Δ ||- tFst ΣA.(SigRedTyPack.grd) redL.(nf)⟨ρ⟩ ≅ tFst ΣA.(SigRedTyPack.grd) redR.(nf)⟨ρ⟩ : ΣA.(ParamRedTyPack.domL)⟨ρ⟩] ;
    eqSnd [Δ] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
      [ΣA.(PolyRedPack.posRed) ρ h (eqFst ρ h) | Δ ||- tSnd ΣA.(SigRedTyPack.grd) redL.(nf)⟨ρ⟩ ≅ tSnd ΣA.(SigRedTyPack.grd) redR.(nf)⟨ρ⟩ : _] ;
  }.

  Arguments SigRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t u} :
    SigRedTmEq ΣA t u -> [Γ |- t ↘  SigRedTyPack.outTy ΣA ].
  Proof. intros []; now eapply whred. Defined.

  Definition whredR `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack Γ A B} {t u} :
    SigRedTmEq ΣA t u -> [Γ |- u ↘  SigRedTyPack.outTy ΣA ].
  Proof. intros []; now eapply whred. Defined.

End SigRedTmEq.

Export SigRedTmEq(SigRedTm,Build_SigRedTm, SigRedTmEq,Build_SigRedTmEq).
(** Graded fork: see [lam_lrfun]. *)
Lemma PairLRPair' `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΣA : SigRedTyPack Γ A B) (g : grade) (A' B' a b : term)
      (eqg : g = SigRedTyPack.grd ΣA)
      (wtydom : [Γ |- A'])
      (convtydom : [Γ |- SigRedTyPack.domL ΣA ≅ A'])
      (wtycod : [Γ |- B'[a..]])
      (convtycod : [Γ |- (SigRedTyPack.codL ΣA)[a..] ≅ B'[a..]])
  (rfst : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.shpRed) ρ h | Δ ||- a⟨ρ⟩ ≅ a⟨ρ⟩ : (SigRedTyPack.domL ΣA)⟨ρ⟩])
  (rsnd : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.posRed) ρ h (rfst ρ h) | Δ ||- b⟨ρ⟩ ≅ b⟨ρ⟩ : (SigRedTyPack.codL ΣA)[a⟨ρ⟩ .: (ρ >> tRel)] ]) :
  isLRPair ΣA (tPair g A' B' a b).
Proof. subst; now eapply PairLRPair. Qed.

Ltac pair_lrpair := unshelve eapply PairLRPair'; try (match goal with |- @eq grade _ _ => reflexivity end).

(** ** Stage O: reducibility of grade-0 dependent sums *)

(** A grade-0 pair has an irrelevant first component: [tFst 0] is not typable, so the term
    relation compares second components only.  A pair keeps the typing of its first
    component (needed by [isWfPair] for η) but no reducibility of it. *)

Definition SigRedTyPack0 `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta} :=
  ParamRedTyPack0 (T:=tSig).

Definition SigRedTyAdequate0@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (R : RedRel@{i j}) (ΣA : SigRedTyPack0@{i} Γ A B)
  : Type@{j} := ArrRedPackAdequate R ΣA.

Module SigRedTyPack0 := ParamRedTyPack0.

Inductive isLRPair0 `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΣA : SigRedTyPack0 Γ A B) : term -> Type :=
| PairLRPair0 : forall (A' B' a b : term)
      (wtydom : [Γ |- A'])
      (convtydom : [Γ |- SigRedTyPack0.domL ΣA ≅ A'])
      (wtyfst : [Γ |- a : SigRedTyPack0.domL ΣA])
      (wtycod : [Γ |- B'[a..]])
      (convtycod : [Γ |- SigRedTyPack0.codL ΣA ≅ B'[a..]])
  (rsnd : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(ArrRedPack.posRed) ρ h | Δ ||- b⟨ρ⟩ ≅ b⟨ρ⟩ : (SigRedTyPack0.codL ΣA)⟨ρ⟩ ]),

  isLRPair0 ΣA (tPair (SigRedTyPack0.grd ΣA) A' B' a b)

| NeLRPair0 : forall p : term, [Γ |- p ~ p : SigRedTyPack0.outTy0 ΣA] -> isLRPair0 ΣA p.

Module SigRedTmEq0.

  Record SigRedTm0 `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {ΣA : SigRedTyPack0 Γ A B} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : SigRedTyPack0.outTy0 ΣA ];
    ispair : isLRPair0 ΣA nf;
  }.

  Arguments SigRedTm0 {_ _ _ _ _ _ _ _ _ _ _ _}.

  Lemma whnf `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack0 Γ A B} {t} :
    forall (red : SigRedTm0 ΣA t), whnf (nf red).
  Proof.
    intros [? ? ispair]; simpl; destruct ispair; constructor; tea.
    now eapply convneu_whne.
  Qed.

  Definition whred `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack0 Γ A B} {t} :
    SigRedTm0 ΣA t -> [Γ |- t ↘  SigRedTyPack0.outTy0 ΣA].
  Proof.
    intros [?? ispair]; econstructor; tea.
    destruct ispair; constructor; now eapply convneu_whne.
  Defined.

  Record SigRedTmEq0 `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta} `{RedTerm ta}
    {Γ : context} {A B : term} {ΣA : SigRedTyPack0 Γ A B} {t u : term}
  : Type := {
    redL : SigRedTm0 ΣA t ;
    redR : SigRedTm0 ΣA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : SigRedTyPack0.outTy0 ΣA ];
    eqSnd [Δ] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
      [ΣA.(ArrRedPack.posRed) ρ h | Δ ||- tSnd ΣA.(SigRedTyPack0.grd) redL.(nf)⟨ρ⟩ ≅ tSnd ΣA.(SigRedTyPack0.grd) redR.(nf)⟨ρ⟩ : (SigRedTyPack0.codL ΣA)⟨ρ⟩] ;
  }.

  Arguments SigRedTmEq0 {_ _ _ _ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack0 Γ A B} {t u} :
    SigRedTmEq0 ΣA t u -> [Γ |- t ↘  SigRedTyPack0.outTy0 ΣA ].
  Proof. intros []; now eapply whred. Defined.

  Definition whredR `{GenericTypingProperties} {Γ A B} {ΣA : SigRedTyPack0 Γ A B} {t u} :
    SigRedTmEq0 ΣA t u -> [Γ |- u ↘  SigRedTyPack0.outTy0 ΣA ].
  Proof. intros []; now eapply whred. Defined.

End SigRedTmEq0.

Export SigRedTmEq0(SigRedTm0,Build_SigRedTm0, SigRedTmEq0,Build_SigRedTmEq0).

(** See [PairLRPair']. *)
Lemma PairLRPair0' `{ta : tag} `{WfContext ta}
  `{WfType ta} `{ConvType ta} `{RedType ta} `{Typing ta} `{ConvTerm ta} `{ConvNeuConv ta}
  {Γ : context} {A B : term} (ΣA : SigRedTyPack0 Γ A B) (g : grade) (A' B' a b : term)
      (eqg : g = SigRedTyPack0.grd ΣA)
      (wtydom : [Γ |- A'])
      (convtydom : [Γ |- SigRedTyPack0.domL ΣA ≅ A'])
      (wtyfst : [Γ |- a : SigRedTyPack0.domL ΣA])
      (wtycod : [Γ |- B'[a..]])
      (convtycod : [Γ |- SigRedTyPack0.codL ΣA ≅ B'[a..]])
  (rsnd : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(ArrRedPack.posRed) ρ h | Δ ||- b⟨ρ⟩ ≅ b⟨ρ⟩ : (SigRedTyPack0.codL ΣA)⟨ρ⟩ ]) :
  isLRPair0 ΣA (tPair g A' B' a b).
Proof. subst; now eapply PairLRPair0. Qed.

Ltac pair_lrpair0 := unshelve eapply PairLRPair0'; try (match goal with |- @eq grade _ _ => reflexivity end).
