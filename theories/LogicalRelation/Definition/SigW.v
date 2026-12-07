(** * LogRel.LogicalRelation.Definition.SigW : Definition of the logical relation for weak dependent sums *)
(** Graded fork, stage R2.  Weak Σ has no η rule: its eliminator [prodrec] computes only on pairs, so the
    term relation is that of a positive type, like [Id]: a reducible term reduces to a pair whose components
    are reducible, or to a neutral.  The type relation is the one of [Σ] (a polynomial). *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Poly Ne.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Reducibility of weak dependent sum types *)

Definition SigWRedTyPack `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta} :=
  ParamRedTyPack (T:=tSigW).

Definition SigWRedTyAdequate@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (R : RedRel@{i j}) (ΣA : SigWRedTyPack@{i} Γ A B)
  : Type@{j} := PolyRedPackAdequate R ΣA.

Module SigWRedTmEq.
Section SigWRedTmEq.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {A B : term} {ΣA : SigWRedTyPack Γ A B}.

  (** Two pairs are related when their components are; each pair is well typed at its own annotations,
      which are convertible to the type.  Like the components of a pair in [isLRPair], the components
      are reducible in every weakening. *)
  Inductive SigWPropEq : term -> term -> Type :=
  | pairWReq {A A' B B' a a' b b'} :
    [Γ |- A] ->
    [Γ,, A |- B] ->
    [Γ |- a : A] ->
    [Γ |- b : B[a..]] ->
    [Γ |- A'] ->
    [Γ,, A' |- B'] ->
    [Γ |- a' : A'] ->
    [Γ |- b' : B'[a'..]] ->
    [Γ |- ParamRedTyPack.outTy ΣA ≅ tSigW (ParamRedTyPack.grd ΣA) A B] ->
    [Γ |- ParamRedTyPack.outTy ΣA ≅ tSigW (ParamRedTyPack.grd ΣA) A' B'] ->
    forall (rfst : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.shpRed) ρ h | Δ ||- a⟨ρ⟩ ≅ a'⟨ρ⟩ : (ParamRedTyPack.domL ΣA)⟨ρ⟩]),
    (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.posRed) ρ h (rfst ρ h) | Δ ||- b⟨ρ⟩ ≅ b'⟨ρ⟩ :
        (ParamRedTyPack.codL ΣA)[a⟨ρ⟩ .: (ρ >> tRel)] ]) ->
    SigWPropEq (tPairW (ParamRedTyPack.grd ΣA) A B a b) (tPairW (ParamRedTyPack.grd ΣA) A' B' a' b')
  | neReq {ne ne'} : [Γ ||-NeNf ne ≅ ne' : ParamRedTyPack.outTy ΣA] -> SigWPropEq ne ne'.

  Record SigWRedTmEq {t u : term} : Type :=
    Build_SigWRedTmEq {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : ParamRedTyPack.outTy ΣA ] ;
      redR : [Γ |- u :⤳*: nfR : ParamRedTyPack.outTy ΣA ] ;
      eq : [Γ |- nfL ≅ nfR : ParamRedTyPack.outTy ΣA] ;
      prop : SigWPropEq nfL nfR ;
  }.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma SigWPropEq_isPairW {t t'} : SigWPropEq t t' -> isPairW t × isPairW t'.
    Proof.
      intros [|?? []]; split; constructor.
      all: eapply convneu_whne; eassumption + now symmetry.
    Defined.

    Definition whnfL {t u} : SigWPropEq t u -> whnf t.
    Proof. intros []%SigWPropEq_isPairW ; now eapply isPairW_whnf. Qed.

    Definition whnfR {t u} : SigWPropEq t u -> whnf u.
    Proof. intros []%SigWPropEq_isPairW ; now eapply isPairW_whnf. Qed.

    Definition whredL {t u} : @SigWRedTmEq t u -> [Γ |- t ↘ ParamRedTyPack.outTy ΣA].
    Proof. intros []; econstructor; tea; now eapply whnfL. Defined.

    Definition whredR {t u} : @SigWRedTmEq t u -> [Γ |- u ↘ ParamRedTyPack.outTy ΣA].
    Proof. intros []; econstructor; tea; now eapply whnfR. Defined.
  End Def.

End SigWRedTmEq.
Arguments SigWRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments SigWPropEq {_ _ _ _ _ _ _ _ _ _}.
End SigWRedTmEq.

Export SigWRedTmEq(SigWRedTmEq,Build_SigWRedTmEq, SigWPropEq, SigWPropEq_isPairW).

(** [eapply] does not infer the pack of [pairWReq] from the goal; give it explicitly. *)
Ltac pairw_req := match goal with |- SigWPropEq ?P _ _ => unshelve eapply (SigWRedTmEq.pairWReq (ΣA := P)) end.

(** ** Stage O: reducibility of grade-0 weak dependent sums *)

(** At grade 0 the codomain is formed in [Γ].  Two pairs are related when their second
    components are; each first component is reducible on its own (unary, in every
    weakening), but the two first components are never related.  The unary reducibility is
    what [prodrec] at grade 0 needs to instantiate the validity of its branch.  The pairs'
    annotations are in the grade-0 shape [B⟨↑⟩] with [B] formed in [Γ]: this is what the
    grade-0 [prodrec] β-rule ([redtm_prodRecBeta0]) asks for, and every typable grade-0 weak
    pair has it ([pairW0_gen]). *)

Definition SigWRedTyPack0 `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta} :=
  ParamRedTyPack0 (T:=tSigW).

Definition SigWRedTyAdequate0@{i j} `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (R : RedRel@{i j}) (ΣA : SigWRedTyPack0@{i} Γ A B)
  : Type@{j} := ArrRedPackAdequate R ΣA.

Module SigWRedTmEq0.
Section SigWRedTmEq0.
  Context `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta}
    `{RedType ta} `{Typing ta} `{ConvNeuConv ta} `{ConvTerm ta}
    `{RedTerm ta} {Γ : context} {A B : term} {ΣA : SigWRedTyPack0 Γ A B}.

  Inductive SigWPropEq0 : term -> term -> Type :=
  | pairWReq0 {A A' B B' a a' b b'} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- a : A] ->
    [Γ |- b : B] ->
    [Γ |- A'] ->
    [Γ |- B'] ->
    [Γ |- a' : A'] ->
    [Γ |- b' : B'] ->
    [Γ |- ParamRedTyPack0.outTy0 ΣA ≅ tSigW (ParamRedTyPack0.grd ΣA) A B⟨↑⟩] ->
    [Γ |- ParamRedTyPack0.outTy0 ΣA ≅ tSigW (ParamRedTyPack0.grd ΣA) A' B'⟨↑⟩] ->
    (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(ArrRedPack.shpRed) ρ h | Δ ||- a⟨ρ⟩ ≅ a⟨ρ⟩ : (ParamRedTyPack0.domL ΣA)⟨ρ⟩]) ->
    (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(ArrRedPack.shpRed) ρ h | Δ ||- a'⟨ρ⟩ ≅ a'⟨ρ⟩ : (ParamRedTyPack0.domL ΣA)⟨ρ⟩]) ->
    (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(ArrRedPack.posRed) ρ h | Δ ||- b⟨ρ⟩ ≅ b'⟨ρ⟩ : (ParamRedTyPack0.codL ΣA)⟨ρ⟩ ]) ->
    SigWPropEq0 (tPairW (ParamRedTyPack0.grd ΣA) A B⟨↑⟩ a b) (tPairW (ParamRedTyPack0.grd ΣA) A' B'⟨↑⟩ a' b')
  | neReq0 {ne ne'} : [Γ ||-NeNf ne ≅ ne' : ParamRedTyPack0.outTy0 ΣA] -> SigWPropEq0 ne ne'.

  Record SigWRedTmEq0 {t u : term} : Type :=
    Build_SigWRedTmEq0 {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : ParamRedTyPack0.outTy0 ΣA ] ;
      redR : [Γ |- u :⤳*: nfR : ParamRedTyPack0.outTy0 ΣA ] ;
      eq : [Γ |- nfL ≅ nfR : ParamRedTyPack0.outTy0 ΣA] ;
      prop : SigWPropEq0 nfL nfR ;
  }.

  Section Def.
    Context `{!GenericTypingProperties _ _ _ _ _ _ _ _ _}.

    Lemma SigWPropEq0_isPairW {t t'} : SigWPropEq0 t t' -> isPairW t × isPairW t'.
    Proof.
      intros [|?? []]; split; constructor.
      all: eapply convneu_whne; eassumption + now symmetry.
    Defined.

    Definition whnfL {t u} : SigWPropEq0 t u -> whnf t.
    Proof. intros []%SigWPropEq0_isPairW ; now eapply isPairW_whnf. Qed.

    Definition whnfR {t u} : SigWPropEq0 t u -> whnf u.
    Proof. intros []%SigWPropEq0_isPairW ; now eapply isPairW_whnf. Qed.

    Definition whredL {t u} : @SigWRedTmEq0 t u -> [Γ |- t ↘ ParamRedTyPack0.outTy0 ΣA].
    Proof. intros []; econstructor; tea; now eapply whnfL. Defined.

    Definition whredR {t u} : @SigWRedTmEq0 t u -> [Γ |- u ↘ ParamRedTyPack0.outTy0 ΣA].
    Proof. intros []; econstructor; tea; now eapply whnfR. Defined.
  End Def.

End SigWRedTmEq0.
Arguments SigWRedTmEq0 {_ _ _ _ _ _ _ _ _ _ _ _}.
Arguments SigWPropEq0 {_ _ _ _ _ _ _ _ _ _}.
End SigWRedTmEq0.

Export SigWRedTmEq0(SigWRedTmEq0,Build_SigWRedTmEq0, SigWPropEq0, SigWPropEq0_isPairW).

(** [eapply] does not infer the pack of [pairWReq0] from the goal; give it explicitly. *)
Ltac pairw_req0 := match goal with |- SigWPropEq0 ?P _ _ => unshelve eapply (SigWRedTmEq0.pairWReq0 (ΣA := P)) end.
