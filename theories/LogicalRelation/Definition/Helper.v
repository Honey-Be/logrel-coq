(** * LogRel.LogicalRelation.Definition.Helper: Auxilliary definitions and rebundling of structures from the logical relation *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude Ne Universe Poly Pi Sig Nat Empty Id SigW List Def.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Lemma instKripke `{GenericTypingProperties} {Γ A B l} (wfΓ : [|-Γ])
  (h : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ B⟨ρ⟩]) : [Γ ||-<l> A ≅ B].
Proof.
  specialize (h Γ wk_id wfΓ); now rewrite 2!wk_id_ren_on in h.
Qed.

(** ** Rebundling reducibility of Polynomial *)

(** The definition of reducibility of product types in the logical relation, which separates
the "adequacy" part is not nice to work with. Here we relate it to the more natural one,
which lets us later on define an induction principle that does not show the separation at all. *)

Module PolyRed.

Section PolyRed.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}
    {Γ : context} {l : TypeLevel} {shp shp' pos pos' : term}.

  Record PolyRed@{i j k l} : Type@{l} :=
    {
      shpRed [Δ] (ρ : Δ ≤ Γ) : [ |- Δ ] -> [ LogRel@{i j k l} l | Δ ||- shp⟨ρ⟩ ≅ shp'⟨ρ⟩ ] ;
      posRed [Δ a b] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
          [ (shpRed ρ h) |  Δ ||- a ≅ b : shp⟨ρ⟩] ->
          [ LogRel@{i j k l} l | Δ ||- pos[a .: (ρ >> tRel)] ≅ pos'[b .: (ρ >> tRel)]] ;
    }.

  Definition from@{i j k l} {PA : PolyRedPack@{k} Γ shp shp' pos pos'}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : PolyRed@{i j k l}.
  Proof.
    unshelve econstructor; intros.
    - econstructor; unshelve eapply PolyRedPack.shpAd; cycle 2; tea.
    - econstructor; unshelve eapply PolyRedPack.posAd; cycle 2; tea.
  Defined.

  Definition toPack@{i j k l} (PA : PolyRed@{i j k l}) : PolyRedPack@{k} Γ shp shp' pos pos'.
  Proof.
    unshelve econstructor.
    - now eapply shpRed.
    - intros; now eapply posRed.
  Defined.

  Definition toAd@{i j k l} (PA : PolyRed@{i j k l}) : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) (toPack PA).
  Proof.
    unshelve econstructor; intros.
    - eapply LRAd.adequate; eapply posRed.
    - eapply LRAd.adequate; eapply shpRed.
  Defined.

  Lemma eta@{i j k l} (PA : PolyRed@{i j k l}) : from (toAd PA) = PA.
  Proof. destruct PA; reflexivity. Qed.

  Lemma beta_pack@{i j k l} {PA : PolyRedPack@{k} Γ shp shp' pos pos'}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toPack (from PAad) = PA.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Lemma beta_ad@{i j k l} {PA : PolyRedPack@{k} Γ shp shp' pos pos'}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toAd (from PAad) = PAad.
  Proof. destruct PA, PAad; reflexivity. Qed.

End PolyRed.

Arguments PolyRed : clear implicits.
Arguments PolyRed {_ _ _ _ _ _ _ _ _} _ _ _ _ _.

End PolyRed.

Export PolyRed(PolyRed,Build_PolyRed).
Coercion PolyRed.toPack : PolyRed >-> PolyRedPack.

Module ParamRedTy.
Section ParamRedTy.
  Context {T : grade -> term -> term -> term} `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}
    {Γ : context} {l : TypeLevel} {A B : term}.

  Record ParamRedTy@{i j k l} : Type@{l} :=
    {
      domL : term ;
      domR : term ;
      codL : term ;
      codR : term ;
      grd : grade ;
      redL : ParamRedTyPack.ParamTy (T:=T) Γ A grd domL codL ;
      redR : ParamRedTyPack.ParamTy (T:=T) Γ B grd domR codR ;
      eqdom : [Γ |- domL ≅ domR];
      eq : [Γ |- T grd domL codL ≅ T grd domR codR] ;
      polyRed :> PolyRed@{i j k l} Γ l domL domR codL codR ;
      grdNZ : is0 grd = false
    }.

  Definition from@{i j k l} {PA : ParamRedTyPack@{k} (T:=T) Γ A B}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA) :
    ParamRedTy@{i j k l}.
  Proof.
    exists (ParamRedTyPack.domL PA) (ParamRedTyPack.domR PA)
      (ParamRedTyPack.codL PA) (ParamRedTyPack.codR PA) (ParamRedTyPack.grd PA).
    - eapply ParamRedTyPack.redL.
    - eapply ParamRedTyPack.redR.
    - eapply ParamRedTyPack.eqdom.
    - eapply ParamRedTyPack.eq.
    - now eapply PolyRed.from.
    - eapply ParamRedTyPack.grdNZ.
  Defined.

  Definition toPack@{i j k l} (PA : ParamRedTy@{i j k l}) :
    ParamRedTyPack@{k} (T:=T) Γ A B.
  Proof.
    exists (domL PA) (domR PA) (codL PA) (codR PA) (grd PA).
    - now eapply redL.
    - now eapply redR.
    - apply eqdom.
    - now eapply eq.
    - exact (PolyRed.toPack PA).
    - exact (grdNZ PA).
  Defined.

  Definition toAd@{i j k l} (PA : ParamRedTy@{i j k l}) :
    PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) (toPack PA) :=
    PolyRed.toAd PA.

  Lemma eta@{i j k l} (PA : ParamRedTy@{i j k l}) : from (toAd PA) = PA.
  Proof. destruct PA; reflexivity. Qed.

  Lemma beta_pack@{i j k l} {PA : ParamRedTyPack@{k} (T:=T) Γ A B}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toPack (from PAad) = PA.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Lemma beta_ad@{i j k l} {PA : ParamRedTyPack@{k} (T:=T) Γ A B}
    (PAad : PolyRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toAd (from PAad) = PAad.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Definition outTyL (PA : ParamRedTy)  := ParamRedTyPack.outTy (toPack PA).
  Definition outTyR (PA : ParamRedTy)  := T PA.(grd) PA.(domR) PA.(codR).


End ParamRedTy.

Arguments ParamRedTy : clear implicits.
Arguments ParamRedTy _ {_ _ _ _ _ _ _ _ _}.

End ParamRedTy.

(** ** Rebundling reducibility of product and sigma types *)

Export ParamRedTy(ParamRedTy, Build_ParamRedTy, outTyL, outTyR).
Coercion ParamRedTy.polyRed : ParamRedTy >-> PolyRed.
Coercion ParamRedTy.toPack : ParamRedTy >-> ParamRedTyPack.
Arguments outTyL _ /.
Arguments outTyR _ /.

Section EvenMoreDefs.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Definition PiRedTy@{i j k l} Γ l A B := ParamRedTy@{i j k l} tProd Γ l A B.
  Definition SigRedTy@{i j k l} Γ l A B := ParamRedTy@{i j k l} tSig Γ l A B.
  Definition SigWRedTy@{i j k l} Γ l A B := ParamRedTy@{i j k l} tSigW Γ l A B.

  Definition LRPi'@{i j k l} {l Γ A B} (ΠA : PiRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B ] :=
    LRbuild (LRPi (LogRelRec l) _ (ParamRedTy.toAd ΠA)).

  Definition LRSig' @{i j k l} {l Γ A B} (ΠA : SigRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRSig (LogRelRec l) _ (ParamRedTy.toAd ΠA)).

  Definition LRSigW' @{i j k l} {l Γ A B} (ΠA : SigWRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRSigW (LogRelRec l) _ (ParamRedTy.toAd ΠA)).

End EvenMoreDefs.

Notation "[ Γ ||-Π< l > A ≅ B ]" := (PiRedTy Γ l A B) (at level 0, Γ, l, A, B at level 50).
Notation "[ Γ ||-Σ< l > A ≅ B ]" := (SigRedTy Γ l A B) (at level 0, Γ, l, A, B at level 50).
Notation "[ Γ ||-Π t ≅ u : A | ΠA ]" := (PiRedTmEq (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΠA)).
Notation "[ Γ ||-Σ t ≅ u : A | ΣA ]" := (SigRedTmEq (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΣA)).
Notation "[ Γ ||-Σw< l > A ≅ B ]" := (SigWRedTy Γ l A B) (at level 0, Γ, l, A, B at level 50).

Module PiRedTy.
  Include ParamRedTyPack.

  Section PiRedTy.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : PiRedTy Γ l A B -> [Γ |- A ↘ ] :=
    ParamRedTyPack.whredL0 (T:=tProd) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : PiRedTy Γ l A B -> [Γ |- B ↘ ] :=
    ParamRedTyPack.whredR0 (T:=tProd) ltac:(intros; constructor).
  End PiRedTy.
End PiRedTy.

#[program]
Instance PiRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (PiRedTy Γ l) :=
  {| whredtyL := fun A B RAB => PiRedTy.whredL RAB ;
     whredtyR := fun A B RAB => PiRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

Instance PiRedTmWhRed `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Π<l> A ≅ B])
  : WhRedTm Γ (outTyL ΠA) (PiRedTm ΠA) := fun t Rt => PiRedTmEq.whred Rt.

#[program]
Instance PiRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Π<l> A ≅ B])
  : WhRedTmRel Γ (outTyL ΠA) (PiRedTmEq ΠA) :=
  {| whredtmL := fun t u Rtu => PiRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => PiRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module SigRedTy.
  Include ParamRedTyPack.

  Section SigRedTy.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : SigRedTy Γ l A B -> [Γ |- A ↘ ] :=
    ParamRedTyPack.whredL0 (T:=tSig) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : SigRedTy Γ l A B -> [Γ |- B ↘ ] :=
    ParamRedTyPack.whredR0 (T:=tSig) ltac:(intros; constructor).
  End SigRedTy.
End SigRedTy.

#[program]
Instance SigRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (SigRedTy Γ l) :=
  {| whredtyL := fun A B RAB => SigRedTy.whredL RAB ;
     whredtyR := fun A B RAB => SigRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

Instance SigRedTmWhRed `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Σ<l> A ≅ B])
  : WhRedTm Γ (outTyL ΠA) (SigRedTm ΠA) := fun t Rt => SigRedTmEq.whred Rt.

#[program]
Instance SigRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Σ<l> A ≅ B])
  : WhRedTmRel Γ (outTyL ΠA) (SigRedTmEq ΠA) :=
  {| whredtmL := fun t u Rtu => SigRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => SigRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.


Module SigWRedTy.
  Include ParamRedTyPack.

  Section SigWRedTy.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : SigWRedTy Γ l A B -> [Γ |- A ↘ ] :=
    ParamRedTyPack.whredL0 (T:=tSigW) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : SigWRedTy Γ l A B -> [Γ |- B ↘ ] :=
    ParamRedTyPack.whredR0 (T:=tSigW) ltac:(intros; constructor).
  End SigWRedTy.
End SigWRedTy.

#[program]
Instance SigWRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (SigWRedTy Γ l) :=
  {| whredtyL := fun A B RAB => SigWRedTy.whredL RAB ;
     whredtyR := fun A B RAB => SigWRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance SigWRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σw<l> A ≅ B])
  : WhRedTmRel Γ (outTyL ΣA) (SigWRedTmEq (ParamRedTy.toPack ΣA)) :=
  {| whredtmL := fun t u Rtu => SigWRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => SigWRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module IdRedTy.
Section IdRedTy.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record IdRedTy@{i j k l} {Γ : context} {l} {A B : term}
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
    tyRed : [ LogRel@{i j k l} l | Γ ||- tyL ≅ tyR ] ;
    lhsRed : [ tyRed | Γ ||- lhsL ≅ lhsR : _ ] ;
    rhsRed : [ tyRed | Γ ||- rhsL ≅ rhsR : _ ] ;
    (* Bake in PER property for reducible conversion at ty  to cut dependency cycles *)
    tyPER : PER tyRed.(LRPack.eqTm) ;
  }.



  Definition from@{i j k l} {Γ l A B} {IA : IdRedTyPack@{k} Γ A B} (IAad : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) IA)
    : @IdRedTy@{i j k l} Γ l A B.
  Proof.
    unshelve econstructor; try (exact IA.(IdRedTyPack.redL) + exact IA.(IdRedTyPack.redR)).
    - econstructor; apply IAad.
    - exact IA.(IdRedTyPack.eq).
    - exact IA.(IdRedTyPack.lhsRed).
    - exact IA.(IdRedTyPack.rhsRed).
    - exact IA.(IdRedTyPack.tyPER).
  Defined.

  Definition toPack@{i j k l} {Γ l A B} (IA : @IdRedTy@{i j k l} Γ l A B) : IdRedTyPack@{k} Γ A B.
  Proof.
    unshelve econstructor; try (exact IA.(IdRedTy.redL) + exact IA.(IdRedTy.redR)).
    - apply IA.(tyRed).
    - exact IA.(eq).
    - exact IA.(lhsRed).
    - exact IA.(rhsRed).
    - exact IA.(IdRedTy.tyPER).
  Defined.

  Definition to@{i j k l} {Γ l A B} (IA : @IdRedTy@{i j k l} Γ l A B) : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) (toPack IA).
  Proof.
    econstructor; apply IA.(tyRed).
  Defined.

  Lemma beta_pack@{i j k l} {Γ l A B} {IA : IdRedTyPack@{k} Γ A B} (IAad : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) IA) :
    toPack (from IAad) = IA.
  Proof. reflexivity. Qed.

  Lemma beta_ad@{i j k l} {Γ l A B} {IA : IdRedTyPack@{k} Γ A B} (IAad : IdRedTyAdequate@{k l} (LogRel@{i j k l} l) IA) :
    to (from IAad) = IAad.
  Proof. reflexivity. Qed.

  Lemma eta@{i j k l} {Γ l A B} (IA : @IdRedTy@{i j k l} Γ l A B) : from  (to IA) = IA.
  Proof. reflexivity. Qed.

  Definition IdRedTmEq {Γ l A B} (IA : @IdRedTy Γ l A B) := IdRedTmEq (toPack IA).
  Definition IdPropEq {Γ l A B} (IA : @IdRedTy Γ l A B) := IdPropEq (toPack IA).

  Definition LRId'@{i j k l} {l Γ A B} (IA : @IdRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRId (LogRelRec l) _ (to IA)).
End IdRedTy.

Arguments IdRedTy {_ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {l Γ A B} : IdRedTy Γ l A B -> [Γ |- A ↘ ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR `{GenericTypingProperties} {l Γ A B} : IdRedTy Γ l A B -> [Γ |- B ↘ ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (IA : IdRedTy Γ l A B) := IdRedTyPack.outTy (toPack IA).

End IdRedTy.

Export IdRedTy(IdRedTy, Build_IdRedTy,IdRedTmEq,IdPropEq,LRId').
Arguments IdRedTy.outTy _ /.

Notation "[ Γ ||-Id< l > A ≅ B ]" := (IdRedTy Γ l A B) (at level 0, Γ, l,  A, B at level 50).
Notation "[ Γ ||-Id< l > t : A | RA ]" := (IdRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t t) (at level 0, Γ, l, t, A, RA at level 50).
Notation "[ Γ ||-Id< l > t ≅ u : A | RA ]" := (IdRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t u) (at level 0, Γ, l, t, u, A, RA at level 50).

#[program]
Instance IdRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (IdRedTy Γ l) :=
  {| whredtyL := fun A B RAB => IdRedTy.whredL RAB ;
     whredtyR := fun A B RAB => IdRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance IdRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (IA : [Γ ||-Id<l> A ≅ B])
  : WhRedTmRel Γ (IdRedTy.outTy IA) (IdRedTmEq IA) :=
  {| whredtmL := fun t u Rtu => IdRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => IdRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module ListRedTy.
Section ListRedTy.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record ListRedTy@{i j k l} {Γ : context} {l} {A B : term}
  : Type :=
  {
    parL : term ;
    parR : term ;
    redL : [Γ |- A :⤳*: tList parL] ;
    redR : [Γ |- B :⤳*: tList parR] ;
    eq : [Γ |- tList parL ≅ tList parR] ;
    parRed : [ LogRel@{i j k l} l | Γ ||- parL ≅ parR ] ;
    parPER : PER parRed.(LRPack.eqTm) ;
  }.



  Definition from@{i j k l} {Γ l A B} {LA : ListRedTyPack@{k} Γ A B} (LAad : ListRedTyAdequate@{k l} (LogRel@{i j k l} l) LA)
    : @ListRedTy@{i j k l} Γ l A B.
  Proof.
    unshelve econstructor; try (exact LA.(ListRedTyPack.redL) + exact LA.(ListRedTyPack.redR)).
    - econstructor; apply LAad.
    - exact LA.(ListRedTyPack.eq).
    - exact LA.(ListRedTyPack.parPER).
  Defined.

  Definition toPack@{i j k l} {Γ l A B} (LA : @ListRedTy@{i j k l} Γ l A B) : ListRedTyPack@{k} Γ A B.
  Proof.
    unshelve econstructor; try (exact LA.(ListRedTy.redL) + exact LA.(ListRedTy.redR)).
    - apply LA.(parRed).
    - exact LA.(eq).
    - exact LA.(ListRedTy.parPER).
  Defined.

  Definition to@{i j k l} {Γ l A B} (LA : @ListRedTy@{i j k l} Γ l A B) : ListRedTyAdequate@{k l} (LogRel@{i j k l} l) (toPack LA).
  Proof.
    econstructor; apply LA.(parRed).
  Defined.

  Lemma beta_pack@{i j k l} {Γ l A B} {LA : ListRedTyPack@{k} Γ A B} (LAad : ListRedTyAdequate@{k l} (LogRel@{i j k l} l) LA) :
    toPack (from LAad) = LA.
  Proof. reflexivity. Qed.

  Lemma beta_ad@{i j k l} {Γ l A B} {LA : ListRedTyPack@{k} Γ A B} (LAad : ListRedTyAdequate@{k l} (LogRel@{i j k l} l) LA) :
    to (from LAad) = LAad.
  Proof. reflexivity. Qed.

  Lemma eta@{i j k l} {Γ l A B} (LA : @ListRedTy@{i j k l} Γ l A B) : from  (to LA) = LA.
  Proof. reflexivity. Qed.

  Definition ListRedTmEq {Γ l A B} (LA : @ListRedTy Γ l A B) := ListRedTmEq (toPack LA).
  Definition ListPropEq {Γ l A B} (LA : @ListRedTy Γ l A B) := ListPropEq (toPack LA).

  Definition LRList'@{i j k l} {l Γ A B} (LA : @ListRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRList (LogRelRec l) _ (to LA)).
End ListRedTy.

Arguments ListRedTy {_ _ _ _ _ _ _ _ _}.

  Definition whredL `{GenericTypingProperties} {l Γ A B} : ListRedTy Γ l A B -> [Γ |- A ↘ ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition whredR `{GenericTypingProperties} {l Γ A B} : ListRedTy Γ l A B -> [Γ |- B ↘ ].
  Proof. intros []; econstructor; tea; constructor. Defined.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (LA : ListRedTy Γ l A B) := ListRedTyPack.outTy (toPack LA).

End ListRedTy.

Export ListRedTy(ListRedTy, Build_ListRedTy,ListRedTmEq,ListPropEq,LRList').
Arguments ListRedTy.outTy _ /.

Notation "[ Γ ||-List< l > A ≅ B ]" := (ListRedTy Γ l A B) (at level 0, Γ, l,  A, B at level 50).
Notation "[ Γ ||-List< l > t : A | RA ]" := (ListRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t t) (at level 0, Γ, l, t, A, RA at level 50).
Notation "[ Γ ||-List< l > t ≅ u : A | RA ]" := (ListRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t u) (at level 0, Γ, l, t, u, A, RA at level 50).

#[program]
Instance ListRedTyWhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (ListRedTy Γ l) :=
  {| whredtyL := fun A B RAB => ListRedTy.whredL RAB ;
     whredtyR := fun A B RAB => ListRedTy.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance ListRedTmWhRedRel `{GenericTypingProperties} {Γ l A B} (LA : [Γ ||-List<l> A ≅ B])
  : WhRedTmRel Γ (ListRedTy.outTy LA) (ListRedTmEq LA) :=
  {| whredtmL := fun t u Rtu => ListRedTmEq.whredL Rtu ;
     whredtmR := fun t u Rtu => ListRedTmEq.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance URedTmEqWhRedRel  `{GenericTypingProperties} {Γ l A B} (UA : [Γ ||-U<l> A ≅ B])
  : WhRedTmRel Γ U (URedTmEq (LogRelRec l) Γ _ _ UA) :=
  {| whredtmL := fun t u Rtu => URedTm.whredL Rtu ;
     whredtmR := fun t u Rtu => URedTm.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.












(** ** Stage O: rebundling reducibility of non-dependent polynomials and grade-0 formers *)

Module ArrRed.

Section ArrRed.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}
    {Γ : context} {l : TypeLevel} {shp shp' pos pos' : term}.

  Record ArrRed@{i j k l} : Type@{l} :=
    {
      shpRed [Δ] (ρ : Δ ≤ Γ) : [ |- Δ ] -> [ LogRel@{i j k l} l | Δ ||- shp⟨ρ⟩ ≅ shp'⟨ρ⟩ ] ;
      posRed [Δ] (ρ : Δ ≤ Γ) : [ |- Δ ] -> [ LogRel@{i j k l} l | Δ ||- pos⟨ρ⟩ ≅ pos'⟨ρ⟩ ] ;
    }.

  Definition from@{i j k l} {PA : ArrRedPack@{k} Γ shp shp' pos pos'}
    (PAad : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : ArrRed@{i j k l}.
  Proof.
    unshelve econstructor; intros.
    - econstructor; unshelve eapply ArrRedPack.shpAd; cycle 2; tea.
    - econstructor; unshelve eapply ArrRedPack.posAd; cycle 2; tea.
  Defined.

  Definition toPack@{i j k l} (PA : ArrRed@{i j k l}) : ArrRedPack@{k} Γ shp shp' pos pos'.
  Proof.
    unshelve econstructor.
    - now eapply shpRed.
    - now eapply posRed.
  Defined.

  Definition toAd@{i j k l} (PA : ArrRed@{i j k l}) : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) (toPack PA).
  Proof.
    unshelve econstructor; intros.
    all: eapply LRAd.adequate; first [eapply posRed | eapply shpRed].
  Defined.

  Lemma eta@{i j k l} (PA : ArrRed@{i j k l}) : from (toAd PA) = PA.
  Proof. destruct PA; reflexivity. Qed.

  Lemma beta_pack@{i j k l} {PA : ArrRedPack@{k} Γ shp shp' pos pos'}
    (PAad : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toPack (from PAad) = PA.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Lemma beta_ad@{i j k l} {PA : ArrRedPack@{k} Γ shp shp' pos pos'}
    (PAad : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toAd (from PAad) = PAad.
  Proof. destruct PA, PAad; reflexivity. Qed.

End ArrRed.

Arguments ArrRed : clear implicits.
Arguments ArrRed {_ _ _ _ _ _ _ _ _} _ _ _ _ _.

End ArrRed.

Export ArrRed(ArrRed,Build_ArrRed).
Coercion ArrRed.toPack : ArrRed >-> ArrRedPack.

Module ParamRedTy0.
Section ParamRedTy0.
  Context {T : grade -> term -> term -> term} `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}
    {Γ : context} {l : TypeLevel} {A B : term}.

  Record ParamRedTy0@{i j k l} : Type@{l} :=
    {
      domL : term ;
      domR : term ;
      codL : term ;
      codR : term ;
      grd : grade ;
      redL : ParamRedTyPack0.ParamTy0 (T:=T) Γ A grd domL codL ;
      redR : ParamRedTyPack0.ParamTy0 (T:=T) Γ B grd domR codR ;
      eqdom : [Γ |- domL ≅ domR];
      eq : [Γ |- T grd domL codL⟨↑⟩ ≅ T grd domR codR⟨↑⟩] ;
      arrRed :> ArrRed@{i j k l} Γ l domL domR codL codR ;
      grdZ : is0 grd = true
    }.

  Definition from@{i j k l} {PA : ParamRedTyPack0@{k} (T:=T) Γ A B}
    (PAad : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) PA) :
    ParamRedTy0@{i j k l}.
  Proof.
    exists (ParamRedTyPack0.domL PA) (ParamRedTyPack0.domR PA)
      (ParamRedTyPack0.codL PA) (ParamRedTyPack0.codR PA) (ParamRedTyPack0.grd PA).
    - eapply ParamRedTyPack0.redL.
    - eapply ParamRedTyPack0.redR.
    - eapply ParamRedTyPack0.eqdom.
    - eapply ParamRedTyPack0.eq.
    - now eapply ArrRed.from.
    - eapply ParamRedTyPack0.grdZ.
  Defined.

  Definition toPack@{i j k l} (PA : ParamRedTy0@{i j k l}) :
    ParamRedTyPack0@{k} (T:=T) Γ A B.
  Proof.
    exists (domL PA) (domR PA) (codL PA) (codR PA) (grd PA).
    - now eapply redL.
    - now eapply redR.
    - apply eqdom.
    - now eapply eq.
    - exact (ArrRed.toPack PA).
    - exact (grdZ PA).
  Defined.

  Definition toAd@{i j k l} (PA : ParamRedTy0@{i j k l}) :
    ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) (toPack PA) :=
    ArrRed.toAd PA.

  Lemma eta@{i j k l} (PA : ParamRedTy0@{i j k l}) : from (toAd PA) = PA.
  Proof. destruct PA; reflexivity. Qed.

  Lemma beta_pack@{i j k l} {PA : ParamRedTyPack0@{k} (T:=T) Γ A B}
    (PAad : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toPack (from PAad) = PA.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Lemma beta_ad@{i j k l} {PA : ParamRedTyPack0@{k} (T:=T) Γ A B}
    (PAad : ArrRedPackAdequate@{k l} (LogRel@{i j k l} l) PA)
    : toAd (from PAad) = PAad.
  Proof. destruct PA, PAad; reflexivity. Qed.

  Definition outTyL0 (PA : ParamRedTy0)  := ParamRedTyPack0.outTy0 (toPack PA).
  Definition outTyR0 (PA : ParamRedTy0)  := T PA.(grd) PA.(domR) PA.(codR)⟨↑⟩.

End ParamRedTy0.

Arguments ParamRedTy0 : clear implicits.
Arguments ParamRedTy0 _ {_ _ _ _ _ _ _ _ _}.

End ParamRedTy0.

Export ParamRedTy0(ParamRedTy0, Build_ParamRedTy0, outTyL0, outTyR0).
Coercion ParamRedTy0.arrRed : ParamRedTy0 >-> ArrRed.
Coercion ParamRedTy0.toPack : ParamRedTy0 >-> ParamRedTyPack0.
Arguments outTyL0 _ /.
Arguments outTyR0 _ /.

Section EvenMoreDefs0.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Definition PiRedTy0@{i j k l} Γ l A B := ParamRedTy0@{i j k l} tProd Γ l A B.
  Definition SigRedTy0@{i j k l} Γ l A B := ParamRedTy0@{i j k l} tSig Γ l A B.
  Definition SigWRedTy0@{i j k l} Γ l A B := ParamRedTy0@{i j k l} tSigW Γ l A B.

  Definition LRPi0'@{i j k l} {l Γ A B} (ΠA : PiRedTy0@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B ] :=
    LRbuild (LRPi0 (LogRelRec l) _ (ParamRedTy0.toAd ΠA)).

  Definition LRSig0'@{i j k l} {l Γ A B} (ΣA : SigRedTy0@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRSig0 (LogRelRec l) _ (ParamRedTy0.toAd ΣA)).

  Definition LRSigW0'@{i j k l} {l Γ A B} (ΣA : SigWRedTy0@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRSigW0 (LogRelRec l) _ (ParamRedTy0.toAd ΣA)).

End EvenMoreDefs0.

Notation "[ Γ ||-Π0< l > A ≅ B ]" := (PiRedTy0 Γ l A B) (at level 0, Γ, l, A, B at level 50).
Notation "[ Γ ||-Σ0< l > A ≅ B ]" := (SigRedTy0 Γ l A B) (at level 0, Γ, l, A, B at level 50).
Notation "[ Γ ||-Σw0< l > A ≅ B ]" := (SigWRedTy0 Γ l A B) (at level 0, Γ, l, A, B at level 50).

Module PiRedTy0.
  Include ParamRedTyPack0.

  Section PiRedTy0.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : PiRedTy0 Γ l A B -> [Γ |- A ↘ ] :=
    ParamRedTyPack0.whredL0 (T:=tProd) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : PiRedTy0 Γ l A B -> [Γ |- B ↘ ] :=
    ParamRedTyPack0.whredR0 (T:=tProd) ltac:(intros; constructor).
  End PiRedTy0.
End PiRedTy0.

#[program]
Instance PiRedTy0WhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (PiRedTy0 Γ l) :=
  {| whredtyL := fun A B RAB => PiRedTy0.whredL RAB ;
     whredtyR := fun A B RAB => PiRedTy0.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

Instance PiRedTm0WhRed `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Π0<l> A ≅ B])
  : WhRedTm Γ (outTyL0 ΠA) (PiRedTm0 ΠA) := fun t Rt => PiRedTmEq0.whred Rt.

#[program]
Instance PiRedTmEq0WhRedRel `{GenericTypingProperties} {Γ l A B} (ΠA : [Γ ||-Π0<l> A ≅ B])
  : WhRedTmRel Γ (outTyL0 ΠA) (PiRedTmEq0 ΠA) :=
  {| whredtmL := fun t u Rtu => PiRedTmEq0.whredL Rtu ;
     whredtmR := fun t u Rtu => PiRedTmEq0.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module SigRedTy0.
  Include ParamRedTyPack0.

  Section SigRedTy0.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : SigRedTy0 Γ l A B -> [Γ |- A ↘ ] :=
    ParamRedTyPack0.whredL0 (T:=tSig) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : SigRedTy0 Γ l A B -> [Γ |- B ↘ ] :=
    ParamRedTyPack0.whredR0 (T:=tSig) ltac:(intros; constructor).
  End SigRedTy0.
End SigRedTy0.

#[program]
Instance SigRedTy0WhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (SigRedTy0 Γ l) :=
  {| whredtyL := fun A B RAB => SigRedTy0.whredL RAB ;
     whredtyR := fun A B RAB => SigRedTy0.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

Instance SigRedTm0WhRed `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σ0<l> A ≅ B])
  : WhRedTm Γ (outTyL0 ΣA) (SigRedTm0 ΣA) := fun t Rt => SigRedTmEq0.whred Rt.

#[program]
Instance SigRedTmEq0WhRedRel `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σ0<l> A ≅ B])
  : WhRedTmRel Γ (outTyL0 ΣA) (SigRedTmEq0 ΣA) :=
  {| whredtmL := fun t u Rtu => SigRedTmEq0.whredL Rtu ;
     whredtmR := fun t u Rtu => SigRedTmEq0.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.

Module SigWRedTy0.
  Include ParamRedTyPack0.

  Section SigWRedTy0.
  Context `{GenericTypingProperties}.
  Definition whredL  {l Γ A B} : SigWRedTy0 Γ l A B -> [Γ |- A ↘ ] :=
    ParamRedTyPack0.whredL0 (T:=tSigW) ltac:(intros; constructor).
  Definition whredR  {l Γ A B} : SigWRedTy0 Γ l A B -> [Γ |- B ↘ ] :=
    ParamRedTyPack0.whredR0 (T:=tSigW) ltac:(intros; constructor).
  End SigWRedTy0.
End SigWRedTy0.

#[program]
Instance SigWRedTy0WhRed `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (SigWRedTy0 Γ l) :=
  {| whredtyL := fun A B RAB => SigWRedTy0.whredL RAB ;
     whredtyR := fun A B RAB => SigWRedTy0.whredR RAB ; |}.
Next Obligation. now destruct h. Qed.

#[program]
Instance SigWRedTmEq0WhRedRel `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σw0<l> A ≅ B])
  : WhRedTmRel Γ (outTyL0 ΣA) (SigWRedTmEq0 (ParamRedTy0.toPack ΣA)) :=
  {| whredtmL := fun t u Rtu => SigWRedTmEq0.whredL Rtu ;
     whredtmR := fun t u Rtu => SigWRedTmEq0.whredR Rtu ; |}.
Next Obligation. now destruct h. Qed.
