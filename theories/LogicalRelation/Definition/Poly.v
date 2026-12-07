(** * LogRel.LogicalRelation.Definition.Poly : Definition of the logical relation for polynomial *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping.
From LogRel.LogicalRelation.Definition Require Import Prelude.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of a polynomial A,, B  *)

Module PolyRedPack.

  (* A polynomial is a pair (shp, pos) of a type of shapes [Γ |- shp] and
    a dependent type of positions [Γ |- pos] *)
  (* This should be used as a common entry for Π, Σ, W and M types *)

  Record PolyRedPack@{i} `{ta : tag}
    `{WfContext ta} `{WfType ta} `{ConvType ta}
    {Γ : context} {shp shp' pos pos' : term}
  : Type (* @ max(Set, i+1) *) := {
    shpRed {Δ} (ρ : Δ ≤ Γ) : [ |- Δ ] -> LRPack@{i} Δ shp⟨ρ⟩ shp'⟨ρ⟩ ;
    posRed {Δ} {a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
        [ (shpRed ρ h) |  Δ ||- a ≅ b : shp⟨ρ⟩ ≅ shp'⟨ρ⟩] ->
        LRPack@{i} Δ (pos[a .: (ρ >> tRel)]) (pos'[b .: (ρ >> tRel)]);
  }.

  Arguments PolyRedPack {_ _ _ _}.

  (** We separate the recursive "data", ie the fact that we have reducibility data (an LRPack)
  for the domain and codomain, and the fact that these are in the graph of the logical relation.
  This is crucial for Coq to accept the definition, because it makes the nesting simple enough
  to be accepted. We later on show an induction principle that does not have this separation to
  make reasoning easier. *)
  Record PolyRedPackAdequate@{i j} `{ta : tag}
    `{WfContext ta} `{WfType ta} `{ConvType ta} {shp shp' pos pos' : term}
    {Γ : context} {R : RedRel@{i j}}  {PA : PolyRedPack@{i} Γ shp shp' pos pos'}
  : Type@{j} := {
    shpAd {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) : LRPackAdequate@{i j} R (PA.(shpRed) ρ h);
    posAd {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) (ha : [ PA.(shpRed) ρ h | Δ ||- a ≅ b : shp⟨ρ⟩ ])
      : LRPackAdequate@{i j} R (PA.(posRed) ρ h ha);
  }.

  Arguments PolyRedPackAdequate {_ _ _ _ _ _ _ _ _}.

End PolyRedPack.

Export PolyRedPack(PolyRedPack, Build_PolyRedPack, PolyRedPackAdequate, Build_PolyRedPackAdequate).


Module ParamRedTyPack.

  Record ParamTy {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A : term} {g : grade} {dom cod : term} := {
      red : [Γ |- A :⤳*: T g dom cod];
      domTy : [Γ |- dom] ;
      codTy : [Γ,, dom |- cod] ;
  }.

  Arguments ParamTy {_ _ _ _ _ _}.

  Definition whred {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A : term} {g : grade} {dom cod : term} :
    (forall g a b, isType (T g a b)) ->
    ParamTy (T:=T) Γ A g dom cod -> [Γ |- A ↘ ].
  Proof. intros h []; econstructor; tea; apply h. Defined.

  Record ParamRedTyPack {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term}
  : Type := {
    domL : term ;
    domR : term ;
    codL : term ;
    codR : term ;
    grd : grade ;
    redL : ParamTy (T:=T) Γ A grd domL codL ;
    redR : ParamTy (T:=T) Γ B grd domR codR ;
    eqdom : [Γ |- domL ≅ domR];
    eq : [Γ |- T grd domL codL ≅ T grd domR codR];

    polyRed : PolyRedPack Γ domL domR codL codR ;
    (** Stage O: the dependent formers are those of nonzero grade; the grade-0 formers
        (non-dependent codomain) are [ParamRedTyPack0] below.  Without this field two
        reducibility proofs of one grade-0 type could carry different term relations. *)
    grdNZ : is0 grd = false ;
  }.


  Arguments ParamRedTyPack {_ _ _ _ _ _}.

  Definition outTy {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (PA : ParamRedTyPack (T:=T) Γ A B) :=
    T PA.(grd) PA.(domL) PA.(codL).

  Arguments outTy {_ _ _ _ _ _ _ _ _} _ /.

  Definition whredL0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} :
    (forall g a b, isType (T g a b)) ->
    ParamRedTyPack (T:=T) Γ A B -> [Γ |- A ↘ ].
  Proof. intros h []; now eapply whred. Defined.

  Definition whredR0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} :
    (forall g a b, isType (T g a b)) ->
    ParamRedTyPack (T:=T) Γ A B -> [Γ |- B ↘ ].
  Proof. intros h []; now eapply whred. Defined.

End ParamRedTyPack.

Export ParamRedTyPack(ParamRedTyPack, Build_ParamRedTyPack, outTy).
Coercion ParamRedTyPack.polyRed : ParamRedTyPack >-> PolyRedPack.


(** ** Stage O: reducibility of a non-dependent (grade-0) polynomial *)

(** At grade 0 the codomain of Π/Σ/Σʷ does not depend on the bound variable, so its
    reducibility is required in every weakening of [Γ] without an argument.  Reusing the
    dependent [PolyRedPack] would be unprovable: in [Γ = (p : Σ0 Empty ℕ)], [snd0 p : ℕ] is
    well typed but nothing reducible inhabits [Empty]. *)

Module ArrRedPack.

  Record ArrRedPack@{i} `{ta : tag}
    `{WfContext ta} `{WfType ta} `{ConvType ta}
    {Γ : context} {shp shp' pos pos' : term}
  : Type (* @ max(Set, i+1) *) := {
    shpRed {Δ} (ρ : Δ ≤ Γ) : [ |- Δ ] -> LRPack@{i} Δ shp⟨ρ⟩ shp'⟨ρ⟩ ;
    posRed {Δ} (ρ : Δ ≤ Γ) : [ |- Δ ] -> LRPack@{i} Δ pos⟨ρ⟩ pos'⟨ρ⟩ ;
  }.

  Arguments ArrRedPack {_ _ _ _}.

  Record ArrRedPackAdequate@{i j} `{ta : tag}
    `{WfContext ta} `{WfType ta} `{ConvType ta} {shp shp' pos pos' : term}
    {Γ : context} {R : RedRel@{i j}}  {PA : ArrRedPack@{i} Γ shp shp' pos pos'}
  : Type@{j} := {
    shpAd {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) : LRPackAdequate@{i j} R (PA.(shpRed) ρ h);
    posAd {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) : LRPackAdequate@{i j} R (PA.(posRed) ρ h);
  }.

  Arguments ArrRedPackAdequate {_ _ _ _ _ _ _ _ _}.

End ArrRedPack.

Export ArrRedPack(ArrRedPack, Build_ArrRedPack, ArrRedPackAdequate, Build_ArrRedPackAdequate).

Module ParamRedTyPack0.

  (** The weak-head normal form is [T g dom cod⟨↑⟩], with [cod] formed in [Γ]; for Π this
      is [arr g dom cod]. *)
  Record ParamTy0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A : term} {g : grade} {dom cod : term} := {
      red : [Γ |- A :⤳*: T g dom cod⟨↑⟩];
      domTy : [Γ |- dom] ;
      codTy : [Γ |- cod] ;
  }.

  Arguments ParamTy0 {_ _ _ _ _ _}.

  Definition whred {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A : term} {g : grade} {dom cod : term} :
    (forall g a b, isType (T g a b)) ->
    ParamTy0 (T:=T) Γ A g dom cod -> [Γ |- A ↘ ].
  Proof. intros h []; econstructor; tea; apply h. Defined.

  Record ParamRedTyPack0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term}
  : Type := {
    domL : term ;
    domR : term ;
    codL : term ;
    codR : term ;
    grd : grade ;
    redL : ParamTy0 (T:=T) Γ A grd domL codL ;
    redR : ParamTy0 (T:=T) Γ B grd domR codR ;
    eqdom : [Γ |- domL ≅ domR];
    eq : [Γ |- T grd domL codL⟨↑⟩ ≅ T grd domR codR⟨↑⟩];

    arrRed : ArrRedPack Γ domL domR codL codR ;
    grdZ : is0 grd = true ;
  }.

  Arguments ParamRedTyPack0 {_ _ _ _ _ _}.

  Definition outTy0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta}
    `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} (PA : ParamRedTyPack0 (T:=T) Γ A B) :=
    T PA.(grd) PA.(domL) PA.(codL)⟨↑⟩.

  Arguments outTy0 {_ _ _ _ _ _ _ _ _} _ /.

  Definition whredL0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} :
    (forall g a b, isType (T g a b)) ->
    ParamRedTyPack0 (T:=T) Γ A B -> [Γ |- A ↘ ].
  Proof. intros h []; now eapply whred. Defined.

  Definition whredR0 {T : grade -> term -> term -> term}
    `{ta : tag} `{WfContext ta} `{WfType ta} `{ConvType ta} `{RedType ta}
    {Γ : context} {A B : term} :
    (forall g a b, isType (T g a b)) ->
    ParamRedTyPack0 (T:=T) Γ A B -> [Γ |- B ↘ ].
  Proof. intros h []; now eapply whred. Defined.

End ParamRedTyPack0.

Export ParamRedTyPack0(ParamRedTyPack0, Build_ParamRedTyPack0, outTy0).
Coercion ParamRedTyPack0.arrRed : ParamRedTyPack0 >-> ArrRedPack.
