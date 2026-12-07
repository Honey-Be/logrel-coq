From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Irrelevance Escape Weakening Neutral Transitivity Reduction.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Ltac redSubst t :=
  repeat lazymatch goal with
  | [H : [_ |- ?X :⤳*: ?Y] |- _] =>
    try (unify t X;
      assert (eeqsubst : X = Y) by (eapply redtywf_whnf ; gen_typing);
      try (injection eeqsubst; intros); subst); block H
  end; unblock.

Section Normalization.
Context `{GenericTypingProperties}.

Program Definition normRedNe0 {Γ A B} (h : [Γ ||-ne A ≅ B]) (wh : whne A) :
  [Γ ||-ne A ≅ B] :=
  {| neRedTy.tyL := A ; neRedTy.tyR := h.(neRedTy.tyR)|}.
Next Obligation.
  pose proof (LRne_ zero h); escape; now eapply redtywf_refl.
Qed.
Next Obligation. now destruct h. Qed.
Next Obligation. destruct h; cbn; now redSubst A. Qed.


Program Definition normRedΠl {Γ gr F G B l} (h : [Γ ||-Π<l> tProd gr F G ≅ B])
  : [Γ ||-Π<l> tProd gr F G ≅ B] :=
  {| ParamRedTy.grd := gr ;
     ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? [] ?]; tea; cbn; redSubst (tProd gr F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΠr {Γ gr A F G l} (h : [Γ ||-Π<l> A ≅ tProd gr F G ])
  : [Γ ||-Π<l> A ≅ tProd gr F G] :=
  {| ParamRedTy.grd := gr ;
     ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? ? []]; tea; cbn; redSubst (tProd gr F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣl {Γ gr F G B l} (h : [Γ ||-Σ<l> tSig gr F G ≅ B])
  : [Γ ||-Σ<l> tSig gr F G ≅ B] :=
  {| ParamRedTy.grd := gr ;
     ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? [] ?]; tea; cbn; redSubst (tSig gr F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣr {Γ gr F G B l} (h : [Γ ||-Σ<l> B ≅ tSig gr F G])
  : [Γ ||-Σ<l> B ≅ tSig gr F G ] :=
  {| ParamRedTy.grd := gr ;
     ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? ? []]; tea; cbn; redSubst (tSig gr F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).


(** Stage O: [normRedΠ], [normRedΣ] and [normRedΣw] take [is0 gr = false], like
    [invLRΠ]: at grade 0 their conclusion (an old-former reducibility, whose [grdNZ] field
    says [is0 gr = false]) is empty while the hypothesis holds (by [LRPi0] etc.).  The
    grade-0 versions are [normRedΠ0] etc. below. *)
Definition normRedΠ {Γ gr F F' G G' l} (e : is0 gr = false) (h : [Γ ||-<l> tProd gr F G ≅ tProd gr F' G']) : [Γ ||-Π<l> tProd gr F G ≅ tProd gr F' G'] :=
  normRedΠr (normRedΠl (invLRΠ e h)).

Definition normRedΣ {Γ gr F F' G G' l} (e : is0 gr = false) (h : [Γ ||-<l> tSig gr F G ≅ tSig gr F' G']) : [Γ ||-Σ<l> tSig gr F G ≅ tSig gr F' G'] :=
  normRedΣr (normRedΣl (invLRΣ e h)).

Program Definition normRedΣwl {Γ gr F G B l} (h : [Γ ||-Σw<l> tSigW gr F G ≅ B])
  : [Γ ||-Σw<l> tSigW gr F G ≅ B] :=
  {| ParamRedTy.grd := gr ;
     ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? [] ?]; tea; cbn; redSubst (tSigW gr F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣwr {Γ gr F G B l} (h : [Γ ||-Σw<l> B ≅ tSigW gr F G])
  : [Γ ||-Σw<l> B ≅ tSigW gr F G ] :=
  {| ParamRedTy.grd := gr ;
     ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? ? []]; tea; cbn; redSubst (tSigW gr F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Definition normRedΣw {Γ gr F F' G G' l} (e : is0 gr = false) (h : [Γ ||-<l> tSigW gr F G ≅ tSigW gr F' G']) : [Γ ||-Σw<l> tSigW gr F G ≅ tSigW gr F' G'] :=
  normRedΣwr (normRedΣwl (invLRΣw e h)).

(** ** Stage O: the grade-0 formers.  The codomain [G] is formed in [Γ] and the whnf is
    [T gr F G⟨↑⟩]; [shift_inj] recovers [G] from the shifted codomain. *)

Ltac redSubst0 t :=
  repeat lazymatch goal with
  | [H : [_ |- ?X :⤳*: ?Y] |- _] =>
    try (unify t X;
      assert (eeqsubst : X = Y) by (eapply redtywf_whnf ; gen_typing);
      try (injection eeqsubst; intros;
        repeat match goal with [e : ?a⟨↑⟩ = ?b⟨↑⟩ |- _] => apply shift_inj in e end);
      subst); block H
  end; unblock.

Program Definition normRedΠ0l {Γ gr F G B l} (h : [Γ ||-Π0<l> tProd gr F G⟨↑⟩ ≅ B])
  : [Γ ||-Π0<l> tProd gr F G⟨↑⟩ ≅ B] :=
  {| ParamRedTy0.grd := gr ;
     ParamRedTy0.domL := F ;
     ParamRedTy0.codL := G ;
     ParamRedTy0.domR := h.(ParamRedTy0.domR) ;
     ParamRedTy0.codR := h.(ParamRedTy0.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? [] ?]; tea; cbn; redSubst0 (tProd gr F G⟨↑⟩); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΠ0r {Γ gr A F G l} (h : [Γ ||-Π0<l> A ≅ tProd gr F G⟨↑⟩])
  : [Γ ||-Π0<l> A ≅ tProd gr F G⟨↑⟩] :=
  {| ParamRedTy0.grd := gr ;
     ParamRedTy0.domR := F ;
     ParamRedTy0.codR := G ;
     ParamRedTy0.domL := h.(ParamRedTy0.domL) ;
     ParamRedTy0.codL := h.(ParamRedTy0.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? ? []]; tea; cbn; redSubst0 (tProd gr F G⟨↑⟩); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣ0l {Γ gr F G B l} (h : [Γ ||-Σ0<l> tSig gr F G⟨↑⟩ ≅ B])
  : [Γ ||-Σ0<l> tSig gr F G⟨↑⟩ ≅ B] :=
  {| ParamRedTy0.grd := gr ;
     ParamRedTy0.domL := F ;
     ParamRedTy0.codL := G ;
     ParamRedTy0.domR := h.(ParamRedTy0.domR) ;
     ParamRedTy0.codR := h.(ParamRedTy0.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? [] ?]; tea; cbn; redSubst0 (tSig gr F G⟨↑⟩); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣ0r {Γ gr F G B l} (h : [Γ ||-Σ0<l> B ≅ tSig gr F G⟨↑⟩])
  : [Γ ||-Σ0<l> B ≅ tSig gr F G⟨↑⟩] :=
  {| ParamRedTy0.grd := gr ;
     ParamRedTy0.domR := F ;
     ParamRedTy0.codR := G ;
     ParamRedTy0.domL := h.(ParamRedTy0.domL) ;
     ParamRedTy0.codL := h.(ParamRedTy0.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? ? []]; tea; cbn; redSubst0 (tSig gr F G⟨↑⟩); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣw0l {Γ gr F G B l} (h : [Γ ||-Σw0<l> tSigW gr F G⟨↑⟩ ≅ B])
  : [Γ ||-Σw0<l> tSigW gr F G⟨↑⟩ ≅ B] :=
  {| ParamRedTy0.grd := gr ;
     ParamRedTy0.domL := F ;
     ParamRedTy0.codL := G ;
     ParamRedTy0.domR := h.(ParamRedTy0.domR) ;
     ParamRedTy0.codR := h.(ParamRedTy0.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? [] ?]; tea; cbn; redSubst0 (tSigW gr F G⟨↑⟩); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣw0r {Γ gr F G B l} (h : [Γ ||-Σw0<l> B ≅ tSigW gr F G⟨↑⟩])
  : [Γ ||-Σw0<l> B ≅ tSigW gr F G⟨↑⟩] :=
  {| ParamRedTy0.grd := gr ;
     ParamRedTy0.domR := F ;
     ParamRedTy0.codR := G ;
     ParamRedTy0.domL := h.(ParamRedTy0.domL) ;
     ParamRedTy0.codL := h.(ParamRedTy0.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [????? ? []]; tea; cbn; redSubst0 (tSigW gr F G⟨↑⟩); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Definition normRedΠ0 {Γ gr F F' G G' l} (e : is0 gr = true) (h : [Γ ||-<l> tProd gr F G⟨↑⟩ ≅ tProd gr F' G'⟨↑⟩]) : [Γ ||-Π0<l> tProd gr F G⟨↑⟩ ≅ tProd gr F' G'⟨↑⟩] :=
  normRedΠ0r (normRedΠ0l (invLRΠ0 e h)).

Definition normRedΣ0 {Γ gr F F' G G' l} (e : is0 gr = true) (h : [Γ ||-<l> tSig gr F G⟨↑⟩ ≅ tSig gr F' G'⟨↑⟩]) : [Γ ||-Σ0<l> tSig gr F G⟨↑⟩ ≅ tSig gr F' G'⟨↑⟩] :=
  normRedΣ0r (normRedΣ0l (invLRΣ0 e h)).

Definition normRedΣw0 {Γ gr F F' G G' l} (e : is0 gr = true) (h : [Γ ||-<l> tSigW gr F G⟨↑⟩ ≅ tSigW gr F' G'⟨↑⟩]) : [Γ ||-Σw0<l> tSigW gr F G⟨↑⟩ ≅ tSigW gr F' G'⟨↑⟩] :=
  normRedΣw0r (normRedΣw0l (invLRΣw0 e h)).

#[program]
Definition normRedIdl {Γ A x y B l} (h : [Γ ||-Id<l> tId A x y ≅ B])
  : [Γ ||-Id<l> tId A x y ≅ B] :=
  {| IdRedTy.tyL := A ; IdRedTy.lhsL := x ; IdRedTy.rhsL := y ;
     IdRedTy.tyR := h.(IdRedTy.tyR) ; IdRedTy.lhsR := h.(IdRedTy.lhsR) ; IdRedTy.rhsR := h.(IdRedTy.rhsR) ; |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tId A x y);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].

#[program]
Definition normRedIdr {Γ A x y B l} (h : [Γ ||-Id<l> B ≅ tId A x y])
  : [Γ ||-Id<l> B ≅ tId A x y] :=
  {| IdRedTy.tyR := A ; IdRedTy.lhsR := x ; IdRedTy.rhsR := y ;
     IdRedTy.tyL := h.(IdRedTy.tyL) ; IdRedTy.lhsL := h.(IdRedTy.lhsL) ; IdRedTy.rhsL := h.(IdRedTy.rhsL) ; |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tId A x y);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].


Definition normRedId {Γ A A' x x' y y' l} (h : [Γ ||-<l> tId A x y ≅ tId A' x' y']) : [Γ ||-Id<l> tId A x y ≅ tId A' x' y'] :=
  normRedIdr (normRedIdl (invLRId h)).

#[program]
Definition normRedListl {Γ A B l} (h : [Γ ||-List<l> tList A ≅ B])
  : [Γ ||-List<l> tList A ≅ B] :=
  {| ListRedTy.parL := A ; ListRedTy.parR := h.(ListRedTy.parR) |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tList A);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].

#[program]
Definition normRedListr {Γ A B l} (h : [Γ ||-List<l> B ≅ tList A])
  : [Γ ||-List<l> B ≅ tList A] :=
  {| ListRedTy.parR := A ; ListRedTy.parL := h.(ListRedTy.parL) |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (tList A);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].

Definition normRedList {Γ A A' l} (h : [Γ ||-<l> tList A ≅ tList A']) : [Γ ||-List<l> tList A ≅ tList A'] :=
  normRedListr (normRedListl (invLRList h)).

End Normalization.
