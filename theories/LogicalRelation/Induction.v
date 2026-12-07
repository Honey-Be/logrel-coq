(** * LogRel.LogicalRelation.Induction: good induction principles for the logical relation. *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.

Set Universe Polymorphism.

(** As Coq is not currently able to define induction principles for nested inductive types
as our LR, we need to prove them by hand. We use this occasion to write down principles which
do not directly correspond to what LR would give us. More precisely, our induction principles:
- handle the two levels uniformly, rather than having to do two separate
  proofs, one at level zero and one at level one;
- apply directly to an inhabitant of the bundled logical relation, rather than the raw LR;
- give a more streamlined minor premise to prove for the case of Π type reducibility,
  which hides the separation needed in LR between the reducibility data and its adequacy
  (ie the two ΠA and ΠAad arguments to constructor LRPi).
Also, and crucially, all induction principles are universe-polymorphic, so that their usage
does not create global constraints on universes. *)

Section Inductions.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

(** ** Embedding *)

(** Reducibility at a lower level implies reducibility at a higher level, and their decoding are the
same. Both need to be proven simultaneously, because of contravariance in the product case. *)

  Fixpoint LR_embedding@{i j k l} {l l'} (l_ : l << l')
    {Γ A B tmeq} (lr : LogRel@{i j k l} l Γ A B tmeq) {struct lr}
    : (LogRel@{i j k l} l' Γ A B tmeq) :=
    let embedPolyAd {Γ A A' B B'} {PA : PolyRedPack Γ A A' B B'} (PAad : PolyRedPackAdequate _ PA) :=
        {|
          PolyRedPack.shpAd (Δ : context) (ρ : Δ ≤ _) (h : [  |- Δ]) :=
            LR_embedding l_ (PAad.(PolyRedPack.shpAd) ρ h) ;
          PolyRedPack.posAd (Δ : context) (a b : term) (ρ : Δ ≤ _) (h : [  |- Δ])
              (ha : [PolyRedPack.shpRed PA ρ h | Δ ||- a ≅ b : _]) :=
            LR_embedding l_ (PAad.(PolyRedPack.posAd) ρ h ha)
        |}
    in
    let embedArrAd {Γ A A' B B'} {PA : ArrRedPack Γ A A' B B'} (PAad : ArrRedPackAdequate _ PA) :=
        {|
          ArrRedPack.shpAd (Δ : context) (ρ : Δ ≤ _) (h : [  |- Δ]) :=
            LR_embedding l_ (PAad.(ArrRedPack.shpAd) ρ h) ;
          ArrRedPack.posAd (Δ : context) (ρ : Δ ≤ _) (h : [  |- Δ]) :=
            LR_embedding l_ (PAad.(ArrRedPack.posAd) ρ h)
        |}
    in
    match lr with
    | LRU _ H =>
        match
          (match l_ with Oi => fun H' => elim H'.(URedTy.lt) end H)
        with end
    | LRne _ neA => LRne _ neA
    | LRPi _ ΠA ΠAad => LRPi _ ΠA (embedPolyAd ΠAad)
    | LRNat _ NA => LRNat _ NA
    | LREmpty _ NA => LREmpty _ NA
    | LRSig _ PA PAad => LRSig _ PA (embedPolyAd PAad)
    | LRId _ IA IAad => LRId _ IA {| IdRedTyPack.tyAd := LR_embedding l_ IAad.(IdRedTyPack.tyAd) ; |}
    | LRSigW _ PA PAad => LRSigW _ PA (embedPolyAd PAad)
    | LRList _ LA LAad => LRList _ LA {| ListRedTyPack.parAd := LR_embedding l_ LAad.(ListRedTyPack.parAd) ; |}
    | LRPropSort _ PA => LRPropSort _ PA
    | LRPrf _ PA => LRPrf _ PA
    | LRPi0 _ ΠA ΠAad => LRPi0 _ ΠA (embedArrAd ΠAad)
    | LRSig0 _ PA PAad => LRSig0 _ PA (embedArrAd PAad)
    | LRSigW0 _ PA PAad => LRSigW0 _ PA (embedArrAd PAad)
    end.

  (** A basic induction principle, that handles only the first point in the list above *)

  Notation PolyHyp P Γ ΠA HAad G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (HAad.(PolyRedPack.shpAd) ρ h)) ->
      (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
        (ha : [ ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b: _ ]),
        P (HAad.(PolyRedPack.posAd) ρ h ha)) -> G).

  (** Stage O: the grade-0 formers have a non-dependent codomain. *)
  Notation ArrHyp P Γ HAad G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (HAad.(ArrRedPack.shpAd) ρ h)) ->
      (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]), P (HAad.(ArrRedPack.posAd) ρ h)) -> G).

  Theorem LR_rect@{i j k o}
    (l : TypeLevel)
    (rec : forall l', l' << l -> RedRel@{i j})
    (P : forall {Γ A B tmeq}, LR@{i j k} rec Γ A B tmeq  -> Type@{o}) :

    (forall (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU rec h)) ->

    (forall (Γ : context) (A B : term) (neA : [Γ ||-ne A ≅ B]),
      P (LRne rec neA)) ->

    (forall (Γ : context) (A B : term) (ΠA : PiRedTyPack@{j} Γ A B) (HAad : PiRedTyAdequate (LR rec) ΠA),
      PolyHyp P Γ ΠA HAad (P (LRPi rec ΠA HAad))) ->

    (forall Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat rec NA)) ->

    (forall Γ A B (NA : [Γ ||-Empty A ≅ B]), P (LREmpty rec NA)) ->

    (forall (Γ : context) (A B : term) (ΠA : SigRedTyPack@{j} Γ A B) (HAad : SigRedTyAdequate (LR rec) ΠA),
      PolyHyp P Γ ΠA HAad (P (LRSig rec ΠA HAad))) ->

    (forall Γ A B (IA : IdRedTyPack@{j} Γ A B) (IAad : IdRedTyAdequate (LR rec) IA),
      P IAad.(IdRedTyPack.tyAd) ->
      (* (forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), P (IAad.(IdRedTyPack.tyKripkeAd) ρ wfΔ)) -> *)
      P (LRId rec IA IAad)) ->

    (forall (Γ : context) (A B : term) (ΠA : SigWRedTyPack@{j} Γ A B) (HAad : SigWRedTyAdequate (LR rec) ΠA),
      PolyHyp P Γ ΠA HAad (P (LRSigW rec ΠA HAad))) ->

    (forall Γ A B (LA : ListRedTyPack@{j} Γ A B) (LAad : ListRedTyAdequate (LR rec) LA),
      P LAad.(ListRedTyPack.parAd) ->
      P (LRList rec LA LAad)) ->

    (forall Γ A B (PA : [Γ ||-Prop A ≅ B]), P (LRPropSort rec PA)) ->

    (forall Γ A B (PA : [Γ ||-Prf A ≅ B]), P (LRPrf rec PA)) ->

    (forall (Γ : context) (A B : term) (ΠA : PiRedTyPack0@{j} Γ A B) (HAad : PiRedTyAdequate0 (LR rec) ΠA),
      ArrHyp P Γ HAad (P (LRPi0 rec ΠA HAad))) ->

    (forall (Γ : context) (A B : term) (ΠA : SigRedTyPack0@{j} Γ A B) (HAad : SigRedTyAdequate0 (LR rec) ΠA),
      ArrHyp P Γ HAad (P (LRSig0 rec ΠA HAad))) ->

    (forall (Γ : context) (A B : term) (ΠA : SigWRedTyPack0@{j} Γ A B) (HAad : SigWRedTyAdequate0 (LR rec) ΠA),
      ArrHyp P Γ HAad (P (LRSigW0 rec ΠA HAad))) ->

    forall (Γ : context) (A B : term) (tmeq  : term -> term -> Type@{j}) (lr : LR@{i j k} rec Γ A B tmeq),
      P lr.
  Proof.
    cbn.
    intros HU Hne HPi HNat HEmpty HSig HId HSigW HList HPropSort HPrf HPi0 HSig0 HSigW0.
    fix HRec 5.
    destruct lr.
    - eapply HU.
    - eapply Hne.
    - eapply HPi.
      all: intros ; eapply HRec.
    - eapply HNat.
    - eapply HEmpty.
    - eapply HSig.
      all: intros; eapply HRec.
    - eapply HId; intros; eapply HRec.
    - eapply HSigW.
      all: intros; eapply HRec.
    - eapply HList; intros; eapply HRec.
    - eapply HPropSort.
    - eapply HPrf.
    - eapply HPi0.
      all: intros; eapply HRec.
    - eapply HSig0.
      all: intros; eapply HRec.
    - eapply HSigW0.
      all: intros; eapply HRec.
  Defined.

  Definition LR_rec@{i j k} := LR_rect@{i j k Set}.

  Notation PolyHypLogRel P Γ ΠA G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (ΠA.(PolyRed.shpRed) ρ h).(LRAd.adequate)) ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ Δ ||-< _ > a ≅ b : _ |  ΠA.(PolyRed.shpRed) ρ h ]),
      P (ΠA.(PolyRed.posRed) ρ h ha).(LRAd.adequate)) -> G).

  Notation ArrHypLogRel P Γ ΠA G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (ΠA.(ArrRed.shpRed) ρ h).(LRAd.adequate)) ->
    (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]), P (ΠA.(ArrRed.posRed) ρ h).(LRAd.adequate)) -> G).

  (** Induction principle specialized to LogRel as the reducibility relation on lower levels *)
  Theorem LR_rect_LogRelRec@{i j k l o}
    (P : forall {l Γ A B tmeq}, LogRel@{i j k l} l Γ A B tmeq -> Type@{o}) :

    (forall l (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU (LogRelRec l) h)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (neA : [Γ ||-ne A ≅ B]),
      P (LRne (LogRelRec l) neA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : PiRedTy@{i j k l} Γ l A B),
      PolyHypLogRel P Γ ΠA (P (LRPi' ΠA).(LRAd.adequate ))) ->

    (forall l Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat (LogRelRec l) NA)) ->

    (forall l Γ A B (NA : [Γ ||-Empty A ≅ B]), P (LREmpty (LogRelRec l) NA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy@{i j k l} Γ l A B),
      PolyHypLogRel P Γ ΠA (P (LRSig' ΠA).(LRAd.adequate ))) ->

    (forall l Γ A B (IA :  [Γ ||-Id<l> A ≅ B]),
      P (IA.(IdRedTy.tyRed).(LRAd.adequate)) ->
      (* (forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), P (IA.(IdRedTy.tyKripke) ρ wfΔ).(LRAd.adequate)) -> *)

      P (LRId' IA).(LRAd.adequate)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigWRedTy@{i j k l} Γ l A B),
      PolyHypLogRel P Γ ΠA (P (LRSigW' ΠA).(LRAd.adequate ))) ->

    (forall l Γ A B (LA :  [Γ ||-List<l> A ≅ B]),
      P (LA.(ListRedTy.parRed).(LRAd.adequate)) ->
      P (LRList' LA).(LRAd.adequate)) ->

    (forall l Γ A B (PA : [Γ ||-Prop A ≅ B]), P (LRPropSort (LogRelRec l) PA)) ->

    (forall l Γ A B (PA : [Γ ||-Prf A ≅ B]), P (LRPrf (LogRelRec l) PA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : PiRedTy0@{i j k l} Γ l A B),
      ArrHypLogRel P Γ ΠA (P (LRPi0' ΠA).(LRAd.adequate ))) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy0@{i j k l} Γ l A B),
      ArrHypLogRel P Γ ΠA (P (LRSig0' ΠA).(LRAd.adequate ))) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigWRedTy0@{i j k l} Γ l A B),
      ArrHypLogRel P Γ ΠA (P (LRSigW0' ΠA).(LRAd.adequate ))) ->

    forall (l : TypeLevel) (Γ : context) (A B : term) (tmeq  : term -> term -> Type@{k})
      (lr : LR@{j k l} (LogRelRec@{i j k} l) Γ A B tmeq),
      P lr.
  Proof.
    intros ?? HPi ?? HSig HId HSigW HList ?? HPi0 HSig0 HSigW0 **; eapply LR_rect@{j k l o}.
    1,2,4,5,10,11: auto.
    - intros; eapply (HPi _ _ _ _ (ParamRedTy.from HAad)); eauto.
    - intros; eapply (HSig _ _ _ _ (ParamRedTy.from HAad)); eauto.
    - intros; eapply (HId _ _ _ _ (IdRedTy.from IAad)) ; eauto.
    - intros; eapply (HSigW _ _ _ _ (ParamRedTy.from HAad)); eauto.
    - intros; eapply (HList _ _ _ _ (ListRedTy.from LAad)) ; eauto.
    - intros; eapply (HPi0 _ _ _ _ (ParamRedTy0.from HAad)); eauto.
    - intros; eapply (HSig0 _ _ _ _ (ParamRedTy0.from HAad)); eauto.
    - intros; eapply (HSigW0 _ _ _ _ (ParamRedTy0.from HAad)); eauto.
  Defined.

  Notation PolyHypTyUr P Γ ΠA G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (ΠA.(PolyRed.shpRed) ρ h)) ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(PolyRed.shpRed) ρ h | Δ ||- a ≅ b : _ ]),
      P (ΠA.(PolyRed.posRed) ρ h ha)) -> G).

  Notation ArrHypTyUr P Γ ΠA G :=
    ((forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ]), P (ΠA.(ArrRed.shpRed) ρ h)) ->
    (forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]), P (ΠA.(ArrRed.posRed) ρ h)) -> G).

  Theorem LR_rect_TyUr@{i j k l o}
    (P : forall {l Γ A B}, [LogRel@{i j k l} l | Γ ||- A ≅ B] -> Type@{o}) :

    (forall l (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU_ h)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (neA : [Γ ||-ne A ≅ B]),
      P (LRne_ l neA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : PiRedTy@{i j k l} Γ l A B),
      PolyHypTyUr P Γ ΠA (P (LRPi' ΠA))) ->

    (forall l Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat_ l NA)) ->

    (forall l Γ A B (NA : [Γ ||-Empty A ≅ B]), P (LREmpty_ l NA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy@{i j k l} Γ l A B),
      PolyHypTyUr P Γ ΠA (P (LRSig' ΠA))) ->

    (forall l Γ A B (IA :  [Γ ||-Id<l> A ≅ B]),
      P (IA.(IdRedTy.tyRed)) ->
      (* (forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), P (IA.(IdRedTy.tyKripke) ρ wfΔ)) -> *)
      P (LRId' IA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigWRedTy@{i j k l} Γ l A B),
      PolyHypTyUr P Γ ΠA (P (LRSigW' ΠA))) ->

    (forall l Γ A B (LA :  [Γ ||-List<l> A ≅ B]),
      P (LA.(ListRedTy.parRed)) ->
      P (LRList' LA)) ->

    (forall l Γ A B (PA : [Γ ||-Prop A ≅ B]), P (LRPropSort_ l PA)) ->

    (forall l Γ A B (PA : [Γ ||-Prf A ≅ B]), P (LRPrf_ l PA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : PiRedTy0@{i j k l} Γ l A B),
      ArrHypTyUr P Γ ΠA (P (LRPi0' ΠA))) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy0@{i j k l} Γ l A B),
      ArrHypTyUr P Γ ΠA (P (LRSig0' ΠA))) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigWRedTy0@{i j k l} Γ l A B),
      ArrHypTyUr P Γ ΠA (P (LRSigW0' ΠA))) ->

    forall (l : TypeLevel) (Γ : context) (A B : term) (lr : [LogRel@{i j k l} l | Γ ||- A ≅ B]),
      P lr.
  Proof.
    intros HU Hne HPi HNat HEmpty HSig HId HSigW HList HPropSort HPrf HPi0 HSig0 HSigW0 l Γ A B lr.
    apply (LR_rect_LogRelRec@{i j k l o} (fun l Γ A B _ lr => P l Γ A B (LRbuild lr))).
    all: auto.
  Defined.

  Theorem LR_case_TyUr@{i j k l o}
    (P : forall {l Γ A B}, [LogRel@{i j k l} l | Γ ||- A ≅ B] -> Type@{o}) :

    (forall l (Γ : context) A B (h : [Γ ||-U<l> A ≅ B]),
      P (LRU_ h)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (neA : [Γ ||-ne A ≅ B]),
      P (LRne_ l neA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : PiRedTy@{i j k l} Γ l A B),
      P (LRPi' ΠA)) ->

    (forall l Γ A B (NA : [Γ ||-Nat A ≅ B]), P (LRNat_ l NA)) ->

    (forall l Γ A B (NA : [Γ ||-Empty A ≅ B]), P (LREmpty_ l NA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy@{i j k l} Γ l A B),
      P (LRSig' ΠA)) ->

    (forall l Γ A B (IA :  [Γ ||-Id<l> A ≅ B]),
      P (LRId' IA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigWRedTy@{i j k l} Γ l A B),
      P (LRSigW' ΠA)) ->

    (forall l Γ A B (LA :  [Γ ||-List<l> A ≅ B]),
      P (LRList' LA)) ->

    (forall l Γ A B (PA : [Γ ||-Prop A ≅ B]), P (LRPropSort_ l PA)) ->

    (forall l Γ A B (PA : [Γ ||-Prf A ≅ B]), P (LRPrf_ l PA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : PiRedTy0@{i j k l} Γ l A B),
      P (LRPi0' ΠA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigRedTy0@{i j k l} Γ l A B),
      P (LRSig0' ΠA)) ->

    (forall (l : TypeLevel) (Γ : context) (A B : term) (ΠA : SigWRedTy0@{i j k l} Γ l A B),
      P (LRSigW0' ΠA)) ->

    forall (l : TypeLevel) (Γ : context) (A B : term) (lr : [LogRel@{i j k l} l | Γ ||- A ≅ B]),
      P lr.
  Proof. intros; now apply LR_rect_TyUr. Defined.

End Inductions.

(* induction lr using LR_rect_TyUr fails with "Cannot recognize the conclusion of an induction scheme" *)
(* the tactic indLR lr expects an identifier lr : [Γ ||-<l> A ≅ B]  and applies the induction principle *)
Ltac indLR lr :=
  match type of lr with
  | [ ?Γ ||-< ?l > ?A ≅ ?B ] =>
    pattern l, Γ, A, B, lr; apply LR_rect_TyUr; clear l Γ A B lr; intros l Γ A B
  end.

Ltac caseLR lr :=
  match type of lr with
  | [ ?Γ ||-< ?l > ?A ≅ ?B ] =>
    pattern l, Γ, A, B, lr; apply LR_case_TyUr; clear l Γ A B lr; intros l Γ A B
  end.

(** ** Inversion principles *)

(** Stage O: in the Π / Σ / Σʷ clauses of [invLRTyEqL] (the type of the hypothesis [i]),
    select the branch of the grade split with the [grdNZ] / [grdZ] field of a pack. *)
Ltac invLR_grd i :=
  cbn in i; try unfold is0 in i;
  repeat match type of i with
  | context [Nat.eqb (ParamRedTy.grd ?h) 0] =>
      let e := fresh "e" in
      pose proof (ParamRedTy.grdNZ h) as e; unfold is0 in e; rewrite e in i; clear e
  | context [Nat.eqb (ParamRedTy0.grd ?h) 0] =>
      let e := fresh "e" in
      pose proof (ParamRedTy0.grdZ h) as e; unfold is0 in e; rewrite e in i; clear e
  end.

Instance whredTyLR `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (LRAdequate Γ (LogRel l)).
Proof.
  unshelve econstructor; intros ?? lr; caseLR lr;
    try first [now eapply whredtyL | now eapply whredtyR | now eapply whredty_conv].
Defined.

Instance whredTmLR `{GenericTypingProperties} {Γ A B l} (RAB : [Γ ||-<l> A ≅ B]) :
  WhRedTmRel Γ (whredtyL RAB).(tyred_whnf) (RAB.(LRPack.eqTm)).
Proof.
  caseLR RAB; intros; try typeclasses eauto.
  - apply URedTmEqWhRedRel.
  - apply neRedTmWhRedTm.
  - apply IdRedTmWhRedRel.
  - apply ListRedTmWhRedRel.
Defined.


Section Inversions.
  Context `{GenericTypingProperties}.

  Lemma whredL_conv {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) : [Γ |- A ≅ (whredtyL lr).(tyred_whnf)].
  Proof.
    pose proof (whredty_conv lr); destruct (whredtyL lr); cbn in *.
    eapply convty_exp.
    1: gtyping.
    1: eapply redty_refl; gtyping.
    now eapply lrefl.
  Qed.

  Definition pigrd (A : term) :=
    match A with | tProd gr _ _ => gr | _ => 0 end.

  Definition siggrd (A : term) :=
    match A with | tSig gr _ _ => gr | _ => 0 end.

  Definition pidom (A : term) :=
    match A with | tProd gr dom _ => dom | _ => A end.


  Definition picod (A : term) :=
    match A with | tProd gr _ cod => cod | _ => A end.

  Definition sigdom (A : term) :=
    match A with | tSig gr dom _ => dom | _ => A end.

  Definition sigcod (A : term) :=
    match A with | tSig gr _ cod => cod | _ => A end.

  Definition sigwgrd (A : term) :=
    match A with | tSigW gr _ _ => gr | _ => 0 end.

  Definition sigwdom (A : term) :=
    match A with | tSigW gr dom _ => dom | _ => A end.

  Definition sigwcod (A : term) :=
    match A with | tSigW gr _ cod => cod | _ => A end.

  Definition listparam (A : term) :=
    match A with | tList P => P | _ => A end.

  Definition idparam (A : term) :=
    match A with | tId P _ _ => P | _ => A end.

  Definition idlhs (A : term) :=
    match A with | tId _ lhs _ => lhs | _ => A end.

  Definition idrhs (A : term) :=
    match A with | tId _ _ rhs => rhs | _ => A end.

  Definition prfprop (A : term) :=
    match A with | tPrf P => P | _ => A end.

  Definition invLRTyEqL {Γ l A B A'} (lr : [Γ ||-<l> A ≅ B]) (w : isType A') :=
    match w return Type with
    | UnivType => ∑ (h : [Γ ||-U<l> A ≅ B]), lr = LRU_ h
    | ProdType =>
      if is0 (pigrd A') then
        ∑ (h : [Γ ||-Π0<l> A ≅ B]), [× lr = LRPi0' h, h.(ParamRedTy0.domL) = pidom A', (h.(ParamRedTy0.codL))⟨↑⟩ = picod A' & h.(ParamRedTy0.grd) = pigrd A']
      else
        ∑ (h : [Γ ||-Π<l> A ≅ B]), [× lr = LRPi' h, h.(ParamRedTy.domL) = pidom A', h.(ParamRedTy.codL) = picod A' & h.(ParamRedTy.grd) = pigrd A']
    | NatType => ∑ (h : [Γ ||-Nat A ≅ B]), lr = LRNat_ l h
    | EmptyType => ∑ (h : [Γ ||-Empty A ≅ B]), lr = LREmpty_ l h
    | SigType =>
      if is0 (siggrd A') then
        ∑ (h : [Γ ||-Σ0<l> A ≅ B]), [× lr = LRSig0' h, h.(ParamRedTy0.domL) = sigdom A', (h.(ParamRedTy0.codL))⟨↑⟩ = sigcod A' & h.(ParamRedTy0.grd) = siggrd A']
      else
        ∑ (h : [Γ ||-Σ<l> A ≅ B]), [× lr = LRSig' h, h.(ParamRedTy.domL) = sigdom A', h.(ParamRedTy.codL) = sigcod A' & h.(ParamRedTy.grd) = siggrd A']

    | IdType => ∑ (h : [Γ||-Id<l> A ≅ B]), [× lr = LRId' h, h.(IdRedTy.tyL) = idparam A', h.(IdRedTy.lhsL) = idlhs A' & h.(IdRedTy.rhsL) = idrhs A']
    | SigWType =>
      if is0 (sigwgrd A') then
        ∑ (h : [Γ ||-Σw0<l> A ≅ B]), [× lr = LRSigW0' h, h.(ParamRedTy0.domL) = sigwdom A', (h.(ParamRedTy0.codL))⟨↑⟩ = sigwcod A' & h.(ParamRedTy0.grd) = sigwgrd A']
      else
        ∑ (h : [Γ ||-Σw<l> A ≅ B]), [× lr = LRSigW' h, h.(ParamRedTy.domL) = sigwdom A', h.(ParamRedTy.codL) = sigwcod A' & h.(ParamRedTy.grd) = sigwgrd A']
    | ListType => ∑ (h : [Γ ||-List<l> A ≅ B]), [× lr = LRList' h & h.(ListRedTy.parL) = listparam A']
    | NeType _ => ∑ (h : [Γ ||-ne A ≅ B]), lr = LRne_ l h × h.(neRedTy.tyL) = A'
    | PropSortType => ∑ (h : [Γ ||-Prop A ≅ B]), lr = LRPropSort_ l h
    | PrfType => ∑ (h : [Γ ||-Prf A ≅ B]), lr = LRPrf_ l h × h.(PrfRedTy.propL) = prfprop A'
    end.

  Lemma invLREqL {Γ l A B A'} (lr : [Γ ||-<l> A ≅ B]) (r : [A ⤳* A']) (w : isType A') : invLRTyEqL lr w.
  Proof.
    assert (A' = (whredtyL lr).(tyred_whnf)); subst.
    1: eapply whred_det; try apply isType_whnf; tea; gtyping.
    rewrite (isType_uniq w (whredtyL lr).(tyred_whnf_isType)).
    clear r w;  indLR lr; cbn; intros.
    (* [cbn] unfolds [is0] in the grade test *)
    all: try match goal with |- context [Nat.eqb (ParamRedTy.grd ?h) 0] =>
      pose proof (ParamRedTy.grdNZ h) as e; unfold is0 in e; rewrite e end.
    all: try match goal with |- context [Nat.eqb (ParamRedTy0.grd ?h) 0] =>
      pose proof (ParamRedTy0.grdZ h) as e; unfold is0 in e; rewrite e end.
    all: repeat esplit.
  Qed.

  Lemma invLREqL_whred {Γ l l' A A' B} (RAA' : [Γ ||-<l'> A ≅ A']) (lr : [Γ ||-<l> A ≅ B]) : invLRTyEqL lr (whredtyL RAA').(tyred_whnf_isType).
  Proof. apply invLREqL; gtyping. Qed.

  Lemma invLREqL_whred' {Γ l l' A B C} (RAB : [Γ ||-<l> A ≅ B]) (lr : [Γ ||-<l'> B ≅ C]) : invLRTyEqL lr (whredtyR RAB).(tyred_whnf_isType).
  Proof. apply invLREqL; gtyping. Qed.

  Lemma invLRU {Γ l B} : [Γ ||-<l> U ≅ B] -> [Γ ||-U<l> U ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL _ redIdAlg UnivType).π1.
  Qed.

  Lemma invLRne {Γ l A B} : whne A -> [Γ ||-<l> A ≅ B] -> [Γ ||-ne A ≅ B].
  Proof.
    intros; now unshelve eapply  (invLREqL _ redIdAlg (NeType _)).π1.
  Qed.

  (** Stage O: a product, Σ or Σʷ of grade 0 is reducible only as a grade-0 former, so the
      inversions to the dependent formers need a nonzero grade (at grade 0 their conclusion
      is uninhabited, since the dependent packs carry [grdNZ]); the inversions to the grade-0
      formers below need grade 0. *)
  Lemma invLRΠ {Γ gr l dom cod B} : is0 gr = false -> [Γ ||-<l> tProd gr dom cod ≅ B] -> [Γ ||-Π<l> tProd gr dom cod ≅ B].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg ProdType); cbn in h.
    unfold is0 in *; rewrite e in h; exact h.π1.
  Qed.

  Lemma invLRΣ {Γ gr l dom cod B} : is0 gr = false -> [Γ ||-<l> tSig gr dom cod ≅ B] -> [Γ ||-Σ<l> tSig gr dom cod ≅ B].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg SigType); cbn in h.
    unfold is0 in *; rewrite e in h; exact h.π1.
  Qed.

  Lemma invLRΣw {Γ gr l dom cod B} : is0 gr = false -> [Γ ||-<l> tSigW gr dom cod ≅ B] -> [Γ ||-Σw<l> tSigW gr dom cod ≅ B].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg SigWType); cbn in h.
    unfold is0 in *; rewrite e in h; exact h.π1.
  Qed.

  Lemma invLRΠ0 {Γ gr l dom cod B} : is0 gr = true -> [Γ ||-<l> tProd gr dom cod ≅ B] -> [Γ ||-Π0<l> tProd gr dom cod ≅ B].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg ProdType); cbn in h.
    unfold is0 in *; rewrite e in h; exact h.π1.
  Qed.

  Lemma invLRΣ0 {Γ gr l dom cod B} : is0 gr = true -> [Γ ||-<l> tSig gr dom cod ≅ B] -> [Γ ||-Σ0<l> tSig gr dom cod ≅ B].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg SigType); cbn in h.
    unfold is0 in *; rewrite e in h; exact h.π1.
  Qed.

  Lemma invLRΣw0 {Γ gr l dom cod B} : is0 gr = true -> [Γ ||-<l> tSigW gr dom cod ≅ B] -> [Γ ||-Σw0<l> tSigW gr dom cod ≅ B].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg SigWType); cbn in h.
    unfold is0 in *; rewrite e in h; exact h.π1.
  Qed.

  (** The grade-0 inversions with the components: the domain is [dom] and the unshifted
      codomain is the one of the type ([shift_inj]). *)
  Lemma invLRΠ0' {Γ gr l dom cod B} : is0 gr = true -> [Γ ||-<l> tProd gr dom cod⟨↑⟩ ≅ B] ->
    ∑ (h : [Γ ||-Π0<l> tProd gr dom cod⟨↑⟩ ≅ B]),
      [× h.(ParamRedTy0.domL) = dom, h.(ParamRedTy0.codL) = cod & h.(ParamRedTy0.grd) = gr].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg ProdType); cbn in h.
    unfold is0 in *; rewrite e in h; destruct h as [h [_ ? ec ?]]; exists h; split; tea.
    now apply shift_inj.
  Qed.

  Lemma invLRΣ0' {Γ gr l dom cod B} : is0 gr = true -> [Γ ||-<l> tSig gr dom cod⟨↑⟩ ≅ B] ->
    ∑ (h : [Γ ||-Σ0<l> tSig gr dom cod⟨↑⟩ ≅ B]),
      [× h.(ParamRedTy0.domL) = dom, h.(ParamRedTy0.codL) = cod & h.(ParamRedTy0.grd) = gr].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg SigType); cbn in h.
    unfold is0 in *; rewrite e in h; destruct h as [h [_ ? ec ?]]; exists h; split; tea.
    now apply shift_inj.
  Qed.

  Lemma invLRΣw0' {Γ gr l dom cod B} : is0 gr = true -> [Γ ||-<l> tSigW gr dom cod⟨↑⟩ ≅ B] ->
    ∑ (h : [Γ ||-Σw0<l> tSigW gr dom cod⟨↑⟩ ≅ B]),
      [× h.(ParamRedTy0.domL) = dom, h.(ParamRedTy0.codL) = cod & h.(ParamRedTy0.grd) = gr].
  Proof.
    intros e lr; pose proof (h := invLREqL lr redIdAlg SigWType); cbn in h.
    unfold is0 in *; rewrite e in h; destruct h as [h [_ ? ec ?]]; exists h; split; tea.
    now apply shift_inj.
  Qed.

  Lemma invLRList {Γ l A B} : [Γ ||-<l> tList A ≅ B] -> [Γ ||-List<l> tList A ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL _ redIdAlg ListType).π1.
  Qed.

  Lemma invLRId {Γ l A x y B} : [Γ ||-<l> tId A x y ≅ B] -> [Γ ||-Id<l> tId A x y ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL _ redIdAlg IdType).π1.
  Qed.

  Lemma invLRPropSort {Γ l B} : [Γ ||-<l> tProp ≅ B] -> [Γ ||-Prop tProp ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL _ redIdAlg PropSortType).π1.
  Qed.

  Lemma invLRPrf {Γ l P B} : [Γ ||-<l> tPrf P ≅ B] -> [Γ ||-Prf tPrf P ≅ B].
  Proof.
    intros; now unshelve eapply (invLREqL _ redIdAlg PrfType).π1.
  Qed.

End Inversions.
