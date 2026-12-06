From Stdlib Require Import ssrbool CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.Syntax Require Import ObsSubst.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Id.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe Poly Var ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Set Universe Polymorphism.

Section Id.
Context `{GenericTypingProperties}.

  Lemma IdValid {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ].
  Proof.
    constructor; intros; instValid vσσ'; now eapply IdRed.
  Qed.

  Lemma IdValidU {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VU := UValid VΓ)
    (VAU : [_ ||-v<one> A ≅ A' : U | VΓ | VU])
    (VA := univValid l VAU)
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<one> tId A x y ≅ tId A' x' y' : _ | VΓ | VU].
  Proof.
    constructor; intros; instValid Vσσ'.
    unshelve eapply IdCongRedU; refold; tea.
    1: now eapply univValid.
    1,2: now eapply irrLR.
  Qed.

  (** Reflexivity proofs (Forded, stage OB): the parameters of the two proofs are each only
      related to those of the identity type, and both proofs are typed at it. *)
  Lemma reflValid {Γ Γ' l A A' C x y B B' z z' w w' q q'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (VAB : [_ ||-v<l> A ≅ B | VΓ]) (VAB' : [_ ||-v<l> A ≅ B' | VΓ])
    (Vz : [_ ||-v<l> x ≅ z : _ | _ | VA]) (Vz' : [_ ||-v<l> x ≅ z' : _ | _ | VA])
    (Vw : [_ ||-v<l> y ≅ w : _ | _ | VA]) (Vw' : [_ ||-v<l> y ≅ w' : _ | _ | VA])
    (VE : [_ ||-v<l> tPrf (tEq A x y) | VΓ])
    (Vq : [_ ||-v<l> q : _ | _ | VE]) (Vq' : [_ ||-v<l> q' : _ | _ | VE])
    (VId : [_ ||-v<l> tId A x y ≅ C | VΓ]) :
    [_ ||-v<l> tRefl B z w q ≅ tRefl B' z' w' q' : _ | _ | VId].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; cbn.
    pose (RA := validTyExt VA wfΔ Vσσ').
    pose (RAl := validTyExt VA wfΔ (lrefl Vσσ')).
    pose (RAB := validTyExt VAB wfΔ (lrefl Vσσ')).
    pose (RAB' := validTyExt VAB' wfΔ Vσσ').
    pose proof (validTmExt Vz wfΔ (lrefl Vσσ')) as Rzl.
    pose proof (validTmExt Vw wfΔ (lrefl Vσσ')) as Rwl.
    pose proof (validTmExt Vz' wfΔ Vσσ') as Rz'.
    pose proof (validTmExt Vw' wfΔ Vσσ') as Rw'.
    pose proof (escapeTm _ (validTmExt Vq wfΔ Vσσ')) as (hq & _ & _).
    pose proof (escapeTm _ (validTmExt Vq' wfΔ Vσσ')) as (_ & hq' & _).
    cbn in hq, hq'.
    pose proof (eqPrfConv RAB (fst (irrLR RAl RAB _ _) Rzl) (fst (irrLR RAl RAB _ _) Rwl)) as cB.
    pose proof (eqPrfConv RAB' (fst (irrLR RA RAB' _ _) Rz') (fst (irrLR RA RAB' _ _) Rw')) as cB'.
    exact (reflCongRedGen RA (escape (urefl RAB)) (escape (urefl RAB')) (escapeEq RAB) (escapeEq RAB')
      (fst (irrLR RAl RA _ _) Rzl) Rz' (fst (irrLR RAl RA _ _) Rwl) Rw' hq hq'
      (ty_conv hq cB) (ty_conv hq' cB') (validTyExt VId wfΔ Vσσ')).
  Qed.

  Lemma reflAtValid {Γ Γ' l A A' x x' B}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VId : [_ ||-v<l> tId A x x ≅ B | VΓ]) :
    [_ ||-v<l> reflAt A x ≅ reflAt A' x' : _ | _ | VId].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite !reflAt_subst.
    pose (RA := validTyExt VA wfΔ Vσσ').
    pose proof (validTmExt Vx wfΔ Vσσ') as Rx.
    exact (fst (irrLR (IdRed RA Rx Rx) (validTyExt VId wfΔ Vσσ') _ _) (reflAtCongRed RA Rx _)).
  Qed.


  Lemma subst_scons2 (P e y : term) (σ : nat -> term) : P[e .: y..][σ] = P [e[σ] .: (y[σ] .: σ)].
  Proof. now asimpl. Qed.

  Lemma subst_upup_scons2 (P e y : term) (σ : nat -> term) : P[up_term_term (up_term_term σ)][e .: y..] = P [e .: (y .: σ)].
  Proof. now asimpl. Qed.


  Lemma idElimMotiveCtxIdValid {Γ Γ' l A A' x x'}
    (VΓ : [||-v Γ ≅ Γ' ])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA]) :
    [Γ,, A ||-v< l > tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ≅ tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) | validSnoc VΓ VA].
  Proof.
    unshelve eapply IdValid.
    3: eapply var0Valid.
    erewrite wk1_irr; now eapply wk1ValidTm.
  Qed.


  Definition idElimMotiveCtxEqStmt Γ Γ' A A' x x' :=
    [||-v (Γ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) ≅ (Γ',, A' ,, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0))].

  Lemma idElimMotiveCtxEq {Γ Γ' l A A' x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vxx' : [_ ||-v<l> x ≅ x' : _ | _ | VA]) :
    idElimMotiveCtxEqStmt Γ Γ' A A' x x'.
  Proof.
    now eapply validSnoc, idElimMotiveCtxIdValid.
  Defined.


  Lemma idElimMotiveScons2Valid {Γ Γ' l A A' x x' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [Γ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    Δ (wfΔ: [ |-[ ta ] Δ]) {σ σ'} (Vσσ': [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ]) :
      [VΓext | Δ ||-v (e[σ] .: (y[σ] .: σ)) ≅ (e'[σ'] .: (y'[σ'] .: σ')) : _ | wfΔ].
  Proof.
    epose (Vσy := consValidSubst Vσσ' Vy).
    unshelve epose (consSubst _ _ Vσy (idElimMotiveCtxIdValid VΓ VA Vx) _).
    4: now eapply irrelevanceSubst.
    instValid Vσσ'; eapply irrLREq; tea; now bsimpl.
  Qed.

  Lemma substIdElimMotive {Γ Γ' l A A' x x' P P' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (Vy : [Γ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId]) :
    [_ ||-v<l> P[e .: y ..] ≅ P'[e' .: y' ..] | VΓ].
  Proof.
    constructor; intros.
    rewrite 2!subst_scons2; eapply validTyExt; tea.
    now eapply idElimMotiveScons2Valid.
  Qed.

  Lemma up_twice_subst t a b σ :
    t[up_term_term (up_term_term σ)][a[σ] .: b[σ]..] =
    t[a .: b..][σ].
  Proof. now bsimpl. Qed.

  Lemma idElimMotive_Idsubst_eq {Γ Δ A x σ} :
    tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0) = (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0))[up_term_term σ].
  Proof. now bsimpl. Qed.

  Lemma idElimMotiveScons2Red {Γ Γ' l A A' x x' y y' e e'}
    {VΓ : [||-v Γ ≅ Γ']}
    {VA : [_ ||-v<l> A ≅ A' | VΓ]}
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    {Δ} {wfΔ : [|-Δ]}
    {σ σ'} (Vσσ' : [_ ||-v σ ≅ σ' : _ | VΓ | wfΔ])
    {RVA : [Δ ||-<l> A[σ] ≅ A'[σ']]}
    (Ry : [ RVA |  _ ||- y ≅ y' : _])
    {RId : [Δ ||-<l> tId A[σ] x[σ] y ≅ tId A'[σ'] x'[σ'] y']}
    (Re : [RId | _ ||- e ≅ e' : _]) :
      [VΓext | Δ ||-v (e .: (y .: σ)) ≅ (e' .: (y' .: σ')) : _ | wfΔ].
  Proof.
    pose proof (invValiditySnoc VΓext) as (?&VΓA& VIdA &->).
    pose proof (invValiditySnoc VΓA) as (?&?& ? &->).
    unshelve eapply consSubst.
    1: unshelve eapply consSubst; [now eapply irrelevanceSubst|now eapply irrLR].
    eapply irrLREqCum; tea; now bsimpl.
  Qed.

  (** The motive of J at a substitution, as a reducible type family at every weakening: J on a
      Forded reflexivity proof needs it ([idElimFordCongRed]). *)
  Lemma idElimMotiveWkRed {Γ Γ' l A A' x x' P P'}
    {VΓ : [||-v Γ ≅ Γ']} {VA : [_ ||-v<l> A ≅ A' | VΓ]}
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    {Δ} {wfΔ : [|- Δ]} {σ σ'} (Vσσ' : [_ ||-v σ ≅ σ' : _ | VΓ | wfΔ]) :
    forall Ξ (ρ : Ξ ≤ Δ) (wfΞ : [|- Ξ]) y y' e e'
      (RAρ : [Ξ ||-<l> A[σ]⟨ρ⟩ ≅ A'[σ']⟨ρ⟩])
      (Ryy' : [RAρ | Ξ ||- y ≅ y' : _])
      (RIAxy : [Ξ ||-<l> tId A[σ]⟨ρ⟩ x[σ]⟨ρ⟩ y ≅ tId A'[σ']⟨ρ⟩ x'[σ']⟨ρ⟩ y'])
      (Ree' : [RIAxy | Ξ ||- e ≅ e' : _]),
      [Ξ ||-<l> P[up_term_term (up_term_term σ)][e .: (y .: (ρ >> tRel))]
        ≅ P'[up_term_term (up_term_term σ')][e' .: (y' .: (ρ >> tRel))]].
  Proof.
    intros Ξ ρ wfΞ.
    pose proof (Vσρ := wkSubst VΓ wfΔ wfΞ ρ Vσσ').
    assert (eT : forall T τ, T[τ]⟨ρ⟩ = T[τ⟨ρ⟩]) by (intros; bsimpl; reflexivity).
    rewrite !eT.
    intros y y' e e' RAρ Ryy' RIAxy Ree'.
    assert (eP : forall T τ (a b : term),
      T[up_term_term (up_term_term τ)][a .: (b .: (ρ >> tRel))] = T[a .: (b .: τ⟨ρ⟩)]).
    { intros; asimpl; unfold Ren1_well_wk; cbn; unfold Ren1_subst; asimpl; substify; asimpl; reflexivity. }
    rewrite !eP.
    exact (validTyExt VP wfΞ (idElimMotiveScons2Red Vx VΓext Vσρ Ryy' Ree')).
  Qed.

  Lemma idElimMotiveTyping {Γ Γ' l A A' x x' P P'}
    (VΓ : [||-v Γ ≅ Γ']) (VA : [_ ||-v<l> A ≅ A' | VΓ]) (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x') (VP : [_ ||-v<l> P ≅ P' | VΓext])
    {Δ} (wfΔ : [|- Δ]) {σ σ'} (Vσσ' : [_ ||-v σ ≅ σ' : _ | VΓ | wfΔ]) :
    [× [Δ ,, A[σ] ,, tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0) |- P[up_term_term (up_term_term σ)]],
       [Δ ,, A'[σ'] ,, tId A'[σ']⟨@wk1 Δ A'[σ']⟩ x'[σ']⟨@wk1 Δ A'[σ']⟩ (tRel 0)
          |- P'[up_term_term (up_term_term σ')]] &
       [Δ ,, A[σ] ,, tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0)
          |- P[up_term_term (up_term_term σ)] ≅ P'[up_term_term (up_term_term σ')]]].
  Proof.
    pose proof (Vuu0 := liftSubst' (idElimMotiveCtxIdValid VΓ VA Vx) (liftSubst' VA Vσσ')).
    set (wfΔ' := wfc_cons _ _) in Vuu0.
    epose proof (Vuu := irrelevanceSubst _ VΓext _ wfΔ' Vuu0).
    pose proof (RPuu := validTyExt VP _ Vuu).
    split.
    - erewrite idElimMotive_Idsubst_eq; exact (escape RPuu).
    - erewrite idElimMotive_Idsubst_eq.
      pose (t := idElimMotiveCtxIdValid _ (symValidTy' VA) (symValidTm' Vx)).
      pose proof (Vuu1 := liftSubst' t (liftSubst' (symValidTy' VA) (symSubst _ _ _ wfΔ Vσσ'))).
      set (wfΔ'' := wfc_cons _ _) in Vuu1.
      now unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuu1))).
    - erewrite idElimMotive_Idsubst_eq; exact (escapeEq RPuu).
  Qed.

  Lemma IdElimValid {Γ Γ' l A A' x x' P P' hr hr' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (VIdxx := (IdValid VΓ VA Vx Vx))
    (VPhr := substIdElimMotive VΓ VA Vx VΓext VP Vx VIdxx (reflAtValid VΓ VA Vx VIdxx))
    (Vhr : [_ ||-v<l> hr ≅ hr' : _ | _ | VPhr ])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> tId A x y ≅ tId A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
    (VPye := substIdElimMotive VΓ VA Vx VΓext VP Vy VId Ve) :
    [_ ||-v<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _ | _ | VPye].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; cbn.
    pose (RA := validTyExt VA wfΔ Vσσ').
    pose proof (validTmExt Vx wfΔ Vσσ') as Rx.
    pose proof (validTmExt Vy wfΔ Vσσ') as Ry.
    pose (RIxx := validTyExt VIdxx wfΔ Vσσ').
    pose (RIxy := validTyExt VId wfΔ Vσσ').
    pose proof (validTmExt Ve wfΔ Vσσ') as Re.
    pose proof (validTmExt Vhr wfΔ Vσσ') as Rhr.
    assert (RP : forall y0 y0' e0 e0' (Ry0 : [RA | Δ ||- y0 ≅ y0' : _])
        (RI0 : [Δ ||-<l> tId A[σ] x[σ] y0 ≅ tId A'[σ'] x'[σ'] y0']) (Re0 : [RI0 | Δ ||- e0 ≅ e0' : _]),
        [Δ ||-<l> P[up_term_term (up_term_term σ)][e0 .: y0..]
          ≅ P'[up_term_term (up_term_term σ')][e0' .: y0'..]]).
    { intros y0 y0' e0 e0' Ry0 RI0 Re0.
      rewrite !subst_upup_scons2.
      exact (validTyExt VP wfΔ (idElimMotiveScons2Red Vx VΓext Vσσ' Ry0 Re0)). }
    pose proof (idElimMotiveWkRed Vx VΓext VP Vσσ') as RPw.
    destruct (idElimMotiveTyping VΓ VA Vx VΓext VP wfΔ Vσσ') as [RP0 RP0' RPP0].
    eapply (irrLREq (RP _ _ _ _ Ry _ Re)); [now rewrite up_twice_subst|].
    refine (idElimCongRed RA Rx RIxx RP0 RP0' RPP0 RP RPw _ Ry RIxy Re).
    eapply irrLREq; [|exact Rhr]; now rewrite <- reflAt_subst, up_twice_subst.
  Qed.

  (** The reduct of J on a Forded reflexivity proof. *)
  Lemma idElimFordValid {Γ l A x P hr y A' x' y' p}
    (VΓ : [||-v Γ])
    (VA : [_ ||-v<l> A | VΓ])
    (Vx : [_ ||-v<l> x : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ A A x x)
    (VP : [_ ||-v<l> P | VΓext])
    (VIdxx := IdValid VΓ VA Vx Vx)
    (VPhr := substIdElimMotive VΓ VA Vx VΓext VP Vx VIdxx (reflAtValid VΓ VA Vx VIdxx))
    (Vhr : [_ ||-v<l> hr : _ | _ | VPhr])
    (Vy : [_ ||-v<l> y : _ | _ | VA])
    (VAA' : [_ ||-v<l> A ≅ A' | VΓ])
    (Vxx' : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vyy' : [_ ||-v<l> y ≅ y' : _ | _ | VA])
    (VE : [_ ||-v<l> tPrf (tEq A x y) | VΓ])
    (Vp : [_ ||-v<l> p : _ | _ | VE])
    (VId := IdValid VΓ VA Vx Vy)
    (Vrfl := reflValid VΓ VA VAA' VAA' Vxx' Vxx' Vyy' Vyy' VE Vp Vp VId)
    (VPye := substIdElimMotive VΓ VA Vx VΓext VP Vy VId Vrfl) :
    [_ ||-v<l> idElimFord A x P hr y A' x' y' p : _ | _ | VPye].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite !idElimFord_subst.
    pose (RA := validTyExt VA wfΔ Vσσ').
    pose proof (validTmExt Vx wfΔ Vσσ') as Rx.
    pose proof (validTmExt Vy wfΔ Vσσ') as Ry.
    pose (RIxx := validTyExt VIdxx wfΔ Vσσ').
    pose (RIxy := validTyExt VId wfΔ Vσσ').
    pose proof (validTmExt Vrfl wfΔ Vσσ') as Re.
    pose proof (validTmExt Vhr wfΔ Vσσ') as Rhr.
    pose (RAA' := validTyExt VAA' wfΔ Vσσ').
    pose proof (validTmExt Vxx' wfΔ Vσσ') as Rz'.
    pose proof (validTmExt Vyy' wfΔ Vσσ') as Rw'.
    pose proof (escapeTm _ (validTmExt Vp wfΔ Vσσ')) as (hq & hqR & _).
    cbn in hq, hqR.
    pose proof (eqPrfConv RAA' (fst (irrLR RA RAA' _ _) Rz') (fst (irrLR RA RAA' _ _) Rw')) as cP.
    assert (RP : forall y0 y0' e0 e0' (Ry0 : [RA | Δ ||- y0 ≅ y0' : _])
        (RI0 : [Δ ||-<l> tId A[σ] x[σ] y0 ≅ tId A[σ'] x[σ'] y0']) (Re0 : [RI0 | Δ ||- e0 ≅ e0' : _]),
        [Δ ||-<l> P[up_term_term (up_term_term σ)][e0 .: y0..]
          ≅ P[up_term_term (up_term_term σ')][e0' .: y0'..]]).
    { intros y0 y0' e0 e0' Ry0 RI0 Re0.
      rewrite !subst_upup_scons2.
      exact (validTyExt VP wfΔ (idElimMotiveScons2Red Vx VΓext Vσσ' Ry0 Re0)). }
    pose proof (idElimMotiveWkRed Vx VΓext VP Vσσ') as RPw.
    eapply (irrLREq (RP _ _ _ _ Ry _ Re)); [now rewrite up_twice_subst|].
    refine (idElimFordCongRed RA Rx RIxx RP RPw _ Ry RIxy Re
      (escape (urefl RAA')) (escapeEq RAA') Rz' Rw' hq hqR (ty_conv hqR cP)).
    eapply irrLREq; [|exact Rhr]; now rewrite <- reflAt_subst, up_twice_subst.
  Qed.

  Lemma IdElimReflValid {Γ l A x P hr y A' x' y' p}
    (VΓ : [||-v Γ])
    (VA : [_ ||-v<l> A | VΓ])
    (Vx : [_ ||-v<l> x : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ A A x x)
    (VP : [_ ||-v<l> P | VΓext])
    (VIdxx := IdValid VΓ VA Vx Vx)
    (VPhr := substIdElimMotive VΓ VA Vx VΓext VP Vx VIdxx (reflAtValid VΓ VA Vx VIdxx))
    (Vhr : [_ ||-v<l> hr : _ | _ | VPhr])
    (Vy : [_ ||-v<l> y : _ | _ | VA])
    (VAA' : [_ ||-v<l> A ≅ A' | VΓ])
    (Vxx' : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vyy' : [_ ||-v<l> y ≅ y' : _ | _ | VA])
    (VE : [_ ||-v<l> tPrf (tEq A x y) | VΓ])
    (Vp : [_ ||-v<l> p : _ | _ | VE])
    (VId := IdValid VΓ VA Vx Vy)
    (Vrfl := reflValid VΓ VA VAA' VAA' Vxx' Vxx' Vyy' Vyy' VE Vp Vp VId)
    (VPye := substIdElimMotive VΓ VA Vx VΓext VP Vy VId Vrfl) :
    [_ ||-v<l> tIdElim A x P hr y (tRefl A' x' y' p) ≅ idElimFord A x P hr y A' x' y' p : _ | _ | VPye].
  Proof.
    eapply redSubstValid; [|exact (idElimFordValid VΓ VA Vx VΓext VP Vhr Vy VAA' Vxx' Vyy' VE Vp)].
    constructor; intros Δ wfΔ σ σ' Vσσ'.
    rewrite idElimFord_subst; cbn; rewrite <- up_twice_subst.
    destruct (idElimMotiveTyping VΓ VA Vx VΓext VP wfΔ Vσσ') as [RP0 _ _].
    pose (RAl := validTyExt VA wfΔ (lrefl Vσσ')).
    pose (RAA' := validTyExt VAA' wfΔ (lrefl Vσσ')).
    pose proof (escapeTm _ (validTmExt Vx wfΔ (lrefl Vσσ'))) as (hx & _ & _).
    pose proof (escapeTm _ (validTmExt Vy wfΔ (lrefl Vσσ'))) as (hy & _ & _).
    pose proof (escapeTm _ (validTmExt Vxx' wfΔ (lrefl Vσσ'))) as (_ & hx' & cx).
    pose proof (escapeTm _ (validTmExt Vyy' wfΔ (lrefl Vσσ'))) as (_ & hy' & cy).
    pose proof (escapeTm _ (validTmExt Vp wfΔ (lrefl Vσσ'))) as (hp & _ & _).
    pose proof (escapeTm _ (validTmExt Vhr wfΔ (lrefl Vσσ'))) as (hhr & _ & _).
    cbn in hp.
    rewrite <- up_twice_subst, reflAt_subst in hhr.
    exact (redtm_idElimRefl (escape RAl) hx RP0 hhr hy (escape (urefl RAA')) hx' hy' (escapeEq RAA') cx cy hp).
  Qed.

End Id.




