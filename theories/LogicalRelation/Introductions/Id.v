From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe PropConn EqTyRed CastRed.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IdRed.
  Context `{GenericTypingProperties}.

  (** The propositions [Eq] at two reducibly related types and endpoints are convertible
      (stage OB): the generic interface has no congruence rule for [tEq], so this goes through the
      reducibility of [tEq] ([eqRedLR]). *)
  Lemma eqPrfConv {Γ l A A' x x' y y'} (RA : [Γ ||-<l> A ≅ A']) :
    [RA | Γ ||- x ≅ x' : _] -> [RA | Γ ||- y ≅ y' : _] ->
    [Γ |- tPrf (tEq A x y) ≅ tPrf (tEq A' x' y')].
  Proof.
    intros Rx Ry; destruct (escapeProp (eqRedLR RA _ _ _ _ Rx Ry)) as (_ & _ & c).
    exact (convty_term (convtm_prf c)).
  Qed.

  Lemma IdRed0 {Γ l A A' t t' u u'} (RA : [Γ ||-<l> A ≅ A']) :
      [RA | Γ ||- t ≅ t' : _] ->
      [RA | Γ ||- u ≅ u' : _] ->
      [Γ ||-Id<l> tId A t u ≅ tId A' t' u'].
  Proof.
    intros Rt Ru; exists A A' t t' u u' RA; tea.
    1,2: eapply redtywf_refl; escape; gtyping.
    1: escape; gtyping.
    1: typeclasses eauto.
    exact (eqPrfConv RA Rt Ru).
  Defined.

  Lemma IdRed {Γ l A A' t t' u u'} (RA : [Γ ||-<l> A ≅ A']) :
      [RA | Γ ||- t ≅ t' : _] ->
      [RA | Γ ||- u ≅ u' : _] ->
      [Γ ||-<l> tId A t u ≅ tId A' t' u'].
  Proof. intros; apply LRId'; now eapply IdRed0. Defined.


  Lemma IdCongRedU@{i j k l} {Γ l A A' t t' u u'}
      (RU : [LogRel@{i j k l} l | Γ ||- U ≅ U])
      (RU' := invLRU RU)
      (RA : [LogRel@{i j k l} (URedTy.level RU') | Γ ||- A ≅ A']) :
    [RU | _ ||- A ≅ A' : U] ->
    [RA | _ ||- t ≅ t' : _] ->
    [RA | _ ||- u ≅ u' : _] ->
    [RU | _ ||- tId A t u ≅ tId A' t' u' : U].
  Proof.
    intros RAU Rtt' Ruu'.
    enough [LRU_ RU' | _ ||- tId A t u ≅ tId A' t' u': U] by now eapply irrLREq.
    escape.
    unshelve eexists {| URedTm.te := tId A t u |} {| URedTm.te := tId A' t' u' |}; cbn.
    2,4: constructor.
    1,2: eapply redtmwf_refl.
    1-3: gtyping.
    unshelve eapply redTyRecBwd, IdRed.
    1: now eapply cumLR.
    all: now eapply irrLR.
  Qed.


(** ** Reflexivity proofs (Forded, stage OB) *)

(** A reflexivity proof whose parameters are those of the identity type on the left, related to a
    reflexivity proof whose type parameter is only convertible to them.  The proof on the right is
    typed at the parameters on the left and at its own. *)
Lemma reflCongRed0 {Γ l A A0 A' B x x' y y' p p'}
  (RA : [Γ ||-<l> A ≅ A0])
  (wfA' : [Γ |- A'])
  (eqA : [Γ |- A ≅ A'])
  (Rxx : [RA | _ ||- x ≅ x' : _])
  (Ryy : [RA | _ ||- y ≅ y' : _])
  (hp : [Γ |- p : tPrf (tEq A x y)])
  (hp'L : [Γ |- p' : tPrf (tEq A x y)])
  (hp' : [Γ |- p' : tPrf (tEq A' x' y')])
  (RIA : [Γ ||-<l> tId A x y ≅ B]) :
  [RIA | _ ||- tRefl A x y p ≅ tRefl A' x' y' p' : _].
Proof.
  set (RIA' := normRedIdl (invLRId RIA)).
  enough [LRId' RIA' | _ ||- tRefl A x y p ≅ tRefl A' x' y' p' : _] by now eapply irrLREq.
  pose proof (escape RA) as hA.
  pose proof (escapeTm _ Rxx) as (hx & hx0 & cx).
  pose proof (escapeTm _ Ryy) as (hy & hy0 & cy).
  assert (hx' : [Γ |- x' : A']) by (eapply ty_conv; [exact hx0|exact eqA]).
  assert (hy' : [Γ |- y' : A']) by (eapply ty_conv; [exact hy0|exact eqA]).
  pose proof (ty_refl hA hx hy hp) as hrL.
  assert (hrR : [Γ |- tRefl A' x' y' p' : tId A x y]).
  { eapply ty_conv; [exact (ty_refl wfA' hx' hy' hp')|symmetry].
    exact (convty_Id eqA cx cy). }
  exists (tRefl A x y p) (tRefl A' x' y' p'); cbn.
  - exact (redtmwf_refl hrL).
  - exact (redtmwf_refl hrR).
  - exact (convtm_refl eqA cx cy hp hp').
  - eapply IdRedTmEq.reflReq; cbn; tea.
    1: now eapply lrefl.
    all: eapply (fst (irrLR RA _ _ _)).
    all: first [exact Rxx|exact Ryy|exact (lrefl Rxx)|exact (lrefl Ryy)].
Qed.

Lemma reflAtCongRed {Γ l A A' x x'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx : [RA | _ ||- x ≅ x' : _])
  (RIA : [Γ ||-<l> tId A x x ≅ tId A' x' x']) :
  [RIA | _ ||- reflAt A x ≅ reflAt A' x' : _].
Proof.
  pose proof (escape RA) as hA; pose proof (escape (urefl RA)) as hA'.
  pose proof (escapeEq RA) as cA.
  pose proof (escapeTm _ Rxx) as (hx & hx0 & _).
  assert (hx' : [Γ |- x' : A']) by (eapply ty_conv; [exact hx0|exact cA]).
  pose proof (eqPrfConv RA Rxx Rxx) as cP.
  pose proof (ty_eqrefl hA' hx') as hp'.
  unfold reflAt; eapply reflCongRed0; tea.
  all: first [exact (ty_eqrefl hA hx) | eapply ty_conv; [exact hp'|symmetry; exact cP]].
Qed.

(** Two reflexivity proofs whose parameters are each only related to those of the identity type:
    the general form of [reflCongRed0], used for the validity of reflexivity proofs (whose
    parameters are substituted independently) and of the casts between identity types. *)
Lemma reflCongRedGen {Γ l A A0 C B B' x y z z' w w' q q'}
  (RA : [Γ ||-<l> A ≅ A0])
  (wfB : [Γ |- B]) (wfB' : [Γ |- B'])
  (cB : [Γ |- A ≅ B]) (cB' : [Γ |- A ≅ B'])
  (Rz : [RA | _ ||- x ≅ z : _]) (Rz' : [RA | _ ||- x ≅ z' : _])
  (Rw : [RA | _ ||- y ≅ w : _]) (Rw' : [RA | _ ||- y ≅ w' : _])
  (hq : [Γ |- q : tPrf (tEq A x y)]) (hq' : [Γ |- q' : tPrf (tEq A x y)])
  (hqo : [Γ |- q : tPrf (tEq B z w)]) (hqo' : [Γ |- q' : tPrf (tEq B' z' w')])
  (RIA : [Γ ||-<l> tId A x y ≅ C]) :
  [RIA | _ ||- tRefl B z w q ≅ tRefl B' z' w' q' : _].
Proof.
  set (RIA' := normRedIdl (invLRId RIA)).
  enough [LRId' RIA' | _ ||- tRefl B z w q ≅ tRefl B' z' w' q' : _] by now eapply irrLREq.
  pose proof (escape RA) as hA.
  pose proof (escapeTm _ Rz) as (hx & hz0 & cxz).
  pose proof (escapeTm _ Rz') as (_ & hz0' & cxz').
  pose proof (escapeTm _ Rw) as (hy & hw0 & cyw).
  pose proof (escapeTm _ Rw') as (_ & hw0' & cyw').
  assert (hz : [Γ |- z : B]) by (eapply ty_conv; [exact hz0|exact cB]).
  assert (hz' : [Γ |- z' : B']) by (eapply ty_conv; [exact hz0'|exact cB']).
  assert (hw : [Γ |- w : B]) by (eapply ty_conv; [exact hw0|exact cB]).
  assert (hw' : [Γ |- w' : B']) by (eapply ty_conv; [exact hw0'|exact cB']).
  assert (czz : [Γ |- z ≅ z' : A]) by (etransitivity; [symmetry; exact cxz|exact cxz']).
  assert (cww : [Γ |- w ≅ w' : A]) by (etransitivity; [symmetry; exact cyw|exact cyw']).
  assert (cBB' : [Γ |- B ≅ B']) by (etransitivity; [symmetry; exact cB|exact cB']).
  assert (cIdB : [Γ |- tId B z w ≅ tId A x y]) by (symmetry; exact (convty_Id cB cxz cyw)).
  assert (cIdB' : [Γ |- tId B' z' w' ≅ tId A x y]) by (symmetry; exact (convty_Id cB' cxz' cyw')).
  pose proof (ty_conv (ty_refl wfB hz hw hqo) cIdB) as hrL.
  pose proof (ty_conv (ty_refl wfB' hz' hw' hqo') cIdB') as hrR.
  exists (tRefl B z w q) (tRefl B' z' w' q'); cbn.
  - exact (redtmwf_refl hrL).
  - exact (redtmwf_refl hrR).
  - eapply convtm_conv; [|exact cIdB].
    eapply convtm_refl; tea; eapply convtm_conv; tea.
  - eapply IdRedTmEq.reflReq; cbn; tea.
    all: eapply (fst (irrLR RA _ _ _)); assumption.
Qed.

(** ** J on a Forded reflexivity proof *)

Lemma wk1_scons2 {Γ B} P e y :
  P[e .: (y .: ((@wk1 Γ B) >> tRel))] = P[e .: (y .: (↑ >> tRel))].
Proof.
  apply ext_term; intros [|[|n]]; cbn; try reflexivity.
  unfold funcomp; f_equal; apply (@wk1_ren Γ B).
Qed.

Lemma wk2_scons2 {Γ A C} P e y :
  P[e .: (y .: ((wk_step C (@wk1 Γ A)) >> tRel))] = P[e .: (y .: (↑ >> (↑ >> tRel)))].
Proof.
  apply ext_term; intros [|[|n]]; cbn; try reflexivity.
  unfold funcomp; f_equal; cbn; unfold funcomp; now rewrite wk_to_ren_id.
Qed.

Lemma wk2_ren_on {Γ A C} t : t⟨wk_step C (@wk1 Γ A)⟩ = t⟨↑⟩⟨↑⟩.
Proof. now rewrite <- wk_step_wk1, !wk1_ren_on. Qed.

(** The proof in the reduct of J on a Forded reflexivity proof is well typed when the motive is
    reducible at every weakening ([gobs_idElimProof] needs it in three extended contexts). *)
Lemma idElimProofTy {Γ l A A' x x' P P' y q}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx' : [RA | _ ||- x ≅ x' : _])
  (RPw : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) y y' e e'
    (RAρ : [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩])
    (Ryy' : [RAρ | Δ ||- y ≅ y' : _])
    (RIAxy : [Δ ||-<l> tId A⟨ρ⟩ x⟨ρ⟩ y ≅ tId A'⟨ρ⟩ x'⟨ρ⟩ y'])
    (Ree' : [RIAxy | Δ ||- e ≅ e' : _]),
    [Δ ||-<l> P[e .: (y .: (ρ >> tRel))] ≅ P'[e' .: (y' .: (ρ >> tRel))]])
  (Ryy : [RA | _ ||- y ≅ y : _])
  (hq : [Γ |- q : tPrf (tEq A x y)])
  (hX : [Γ |- P[(reflAt A x) .: x..]]) :
  [Γ |- idElimProof A x P y q : tPrf (tEqTy P[(reflAt A x) .: x..] P[(tRefl A x y q) .: y..])].
Proof.
  pose proof (escape RA) as hA.
  assert (hΓ : [|- Γ]) by exact (wfc_wft hA).
  pose proof (escapeTm _ Rxx') as (hx & _ & _).
  pose proof (escapeTm _ Ryy) as (hy & _ & _).
  pose (KA := wkLR _ _ _ RA).
  (* the same motive on both sides, at one index *)
  assert (RPL : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) z e e'
    (Rz : [wkRed KA ρ wfΔ | Δ ||- z ≅ z : _])
    (RIA : [Δ ||-<l> tId A⟨ρ⟩ x⟨ρ⟩ z ≅ tId A'⟨ρ⟩ x'⟨ρ⟩ z])
    (Ree' : [RIA | Δ ||- e ≅ e' : _]),
    [Δ ||-<l> P[e .: (z .: (ρ >> tRel))] ≅ P[e' .: (z .: (ρ >> tRel))]]).
  { intros Δ ρ wfΔ z e e' Rz RIA Ree'.
    etransitivity; [exact (RPw Δ ρ wfΔ z z e e' _ Rz RIA Ree')|symmetry].
    exact (RPw Δ ρ wfΔ z z e' e' _ Rz RIA (urefl Ree')). }
  (* the motive over [z : A] and a proof of [Eq A x z] *)
  assert (hE1 : [Γ,, A |- tEq A⟨↑⟩ x⟨↑⟩ (tRel 0) : tProp])
    by exact (ty_eq (wft_wk1 hA hA) (gobs_wk1 hA hx) (ty_var0 hA)).
  pose proof (gobs_wft_prf hE1) as hC1.
  assert (hΓA : [|- Γ,, A]) by (apply wfc_cons; [exact hΓ|exact hA]).
  assert (hΓ1 : [|- Γ,, A,, tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0))]) by (apply wfc_cons; [exact hΓA|exact hC1]).
  pose (ρ1 := wk_step (tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0))) (@wk1 Γ A)).
  pose (RA1 := wkRed KA ρ1 hΓ1).
  assert (hv1 : [Γ,, A,, tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0)) |- tRel 1 : A⟨ρ1⟩]).
  { unfold ρ1; rewrite wk2_ren_on; exact (gobs_wk1 hC1 (ty_var0 hA)). }
  pose proof (neuTerm RA1 (n := tRel 1) hv1 (convneu_var hv1)) as Rv1.
  pose proof (wkRedTm KA ρ1 hΓ1 Rxx') as Rx1.
  pose (RId1 := IdRed RA1 Rx1 Rv1).
  assert (hp1 : [Γ,, A,, tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0)) |- tRel 0 : tPrf (tEq A⟨ρ1⟩ x⟨ρ1⟩ (tRel 1))]).
  { unfold ρ1; rewrite !wk2_ren_on; exact (ty_var0 hC1). }
  pose proof (reflCongRed0 RA1 (escape RA1) (lrefl (escapeEq RA1)) (lrefl Rx1) Rv1 hp1 hp1 hp1 RId1)
    as Re1.
  pose proof (escape (RPL _ ρ1 hΓ1 _ _ _ Rv1 RId1 Re1)) as hY.
  unfold ρ1 in hY; rewrite wk2_scons2, !wk2_ren_on in hY.
  (* the motive over a proof of [Eq A x y] *)
  pose proof (gobs_wft_prf (ty_eq hA hx hy)) as hC2.
  assert (hΓ2 : [|- Γ,, tPrf (tEq A x y)]) by (apply wfc_cons; [exact hΓ|exact hC2]).
  pose (ρ2 := @wk1 Γ (tPrf (tEq A x y))).
  pose (RA2 := wkRed KA ρ2 hΓ2).
  pose proof (wkRedTm KA ρ2 hΓ2 Rxx') as Rx2.
  pose proof (wkRedTm KA ρ2 hΓ2 Ryy) as Ry2.
  pose (RId2 := IdRed RA2 Rx2 Ry2).
  assert (hp2 : [Γ,, tPrf (tEq A x y) |- tRel 0 : tPrf (tEq A⟨ρ2⟩ x⟨ρ2⟩ y⟨ρ2⟩)]).
  { unfold ρ2; rewrite !wk1_ren_on; exact (ty_var0 hC2). }
  pose proof (reflCongRed0 RA2 (escape RA2) (lrefl (escapeEq RA2)) (lrefl Rx2) Ry2 hp2 hp2 hp2 RId2)
    as Re2.
  pose proof (escape (RPL _ ρ2 hΓ2 _ _ _ Ry2 RId2 Re2)) as hZ.
  unfold ρ2 in hZ; rewrite wk1_scons2, !wk1_ren_on in hZ.
  (* the motive at [x], at the two proofs of [Eq A x x] *)
  pose proof (gobs_wft_prf (ty_eq hA hx hx)) as hC3.
  assert (hΓ3 : [|- Γ,, tPrf (tEq A x x)]) by (apply wfc_cons; [exact hΓ|exact hC3]).
  pose (ρ3 := @wk1 Γ (tPrf (tEq A x x))).
  pose (RA3 := wkRed KA ρ3 hΓ3).
  pose proof (wkRedTm KA ρ3 hΓ3 Rxx') as Rx3.
  pose proof (wkRedTm KA ρ3 hΓ3 (lrefl Rxx')) as Rxl3.
  pose (RId3 := IdRed RA3 Rx3 Rxl3).
  pose proof (escapeTm _ Rxl3) as (hx3 & _ & _).
  pose proof (ty_eqrefl (escape RA3) hx3) as hpa.
  assert (hpb : [Γ,, tPrf (tEq A x x) |- tRel 0 : tPrf (tEq A⟨ρ3⟩ x⟨ρ3⟩ x⟨ρ3⟩)]).
  { unfold ρ3; rewrite !wk1_ren_on; exact (ty_var0 hC3). }
  pose proof (reflCongRed0 RA3 (escape RA3) (lrefl (escapeEq RA3)) Rxl3 Rxl3 hpa hpb hpb RId3)
    as Re3.
  pose proof (RPL _ ρ3 hΓ3 _ _ _ Rxl3 RId3 Re3) as RY3.
  destruct (escapeProp (eqTyRedLR _ _ _ _ _ (lrefl RY3) RY3)) as (_ & _ & c3).
  unfold ρ3 in c3; rewrite !wk1_scons2, !wk1_ren_on in c3.
  apply gobs_idElimProof; tea.
  - rewrite (idElim_eqPr P (reflAt A x) x); exact c3.
  - exact (lrefl (eqPrfConv RA Rxx' Rxx')).
Qed.

(** The reduct of J on two related Forded reflexivity proofs: casts of the refl cases along the
    motive.  The reflexivity proof on the right is described by the data of [IdPropEq.reflReq]. *)
Lemma idElimFordCongRed {Γ l A A' x x' P P' hr hr' y y' B z w B' z' w' q q'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx' : [RA | _ ||- x ≅ x' : _])
  (RIAxx : [Γ ||-<l> tId A x x ≅ tId A' x' x'])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _])
    {RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y']}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..]])
  (RPw : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) y y' e e'
    (RAρ : [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩])
    (Ryy' : [RAρ | Δ ||- y ≅ y' : _])
    (RIAxy : [Δ ||-<l> tId A⟨ρ⟩ x⟨ρ⟩ y ≅ tId A'⟨ρ⟩ x'⟨ρ⟩ y'])
    (Ree' : [RIAxy | Δ ||- e ≅ e' : _]),
    [Δ ||-<l> P[e .: (y .: (ρ >> tRel))] ≅ P'[e' .: (y' .: (ρ >> tRel))]])
  (Rrfl := (reflAtCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _])
  (Ryy' : [RA | _ ||- y ≅ y' : _])
  (RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y'])
  (Ree' : [RIAxy | _ ||- tRefl B z w q ≅ tRefl B' z' w' q' : _])
  (hB' : [Γ |- B']) (cB' : [Γ |- A ≅ B'])
  (Rz'A : [RA | Γ ||- x ≅ z' : _]) (Rw'A : [RA | Γ ||- y ≅ w' : _])
  (hq : [Γ |- q : tPrf (tEq A x y)]) (hqR : [Γ |- q' : tPrf (tEq A x y)])
  (hqo' : [Γ |- q' : tPrf (tEq B' z' w')]) :
  [RP Ryy' Ree' | _ ||- idElimFord A x P hr y B z w q ≅ idElimFord A' x' P' hr' y' B' z' w' q' : _].
Proof.
  pose (RX := RP _ _ _ _ Rxx' _ Rrfl).
  pose (RC := RP _ _ _ _ Ryy' _ Ree').
  pose proof (escape RA) as hA; pose proof (escape (urefl RA)) as hA'.
  pose proof (escapeEq RA) as cA.
  pose proof (escapeTm _ Rxx') as (hx & hx0 & _).
  pose proof (escapeTm _ Ryy') as (hy & hy0 & _).
  assert (hx' : [Γ |- x' : A']) by (eapply ty_conv; [exact hx0|exact cA]).
  assert (hy' : [Γ |- y' : A']) by (eapply ty_conv; [exact hy0|exact cA]).
  pose proof (eqPrfConv RA Rxx' Ryy') as cP.
  assert (hq'R : [Γ |- q' : tPrf (tEq A' x' y')]) by (eapply ty_conv; [exact hqR|exact cP]).
  (* the reflexivity proofs at the parameters of J *)
  pose proof (reflCongRed0 RA hA' cA Rxx' Ryy' hq hqR hq'R RIAxy) as Rr1.
  pose proof (reflCongRed0 RA hB' cB' Rz'A Rw'A hq hqR hqo' RIAxy) as Rr2.
  pose proof (RP _ _ _ _ Ryy' _ Rr2) as R1.
  pose proof (RP _ _ _ _ Ryy' _ Rr1) as R3.
  assert (RYL : [Γ ||-<l> P[(tRefl A x y q) .: y..] ≅ P[(tRefl B z w q) .: y..]])
    by (etransitivity; [exact R1|symmetry; exact RC]).
  assert (RYR : [Γ ||-<l> P'[(tRefl A' x' y' q') .: y'..] ≅ P'[(tRefl B' z' w' q') .: y'..]])
    by (etransitivity; [symmetry; exact R3|exact R1]).
  (* the proofs in the two casts *)
  pose proof (escape RX) as hX; pose proof (escape (urefl RX)) as hX'.
  pose proof (idElimProofTy RA Rxx' RPw (lrefl Ryy') hq hX) as he0.
  assert (RA' : [Γ ||-<l> A' ≅ A]) by (symmetry; exact RA).
  assert (Rx'x : [RA' | Γ ||- x' ≅ x : _]) by (symmetry; exact (irrLRSym RA RA' Rxx')).
  pose proof (irrLRSym RA RA' (urefl Ryy')) as Ry'y'.
  assert (RPwS : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) y0 y0' e0 e0'
    (RAρ : [Δ ||-<l> A'⟨ρ⟩ ≅ A⟨ρ⟩])
    (Ry0 : [RAρ | Δ ||- y0 ≅ y0' : _])
    (RI0 : [Δ ||-<l> tId A'⟨ρ⟩ x'⟨ρ⟩ y0 ≅ tId A⟨ρ⟩ x⟨ρ⟩ y0'])
    (Re0 : [RI0 | Δ ||- e0 ≅ e0' : _]),
    [Δ ||-<l> P'[e0 .: (y0 .: (ρ >> tRel))] ≅ P[e0' .: (y0' .: (ρ >> tRel))]]).
  { intros Δ ρ wfΔ y0 y0' e0 e0' RAρ Ry0 RI0 Re0.
    assert (RAρ' : [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]) by (symmetry; exact RAρ).
    assert (RI0' : [Δ ||-<l> tId A⟨ρ⟩ x⟨ρ⟩ y0' ≅ tId A'⟨ρ⟩ x'⟨ρ⟩ y0]) by (symmetry; exact RI0).
    symmetry.
    exact (RPw Δ ρ wfΔ y0' y0 e0' e0 RAρ' (symmetry (irrLRSym RAρ RAρ' Ry0)) RI0'
      (symmetry (irrLRSym RI0 RI0' Re0))). }
  pose proof (idElimProofTy RA' Rx'x RPwS Ry'y' hq'R hX') as he0'.
  destruct (escapeProp (eqTyRedLR _ _ _ _ _ (lrefl RX) RYL)) as (_ & _ & cL).
  destruct (escapeProp (eqTyRedLR _ _ _ _ _ (urefl RX) RYR)) as (_ & _ & cR).
  assert (he : [Γ |- idElimProof A x P y q
    : tPrf (tEqTy P[(reflAt A x) .: x..] P[(tRefl B z w q) .: y..])])
    by (eapply ty_conv; [exact he0|exact (convty_term (convtm_prf cL))]).
  assert (he' : [Γ |- idElimProof A' x' P' y' q'
    : tPrf (tEqTy P'[(reflAt A' x') .: x'..] P'[(tRefl B' z' w' q') .: y'..])])
    by (eapply ty_conv; [exact he0'|exact (convty_term (convtm_prf cR))]).
  exact (castRed RX RC _ _ _ _ he he' Rhrhr').
Qed.

Lemma idElimPropCongRed {Γ l A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx' : [RA | _ ||- x ≅ x' : _])
  (RIAxx : [Γ ||-<l> tId A x x ≅ tId A' x' x'])
  (RP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P])
  (RP0' : [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'])
  (RPP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _])
    {RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y']}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..]])
  (RPw : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) y y' e e'
    (RAρ : [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩])
    (Ryy' : [RAρ | Δ ||- y ≅ y' : _])
    (RIAxy : [Δ ||-<l> tId A⟨ρ⟩ x⟨ρ⟩ y ≅ tId A'⟨ρ⟩ x'⟨ρ⟩ y'])
    (Ree' : [RIAxy | Δ ||- e ≅ e' : _]),
    [Δ ||-<l> P[e .: (y .: (ρ >> tRel))] ≅ P'[e' .: (y' .: (ρ >> tRel))]])
  (Rrfl := (reflAtCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _])
  (Ryy' : [RA | _ ||- y ≅ y' : _])
  (RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y'])
  (Ree' : [RIAxy | _ ||- e ≅ e' : _])
  (Pee' : IdPropEq (normRedId RIAxy) e e') :
  [RP Ryy' Ree' | _ ||- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _].
Proof.
  pose (RX := RP _ _ _ _ Rxx' _ Rrfl).
  pose (RC := RP _ _ _ _ Ryy' _ Ree').
  destruct Pee' as [B B' z z' w w' q q' hB hB' hz hz' hw hw' hq hqR hqo hqo' cB cB' Rz Rz' Rw Rw'
    |n n' r]; cbn in *.
  - pose proof (escape RA) as hA; pose proof (escape (urefl RA)) as hA'.
    pose proof (escapeEq RA) as cA.
    assert (RzA : [RA | Γ ||- x ≅ z : _]) by exact (fst (irrLR _ RA _ _) Rz).
    assert (Rz'A : [RA | Γ ||- x ≅ z' : _]) by exact (fst (irrLR _ RA _ _) Rz').
    assert (RwA : [RA | Γ ||- y ≅ w : _]) by exact (fst (irrLR _ RA _ _) Rw).
    assert (Rw'A : [RA | Γ ||- y ≅ w' : _]) by exact (fst (irrLR _ RA _ _) Rw').
    pose proof (escapeTm _ Rxx') as (hx & hx0 & _).
    pose proof (escapeTm _ Ryy') as (hy & hy0 & _).
    assert (hx' : [Γ |- x' : A']) by (eapply ty_conv; [exact hx0|exact cA]).
    assert (hy' : [Γ |- y' : A']) by (eapply ty_conv; [exact hy0|exact cA]).
    pose proof (eqPrfConv RA Rxx' Ryy') as cP.
    assert (hq'R : [Γ |- q' : tPrf (tEq A' x' y')]) by (eapply ty_conv; [exact hqR|exact cP]).
    pose proof (idElimFordCongRed RA Rxx' RIAxx RP RPw Rhrhr' Ryy' RIAxy Ree' hB' cB' Rz'A Rw'A
      hq hqR hqo') as Rcast.
    (* the two reductions *)
    pose proof (escapeTm _ Rhrhr') as (hhr & hhr0 & _).
    assert (hhr' : [Γ |- hr' : P'[(reflAt A' x') .: x'..]])
      by (eapply ty_conv; [exact hhr0|exact (escapeEq RX)]).
    pose proof (escapeTm _ RzA) as (_ & _ & cz).
    pose proof (escapeTm _ RwA) as (_ & _ & cw).
    assert (Rz'' : [RA | Γ ||- x' ≅ z' : _]) by (etransitivity; [symmetry; exact Rxx'|exact Rz'A]).
    assert (Rw'' : [RA | Γ ||- y' ≅ w' : _]) by (etransitivity; [symmetry; exact Ryy'|exact Rw'A]).
    pose proof (escapeTm _ Rz'') as (_ & _ & cz').
    pose proof (escapeTm _ Rw'') as (_ & _ & cw').
    assert (cAB' : [Γ |- A' ≅ B']) by (etransitivity; [symmetry; exact cA|exact cB']).
    eapply redSubstTmEq; [exact Rcast| |].
    + exact (redtm_idElimRefl hA hx RP0 hhr hy hB
        (ty_conv hz (symmetry cB)) (ty_conv hw (symmetry cB)) cB cz cw hq).
    + exact (redtm_idElimRefl hA' hx' RP0' hhr' hy' hB'
        (ty_conv hz' (symmetry cAB')) (ty_conv hw' (symmetry cAB')) cAB'
        (convtm_conv cz' cA) (convtm_conv cw' cA) hq'R).
  - escape.
    eapply reflectLR.
    + now eapply ty_IdElim.
    + eapply ty_conv; [|symmetry; tea].
      eapply ty_IdElim; tea.
      all: eapply ty_conv; tea.
    + eapply convneu_IdElim; tea.
      destruct r; now cbn in *.
Qed.


Lemma idElimCongRed {Γ l A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx' : [RA | _ ||- x ≅ x' : _])
  (RIAxx : [Γ ||-<l> tId A x x ≅ tId A' x' x'])
  (RP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P])
  (RP0' : [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'])
  (RPP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _])
    {RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y']}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..]])
  (RPw : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) y y' e e'
    (RAρ : [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩])
    (Ryy' : [RAρ | Δ ||- y ≅ y' : _])
    (RIAxy : [Δ ||-<l> tId A⟨ρ⟩ x⟨ρ⟩ y ≅ tId A'⟨ρ⟩ x'⟨ρ⟩ y'])
    (Ree' : [RIAxy | Δ ||- e ≅ e' : _]),
    [Δ ||-<l> P[e .: (y .: (ρ >> tRel))] ≅ P'[e' .: (y' .: (ρ >> tRel))]])
  (Rrfl := (reflAtCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _])
  (Ryy' : [RA | _ ||- y ≅ y' : _])
  (RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y'])
  (Ree' : [RIAxy | _ ||- e ≅ e' : _]) :
  [RP Ryy' Ree' | _ ||- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _].
Proof.
  assert (nRee' : [LRId' (normRedId RIAxy) | Γ ||- e ≅ e' : _]) by now eapply irrLREq.
  pose proof (redTmFwd' nRee') as [Rfst Rnf _ _ _].
  pose proof (fst (irrLR _ RIAxy _ _) Rnf) as Rnf'.
  pose proof (idElimPropCongRed (e := IdRedTmEq.nfL nRee') (e' := IdRedTmEq.nfR nRee')
    RA Rxx' RIAxx RP0 RP0' RPP0 RP RPw Rhrhr' Ryy' RIAxy Rnf' (nRee'.(IdRedTmEq.prop))) as Rn.
  eapply redSubstTmEq.
  + eapply irrLRConv; [|exact Rn].
    etransitivity; [|symmetry]; eapply RP; cycle 1; [now eapply lrefl| tea..].
    Unshelve. all: tea.
  + escape; eapply redtm_idElim; tea; eapply tmr_wf_red; exact (whredtmL nRee').(tmred_whnf_red).
  + escape; eapply redtm_idElim; tea.
    1,3: now eapply ty_conv.
    2: eapply redtm_conv; [eapply tmr_wf_red; exact (whredtmR nRee').(tmred_whnf_red)|].
    2: unfold IdRedTy.outTy; cbn; gtyping.
    eapply ty_conv; tea; eapply escapeEq, RP; tea.
Qed.

End IdRed.