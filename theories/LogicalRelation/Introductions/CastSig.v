(** * LogRel.LogicalRelation.Introductions.CastSig: reducibility of casts between Σ types (stage OB).

  A cast between Σ types computes to a pair ([castSig]): its first component casts the first
  projection along the domain, its second one casts the second projection along the codomain.
  The lemma is stated for reducible Σ types in weak-head normal form; [castRedFwd] carries a
  cast lemma from the normal forms back to the types that reduce to them. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Cast CastPi Sigma SigmaW List.
From Stdlib Require Import PeanoNat.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Ltac obs_leaf' := asimpl; rewrite ?rinstInst'_term;
  first [reflexivity
        | (eapply ext_term; intros [|[|n]]; reflexivity)
        | (etransitivity; [|apply instId'_term]; eapply ext_term; intros [|[|n]]; reflexivity)].

(** ** From the weak-head normal forms back to the types *)
Section CastFwd.
Context `{GenericTypingProperties}.

Lemma castRedFwd {Γ l A A' B B' AL AR BL BR}
  (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B'])
  (RA0 : [Γ ||-<l> AL ≅ AR]) (RB0 : [Γ ||-<l> BL ≅ BR]) :
  [Γ |- A :⤳*: AL] -> [Γ |- A' :⤳*: AR] -> [Γ |- B :⤳*: BL] -> [Γ |- B' :⤳*: BR] ->
  isHeadType AL -> isHeadType AR ->
  castRedStmt RA0 RB0 -> castRedStmt RA RB.
Proof.
  intros hA hA' hB hB' wA wA' c e e' t t' he he' Rt.
  pose proof (redwfSubst (lrefl RA0) hA) as RAL.
  pose proof (redwfSubst (urefl RA0) hA') as RAR.
  pose proof (redwfSubst (lrefl RB0) hB) as RBL.
  pose proof (escapeTm _ Rt) as (ht & ht0 & _).
  assert (ht' : [Γ |- t' : A']) by (eapply ty_conv; [exact ht0|exact (escapeEq RA)]).
  pose proof (irrLRConv RAL RA RA0 Rt) as Rt0.
  pose proof (ty_eqTy_whnf_head hA hB wA he) as he0.
  pose proof (ty_eqTy_whnf_head hA' hB' wA' he') as he0'.
  pose proof (c e e' t t' he0 he0' Rt0) as r.
  eapply redSubstTmEq; [exact (irrLRConv (symmetry RBL) RB0 RB r)| |].
  - eapply redtm_cast_whnf; [exact hA|exact (escapeEq RAL)|exact hB|now apply isHeadType_isType|exact he|exact ht].
  - eapply redtm_cast_whnf; [exact hA'|exact (escapeEq RAR)|exact hB'|now apply isHeadType_isType|exact he'|exact ht'].
Qed.

End CastFwd.

(** ** Typing of the proof pieces of [castSig] *)
Section EqTySigTyping.
Context `{GenericTypingProperties}.

(** [hG]: the instances of the target codomain at a cast of the variable are types; it comes from
  reducibility, since the generic typing interface has no substitution. *)
Context {Γ : context} {FS GS FT GT : term}
  (hFS : [Γ |- FS]) (hGS : [Γ,, FS |- GS]) (hFT : [Γ |- FT])
  (hG : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
     [Δ,, FS⟨ρ⟩ |- q : tPrf (tEqTy FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩)] ->
     [Δ,, FS⟨ρ⟩ |- GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]]).

Definition eqTySigInner : term :=
  tPall FS⟨↑⟩ (tEqTy GS⟨upRen_term_term ↑⟩
    GT[(tCast FS⟨↑⟩⟨↑⟩ FT⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]).

Lemma eqTySigRest_unfold : eqTySigRest FS GS FT GT = tPall (tPrf (tEqTy FS FT)) eqTySigInner.
Proof. reflexivity. Qed.

Lemma ty_eqTySigInner : [Γ,, tPrf (tEqTy FS FT) |- eqTySigInner : tProp].
Proof using All.
  pose proof (gobs_wft_prf (ty_eqty hFS hFT)) as hP.
  assert (hΓP : [|- Γ,, tPrf (tEqTy FS FT)]) by (apply wfc_cons; [exact (wfc_wft hFS)|exact hP]).
  assert (hFS1 : [Γ,, tPrf (tEqTy FS FT) |- FS⟨↑⟩])
    by (rewrite <- (wk1_ren_on Γ (tPrf (tEqTy FS FT)) FS); now apply wft_wk).
  assert (hΞ : [|- Γ,, tPrf (tEqTy FS FT),, FS⟨↑⟩]) by (apply wfc_cons; tea).
  eapply ty_pall; [exact hFS1|].
  eapply ty_eqty; [exact (gobs_wft_up1 hP hFS hGS)|].
  pose proof (hG (Γ,, tPrf (tEqTy FS FT)) (wk1 (tPrf (tEqTy FS FT))) (tRel 1)) as h.
  rewrite !wk1_ren_on in h.
  assert (h1 : [Γ,, tPrf (tEqTy FS FT),, FS⟨↑⟩ |- tRel 1 : tPrf (tEqTy FS⟨↑⟩⟨↑⟩ FT⟨↑⟩⟨↑⟩)]).
  { eapply ty_var; [exact hΞ|].
    change (tPrf (tEqTy FS⟨↑⟩⟨↑⟩ FT⟨↑⟩⟨↑⟩)) with ((tPrf (tEqTy FS FT))⟨↑⟩⟨↑⟩).
    do 2 constructor. }
  specialize (h hΓP h1).
  replace (GT[(tCast FS⟨↑⟩⟨↑⟩ FT⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))])
    with (GT[(tCast FS⟨↑⟩⟨↑⟩ FT⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (@wk1 Γ (tPrf (tEqTy FS FT)) >> (↑ >> tRel))]);
    [exact h|].
  now bsimpl.
Qed.

Lemma ty_eqTySigRest : [Γ |- eqTySigRest FS GS FT GT : tProp].
Proof using All.
  rewrite eqTySigRest_unfold.
  exact (ty_pall (gobs_wft_prf (ty_eqty hFS hFT)) ty_eqTySigInner).
Qed.

Lemma ty_castSigDom {e} : [Γ |- e : tPrf (eqTySig FS GS FT GT)] ->
  [Γ |- castSigDom FS GS FT GT e : tPrf (tEqTy FS FT)].
Proof using All. intros he; exact (gobs_pFst (ty_eqty hFS hFT) ty_eqTySigRest he). Qed.

Lemma ty_castSigRestPf {e} : [Γ |- e : tPrf (eqTySig FS GS FT GT)] ->
  [Γ |- pSnd (tEqTy FS FT) (eqTySigRest FS GS FT GT) e : tPrf (eqTySigRest FS GS FT GT)].
Proof using All. intros he; exact (gobs_pSnd (ty_eqty hFS hFT) ty_eqTySigRest he). Qed.

Lemma eqTySigInner_inst d :
  eqTySigInner[d..] = tPall FS (tEqTy GS GT[(tCast FS⟨↑⟩ FT⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (↑ >> tRel)]).
Proof. unfold eqTySigInner; cbn; f_equal; [|f_equal]; obs_leaf'. Qed.

Lemma eqTySigInner_inst2 d x :
  (tEqTy GS GT[(tCast FS⟨↑⟩ FT⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (↑ >> tRel)])[x..]
  = tEqTy GS[x..] GT[(tCast FS FT d x)..].
Proof. cbn; f_equal; obs_leaf'. Qed.

Lemma ty_castSigE2 {s d x} :
  [Γ |- s : tPrf (eqTySigRest FS GS FT GT)] -> [Γ |- d : tPrf (tEqTy FS FT)] -> [Γ |- x : FS] ->
  [Γ |- tPapp (tPapp s d) x : tPrf (tEqTy GS[x..] GT[(tCast FS FT d x)..])].
Proof using All.
  intros hs hd hx.
  pose proof (gobs_wft_prf (ty_eqty hFS hFT)) as hP.
  rewrite eqTySigRest_unfold in hs.
  pose proof (ty_papp hP ty_eqTySigInner hs hd) as h1.
  rewrite eqTySigInner_inst in h1.
  assert (hq : [Γ,, FS |- d⟨↑⟩ : tPrf (tEqTy FS⟨↑⟩ FT⟨↑⟩)]) by exact (gobs_wk1 hFS hd).
  assert (hGc : [Γ,, FS |- GT[(tCast FS⟨↑⟩ FT⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (↑ >> tRel)]]).
  { pose proof (hG Γ wk_id d⟨↑⟩ (wfc_wft hFS)) as h.
    rewrite !wk_id_ren_on in h; specialize (h hq).
    replace (GT[(tCast FS⟨↑⟩ FT⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (↑ >> tRel)])
      with (GT[(tCast FS⟨↑⟩ FT⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (@wk_id Γ >> (↑ >> tRel))]); [exact h|].
    now bsimpl. }
  pose proof (ty_papp hFS (ty_eqty hGS hGc) h1 hx) as h2.
  exact (eq_rect _ (fun T => [Γ |- tPapp (tPapp s d) x : tPrf T]) h2 _ (eqTySigInner_inst2 d x)).
Qed.

End EqTySigTyping.

(** ** Reducibility *)
Section CastSigLR.
Context `{GenericTypingProperties}.

Lemma ty_eqTySig_red {Γ e A B FA GA FB GB g} :
  [Γ |- A :⤳*: tSig g FA GA] -> [Γ |- B :⤳*: tSig g FB GB] ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (eqTySig FA GA FB GB)].
Proof.
  intros hA hB he.
  pose proof (ty_eqTy_red_head hA hB HeadSig HeadSig he) as h.
  change (eqTyRed (tSig g FA GA) (tSig g FB GB))
    with (if Nat.eqb g g then eqTySig FA GA FB GB else pFalse) in h.
  now rewrite Nat.eqb_refl in h.
Qed.

Lemma ty_eqTySigW_red {Γ e A B FA GA FB GB g} :
  [Γ |- A :⤳*: tSigW g FA GA] -> [Γ |- B :⤳*: tSigW g FB GB] ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (eqTySig FA GA FB GB)].
Proof.
  intros hA hB he.
  pose proof (ty_eqTy_red_head hA hB HeadSigW HeadSigW he) as h.
  change (eqTyRed (tSigW g FA GA) (tSigW g FB GB))
    with (if Nat.eqb g g then eqTySig FA GA FB GB else pFalse) in h.
  now rewrite Nat.eqb_refl in h.
Qed.

Section Sig.
Context {Γ : context} {l : TypeLevel} {g : grade} {FS GS FS' GS' FT GT FT' GT' : term}
  (RS : [Γ ||-<l> tSig g FS GS ≅ tSig g FS' GS']) (RT : [Γ ||-<l> tSig g FT GT ≅ tSig g FT' GT']).

Notation ΣS := (normRedΣ RS).
Notation ΣT := (normRedΣ RT).

Context (hdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> FS⟨ρ⟩ ≅ Z] -> [Δ ||-<l> FT⟨ρ⟩ ≅ Y] -> castRedStmt RZ RY).
Context (hcod : forall a b a' b' FS2 FT2 (RF : [Γ ||-<l> FS ≅ FS2]) (RF' : [Γ ||-<l> FT ≅ FT2])
    (hab : [RF | Γ ||- a ≅ b : FS]) (hab' : [RF' | Γ ||- a' ≅ b' : FT]) Z Z2 Y Y2
    (RZ : [Γ ||-<l> Z ≅ Z2]) (RY : [Γ ||-<l> Y ≅ Y2]),
    [Γ ||-<l> GS[a..] ≅ Z] -> [Γ ||-<l> GT[a'..] ≅ Y] -> castRedStmt RZ RY).

Lemma hFS : [Γ |- FS]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΣS)). Qed.
Lemma hGS : [Γ,, FS |- GS]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΣS)). Qed.
Lemma hFS' : [Γ |- FS']. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΣS)). Qed.
Lemma hGS' : [Γ,, FS' |- GS']. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΣS)). Qed.
Lemma hFT : [Γ |- FT]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΣT)). Qed.
Lemma hGT : [Γ,, FT |- GT]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΣT)). Qed.
Lemma hFT' : [Γ |- FT']. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΣT)). Qed.
Lemma hGT' : [Γ,, FT' |- GT']. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΣT)). Qed.
Lemma wfΓ : [|- Γ]. Proof. exact (wfc_wft hFS). Qed.

Lemma hdom0 Z Z2 Y Y2 (RZ : [Γ ||-<l> Z ≅ Z2]) (RY : [Γ ||-<l> Y ≅ Y2]) :
  [Γ ||-<l> FS ≅ Z] -> [Γ ||-<l> FT ≅ Y] -> castRedStmt RZ RY.
Proof.
  intros h1 h2; eapply (hdom Γ wk_id wfΓ); rewrite wk_id_ren_on; eassumption.
Qed.

(** *** Casts of the domain *)
Lemma domCastLL {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {q x y} :
  [Δ |- q : tPrf (tEqTy FS⟨ρ⟩ FT⟨ρ⟩)] ->
  [PolyRed.shpRed ΣS ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΣT ρ h | Δ ||- tCast FS⟨ρ⟩ FT⟨ρ⟩ q x ≅ tCast FS⟨ρ⟩ FT⟨ρ⟩ q y : _].
Proof.
  intros hq hxy.
  pose (RZ := lrefl (PolyRed.shpRed ΣS ρ h)).
  pose (RY := lrefl (PolyRed.shpRed ΣT ρ h)).
  pose proof (hdom Δ ρ h _ _ _ _ RZ RY RZ RY q q x y hq hq (fst (irrLR _ RZ _ _) hxy)) as hc.
  exact (fst (irrLR RY _ _ _) hc).
Qed.

Lemma domCastRR {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {q x y} :
  [Δ |- q : tPrf (tEqTy FS'⟨ρ⟩ FT'⟨ρ⟩)] ->
  [PolyRed.shpRed ΣS ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΣT ρ h | Δ ||- tCast FS'⟨ρ⟩ FT'⟨ρ⟩ q x ≅ tCast FS'⟨ρ⟩ FT'⟨ρ⟩ q y : _].
Proof.
  intros hq hxy.
  pose (RZ := urefl (PolyRed.shpRed ΣS ρ h)).
  pose (RY := urefl (PolyRed.shpRed ΣT ρ h)).
  pose proof (hdom Δ ρ h _ _ _ _ RZ RY (PolyRed.shpRed ΣS ρ h) (PolyRed.shpRed ΣT ρ h) q q x y hq hq
    (irrLRConv (PolyRed.shpRed ΣS ρ h) _ RZ hxy)) as hc.
  exact (irrLRConv (symmetry (PolyRed.shpRed ΣT ρ h)) RY _ hc).
Qed.

(** *** The target codomains at a cast of the variable are types *)
Lemma hGL : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
  [Δ,, FS⟨ρ⟩ |- q : tPrf (tEqTy FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩)] ->
  [Δ,, FS⟨ρ⟩ |- GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]].
Proof.
  intros Δ ρ q h hq.
  pose proof (wft_wk ρ h hFS) as hFSρ.
  assert (hΔ' : [|- Δ,, FS⟨ρ⟩]) by (apply wfc_cons; tea).
  pose (ρ' := wk_step FS⟨ρ⟩ ρ).
  assert (hvar : [PolyRed.shpRed ΣS ρ' hΔ' | Δ,, FS⟨ρ⟩ ||- tRel 0 ≅ tRel 0 : _]).
  { eapply var0; [unfold ρ'; now rewrite wk_step_ren_on|exact hFSρ]. }
  assert (hq' : [Δ,, FS⟨ρ⟩ |- q : tPrf (tEqTy FS⟨ρ'⟩ FT⟨ρ'⟩)]) by (unfold ρ'; now rewrite !wk_step_ren_on).
  pose proof (escape (PolyRed.posRed ΣT ρ' hΔ' (domCastLL ρ' hΔ' hq' hvar))) as hw.
  unfold ρ' in hw; rewrite !wk_step_ren_on in hw.
  replace (GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))])
    with (GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (wk_step FS⟨ρ⟩ ρ >> tRel)]); [exact hw|].
  now bsimpl.
Qed.

Lemma hGR : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
  [Δ,, FS'⟨ρ⟩ |- q : tPrf (tEqTy FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩)] ->
  [Δ,, FS'⟨ρ⟩ |- GT'[(tCast FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]].
Proof.
  intros Δ ρ q h hq.
  pose proof (wft_wk ρ h hFS') as hFSρ.
  assert (hΔ' : [|- Δ,, FS'⟨ρ⟩]) by (apply wfc_cons; tea).
  pose (ρ' := wk_step FS'⟨ρ⟩ ρ).
  assert (hvar : [PolyRed.shpRed ΣS ρ' hΔ' | Δ,, FS'⟨ρ⟩ ||- tRel 0 ≅ tRel 0 : _]).
  { eapply var0conv; [|exact hFSρ].
    pose proof (escapeEq (PolyRed.shpRed ΣS ρ' hΔ')) as c.
    unfold ρ' in c |- *; symmetry.
    rewrite <- (wk_step_ren_on ρ FS'⟨ρ⟩ FS'); exact c. }
  assert (hq' : [Δ,, FS'⟨ρ⟩ |- q : tPrf (tEqTy FS'⟨ρ'⟩ FT'⟨ρ'⟩)]) by (unfold ρ'; now rewrite !wk_step_ren_on).
  pose proof (escape (symmetry (PolyRed.posRed ΣT ρ' hΔ' (domCastRR ρ' hΔ' hq' hvar)))) as hw.
  unfold ρ' in hw; rewrite !wk_step_ren_on in hw.
  replace (GT'[(tCast FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))])
    with (GT'[(tCast FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (wk_step FS'⟨ρ⟩ ρ >> tRel)]); [exact hw|].
  now bsimpl.
Qed.

Section Terms.
Context {e e' t t' : term}
  (he : [Γ |- e : tPrf (tEqTy (tSig g FS GS) (tSig g FT GT))])
  (he' : [Γ |- e' : tPrf (tEqTy (tSig g FS' GS') (tSig g FT' GT'))])
  (Rt : [RS | Γ ||- t ≅ t' : tSig g FS GS]).

Lemma heL : [Γ |- e : tPrf (eqTySig FS GS FT GT)].
Proof. exact (ty_eqTySig_red (redtywf_refl (escape RS)) (redtywf_refl (escape RT)) he). Qed.
Lemma heR : [Γ |- e' : tPrf (eqTySig FS' GS' FT' GT')].
Proof. exact (ty_eqTySig_red (redtywf_refl (escape (urefl RS))) (redtywf_refl (escape (urefl RT))) he'). Qed.
Lemma hdL : [Γ |- castSigDom FS GS FT GT e : tPrf (tEqTy FS FT)].
Proof. exact (ty_castSigDom hFS hGS hFT hGL heL). Qed.
Lemma hdR : [Γ |- castSigDom FS' GS' FT' GT' e' : tPrf (tEqTy FS' FT')].
Proof. exact (ty_castSigDom hFS' hGS' hFT' hGR heR). Qed.
Lemma hsL : [Γ |- pSnd (tEqTy FS FT) (eqTySigRest FS GS FT GT) e : tPrf (eqTySigRest FS GS FT GT)].
Proof. exact (ty_castSigRestPf hFS hGS hFT hGL heL). Qed.
Lemma hsR : [Γ |- pSnd (tEqTy FS' FT') (eqTySigRest FS' GS' FT' GT') e' : tPrf (eqTySigRest FS' GS' FT' GT')].
Proof. exact (ty_castSigRestPf hFS' hGS' hFT' hGR heR). Qed.

Lemma castSig_pair :
  [LRSig' ΣT | Γ ||- castSig g FS GS FT GT e t ≅ castSig g FS' GS' FT' GT' e' t' : tSig g FT GT].
Proof.
  pose proof (fst (irrLR RS (LRSig' ΣS) _ _) Rt) as Rtn.
  pose (RdS := redΣdom RS); pose (RdT := redΣdom RT).
  pose proof (fstRed RS RdS Rtn) as hfst.
  pose proof (escapeTm _ hfst) as (hf & hf0 & _).
  assert (hf' : [Γ |- tFst g t' : FS']) by (eapply ty_conv; [exact hf0|exact (escapeEq RdS)]).
  pose proof (hdom0 _ _ _ _ RdS RdT (lrefl RdS) (lrefl RdT) _ _ _ _ hdL hdR hfst) as crossFst.
  change [RdT | Γ ||- castSigFst FS GS FT GT e (tFst g t) ≅ castSigFst FS' GS' FT' GT' e' (tFst g t') : FT]
    in crossFst.
  pose (RGS := redΣcodfst RS hfst); pose (RGT := redΣcodfst RT crossFst).
  pose proof (sndRed RS Rtn RGS) as hsnd.
  pose proof (ty_castSigE2 hFS hGS hFT hGL hsL hdL hf) as e2L.
  pose proof (ty_castSigE2 hFS' hGS' hFT' hGR hsR hdR hf') as e2R.
  pose proof (hcod _ _ _ _ _ _ RdS RdT hfst crossFst _ _ _ _ RGS RGT (lrefl RGS) (lrefl RGT)
    _ _ _ _ e2L e2R hsnd) as crossSnd.
  exact (pairCongRed RT RdT RGT crossFst crossSnd).
Qed.

Lemma castSigRedTm :
  [RT | Γ ||- tCast (tSig g FS GS) (tSig g FT GT) e t ≅ tCast (tSig g FS' GS') (tSig g FT' GT') e' t' : tSig g FT GT].
Proof.
  pose proof (escapeTm _ Rt) as (ht & ht0 & _).
  assert (ht' : [Γ |- t' : tSig g FS' GS']) by (eapply ty_conv; [exact ht0|exact (escapeEq RS)]).
  eapply redSubstTmEq; [exact (fst (irrLR (LRSig' ΣT) RT _ _) castSig_pair)| |].
  - exact (redtm_castSig hFS hGS hFT hGT he ht).
  - exact (redtm_castSig hFS' hGS' hFT' hGT' he' ht').
Qed.

End Terms.

Lemma castSigWh : castRedStmt RS RT.
Proof. intros e e' t t' he he' Rt; exact (castSigRedTm he he' Rt). Qed.

End Sig.
Section SigW.
Context {Γ : context} {l : TypeLevel} {g : grade} {FS GS FS' GS' FT GT FT' GT' : term}
  (RS : [Γ ||-<l> tSigW g FS GS ≅ tSigW g FS' GS']) (RT : [Γ ||-<l> tSigW g FT GT ≅ tSigW g FT' GT']).

Notation ΣS := (normRedΣw RS).
Notation ΣT := (normRedΣw RT).

Context (hdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> FS⟨ρ⟩ ≅ Z] -> [Δ ||-<l> FT⟨ρ⟩ ≅ Y] -> castRedStmt RZ RY).
Context (hcod : forall a b a' b' FS2 FT2 (RF : [Γ ||-<l> FS ≅ FS2]) (RF' : [Γ ||-<l> FT ≅ FT2])
    (hab : [RF | Γ ||- a ≅ b : FS]) (hab' : [RF' | Γ ||- a' ≅ b' : FT]) Z Z2 Y Y2
    (RZ : [Γ ||-<l> Z ≅ Z2]) (RY : [Γ ||-<l> Y ≅ Y2]),
    [Γ ||-<l> GS[a..] ≅ Z] -> [Γ ||-<l> GT[a'..] ≅ Y] -> castRedStmt RZ RY).

Lemma w_hFS : [Γ |- FS]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΣS)). Qed.
Lemma w_hGS : [Γ,, FS |- GS]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΣS)). Qed.
Lemma w_hFS' : [Γ |- FS']. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΣS)). Qed.
Lemma w_hGS' : [Γ,, FS' |- GS']. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΣS)). Qed.
Lemma w_hFT : [Γ |- FT]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΣT)). Qed.
Lemma w_hGT : [Γ,, FT |- GT]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΣT)). Qed.
Lemma w_hFT' : [Γ |- FT']. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΣT)). Qed.
Lemma w_hGT' : [Γ,, FT' |- GT']. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΣT)). Qed.
Lemma w_wfΓ : [|- Γ]. Proof. exact (wfc_wft w_hFS). Qed.

Lemma w_hdom0 Z Z2 Y Y2 (RZ : [Γ ||-<l> Z ≅ Z2]) (RY : [Γ ||-<l> Y ≅ Y2]) :
  [Γ ||-<l> FS ≅ Z] -> [Γ ||-<l> FT ≅ Y] -> castRedStmt RZ RY.
Proof.
  intros h1 h2; eapply (hdom Γ wk_id w_wfΓ); rewrite wk_id_ren_on; eassumption.
Qed.

(** *** Casts of the domain *)
Lemma w_domCastLL {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {q x y} :
  [Δ |- q : tPrf (tEqTy FS⟨ρ⟩ FT⟨ρ⟩)] ->
  [PolyRed.shpRed ΣS ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΣT ρ h | Δ ||- tCast FS⟨ρ⟩ FT⟨ρ⟩ q x ≅ tCast FS⟨ρ⟩ FT⟨ρ⟩ q y : _].
Proof.
  intros hq hxy.
  pose (RZ := lrefl (PolyRed.shpRed ΣS ρ h)).
  pose (RY := lrefl (PolyRed.shpRed ΣT ρ h)).
  pose proof (hdom Δ ρ h _ _ _ _ RZ RY RZ RY q q x y hq hq (fst (irrLR _ RZ _ _) hxy)) as hc.
  exact (fst (irrLR RY _ _ _) hc).
Qed.

Lemma w_domCastRR {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {q x y} :
  [Δ |- q : tPrf (tEqTy FS'⟨ρ⟩ FT'⟨ρ⟩)] ->
  [PolyRed.shpRed ΣS ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΣT ρ h | Δ ||- tCast FS'⟨ρ⟩ FT'⟨ρ⟩ q x ≅ tCast FS'⟨ρ⟩ FT'⟨ρ⟩ q y : _].
Proof.
  intros hq hxy.
  pose (RZ := urefl (PolyRed.shpRed ΣS ρ h)).
  pose (RY := urefl (PolyRed.shpRed ΣT ρ h)).
  pose proof (hdom Δ ρ h _ _ _ _ RZ RY (PolyRed.shpRed ΣS ρ h) (PolyRed.shpRed ΣT ρ h) q q x y hq hq
    (irrLRConv (PolyRed.shpRed ΣS ρ h) _ RZ hxy)) as hc.
  exact (irrLRConv (symmetry (PolyRed.shpRed ΣT ρ h)) RY _ hc).
Qed.

(** *** The target codomains at a cast of the variable are types *)
Lemma w_hGL : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
  [Δ,, FS⟨ρ⟩ |- q : tPrf (tEqTy FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩)] ->
  [Δ,, FS⟨ρ⟩ |- GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]].
Proof.
  intros Δ ρ q h hq.
  pose proof (wft_wk ρ h w_hFS) as hFSρ.
  assert (hΔ' : [|- Δ,, FS⟨ρ⟩]) by (apply wfc_cons; tea).
  pose (ρ' := wk_step FS⟨ρ⟩ ρ).
  assert (hvar : [PolyRed.shpRed ΣS ρ' hΔ' | Δ,, FS⟨ρ⟩ ||- tRel 0 ≅ tRel 0 : _]).
  { eapply var0; [unfold ρ'; now rewrite wk_step_ren_on|exact hFSρ]. }
  assert (hq' : [Δ,, FS⟨ρ⟩ |- q : tPrf (tEqTy FS⟨ρ'⟩ FT⟨ρ'⟩)]) by (unfold ρ'; now rewrite !wk_step_ren_on).
  pose proof (escape (PolyRed.posRed ΣT ρ' hΔ' (w_domCastLL ρ' hΔ' hq' hvar))) as hw.
  unfold ρ' in hw; rewrite !wk_step_ren_on in hw.
  replace (GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))])
    with (GT[(tCast FS⟨ρ⟩⟨↑⟩ FT⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (wk_step FS⟨ρ⟩ ρ >> tRel)]); [exact hw|].
  now bsimpl.
Qed.

Lemma w_hGR : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
  [Δ,, FS'⟨ρ⟩ |- q : tPrf (tEqTy FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩)] ->
  [Δ,, FS'⟨ρ⟩ |- GT'[(tCast FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]].
Proof.
  intros Δ ρ q h hq.
  pose proof (wft_wk ρ h w_hFS') as hFSρ.
  assert (hΔ' : [|- Δ,, FS'⟨ρ⟩]) by (apply wfc_cons; tea).
  pose (ρ' := wk_step FS'⟨ρ⟩ ρ).
  assert (hvar : [PolyRed.shpRed ΣS ρ' hΔ' | Δ,, FS'⟨ρ⟩ ||- tRel 0 ≅ tRel 0 : _]).
  { eapply var0conv; [|exact hFSρ].
    pose proof (escapeEq (PolyRed.shpRed ΣS ρ' hΔ')) as c.
    unfold ρ' in c |- *; symmetry.
    rewrite <- (wk_step_ren_on ρ FS'⟨ρ⟩ FS'); exact c. }
  assert (hq' : [Δ,, FS'⟨ρ⟩ |- q : tPrf (tEqTy FS'⟨ρ'⟩ FT'⟨ρ'⟩)]) by (unfold ρ'; now rewrite !wk_step_ren_on).
  pose proof (escape (symmetry (PolyRed.posRed ΣT ρ' hΔ' (w_domCastRR ρ' hΔ' hq' hvar)))) as hw.
  unfold ρ' in hw; rewrite !wk_step_ren_on in hw.
  replace (GT'[(tCast FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))])
    with (GT'[(tCast FS'⟨ρ⟩⟨↑⟩ FT'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (wk_step FS'⟨ρ⟩ ρ >> tRel)]); [exact hw|].
  now bsimpl.
Qed.

Section Terms.
Context {e e' t t' : term}
  (he : [Γ |- e : tPrf (tEqTy (tSigW g FS GS) (tSigW g FT GT))])
  (he' : [Γ |- e' : tPrf (tEqTy (tSigW g FS' GS') (tSigW g FT' GT'))]).

Lemma w_heL : [Γ |- e : tPrf (eqTySig FS GS FT GT)].
Proof. exact (ty_eqTySigW_red (redtywf_refl (escape RS)) (redtywf_refl (escape RT)) he). Qed.
Lemma w_heR : [Γ |- e' : tPrf (eqTySig FS' GS' FT' GT')].
Proof. exact (ty_eqTySigW_red (redtywf_refl (escape (urefl RS))) (redtywf_refl (escape (urefl RT))) he'). Qed.
Lemma w_hdL : [Γ |- castSigDom FS GS FT GT e : tPrf (tEqTy FS FT)].
Proof. exact (ty_castSigDom w_hFS w_hGS w_hFT w_hGL w_heL). Qed.
Lemma w_hdR : [Γ |- castSigDom FS' GS' FT' GT' e' : tPrf (tEqTy FS' FT')].
Proof. exact (ty_castSigDom w_hFS' w_hGS' w_hFT' w_hGR w_heR). Qed.
Lemma w_hsL : [Γ |- pSnd (tEqTy FS FT) (eqTySigRest FS GS FT GT) e : tPrf (eqTySigRest FS GS FT GT)].
Proof. exact (ty_castSigRestPf w_hFS w_hGS w_hFT w_hGL w_heL). Qed.
Lemma w_hsR : [Γ |- pSnd (tEqTy FS' FT') (eqTySigRest FS' GS' FT' GT') e' : tPrf (eqTySigRest FS' GS' FT' GT')].
Proof. exact (ty_castSigRestPf w_hFS' w_hGS' w_hFT' w_hGR w_heR). Qed.

(** Two pairs with related components: the casts compute to pairs of casts. *)
Lemma castSigW_pair {a a' b b'} (RdS : [Γ ||-<l> FS ≅ FS']) (ha : [RdS | Γ ||- a ≅ a' : FS])
  (RGS : [Γ ||-<l> GS[a..] ≅ GS'[a'..]]) (hb : [RGS | Γ ||- b ≅ b' : GS[a..]]) :
  [LRSigW' ΣT | Γ ||- castSigW g FS GS FT GT e a b ≅ castSigW g FS' GS' FT' GT' e' a' b' : tSigW g FT GT].
Proof.
  pose (RdT := redΣwdom RT).
  pose proof (escapeTm _ ha) as (hf & hf0 & _).
  assert (hf' : [Γ |- a' : FS']) by (eapply ty_conv; [exact hf0|exact (escapeEq RdS)]).
  pose proof (w_hdom0 _ _ _ _ RdS RdT (lrefl RdS) (lrefl RdT) _ _ _ _ w_hdL w_hdR ha) as crossFst.
  change [RdT | Γ ||- castSigFst FS GS FT GT e a ≅ castSigFst FS' GS' FT' GT' e' a' : FT] in crossFst.
  pose (RGT := redΣwcodfst RT crossFst).
  pose proof (ty_castSigE2 w_hFS w_hGS w_hFT w_hGL w_hsL w_hdL hf) as e2L.
  pose proof (ty_castSigE2 w_hFS' w_hGS' w_hFT' w_hGR w_hsR w_hdR hf') as e2R.
  pose proof (hcod _ _ _ _ _ _ RdS RdT ha crossFst _ _ _ _ RGS RGT (lrefl RGS) (lrefl RGT)
    _ _ _ _ e2L e2R hb) as crossSnd.
  exact (pairWCongRed RT RdT RGT crossFst crossSnd).
Qed.

Lemma castSigWRedNf {nL nR} : SigWPropEq ΣS nL nR ->
  [Γ |- nL ≅ nR : tSigW g FS GS] ->
  [RT | Γ ||- tCast (tSigW g FS GS) (tSigW g FT GT) e nL ≅ tCast (tSigW g FS' GS') (tSigW g FT' GT') e' nR : tSigW g FT GT].
Proof.
  intros prop eqn.
  destruct prop as [A1 A1' B1 B1' a a' b b' hA1 hB1 ha1 hb1 hA1' hB1' ha1' hb1' c1 c1' rfst rsnd|n n' hn].
  - pose proof (instKripkeTm w_wfΓ rfst) as ha.
    set (RdS := instKripke w_wfΓ (PolyRed.shpRed ΣS)) in ha.
    pose (RGS := redΣwcodfst RS ha).
    assert (hb : [RGS | Γ ||- b ≅ b' : _]).
    { pose proof (rsnd Γ wk_id w_wfΓ) as hb0.
      rewrite <- (wk_id_ren_on Γ b), <- (wk_id_ren_on Γ b').
      eapply (irrLREq _ RGS); [|exact hb0].
      rewrite wk_id_ren_on; now bsimpl. }
    pose proof (escapeTm _ ha) as (hfa & hfa0 & _).
    assert (hfa' : [Γ |- a' : FS']) by (eapply ty_conv; [exact hfa0|exact (escapeEq RdS)]).
    pose proof (escapeTm _ hb) as (hsb & hsb0 & _).
    assert (hsb' : [Γ |- b' : GS'[a'..]]) by (eapply ty_conv; [exact hsb0|exact (escapeEq RGS)]).
    eapply redSubstTmEq; [exact (fst (irrLR (LRSigW' ΣT) RT _ _) (castSigW_pair RdS ha RGS hb))| |].
    + eapply redtm_castSigWPair; [exact w_hFS|exact w_hGS|exact w_hFT|exact w_hGT|exact hA1|exact hB1
        |exact c1|exact he|exact hfa|exact hsb|exact ha1|exact hb1].
    + eapply redtm_castSigWPair; [exact w_hFS'|exact w_hGS'|exact w_hFT'|exact w_hGT'|exact hA1'|exact hB1'
        | |exact he'|exact hfa'|exact hsb'|exact ha1'|exact hb1'].
      etransitivity; [symmetry; exact (escapeEq RS)|exact c1'].
  - destruct hn as [hnL hnR hnc].
    assert (hnR' : [Γ |- n' : tSigW g FS' GS']) by (eapply ty_conv; [exact hnR|exact (escapeEq RS)]).
    pose proof (convneu_castSigW (escape RS) (escape RT) (escapeEq RS) (escapeEq RT) he he' hnc) as hc.
    assert (hcL : [Γ |- tCast (tSigW g FS GS) (tSigW g FT GT) e n : tSigW g FT GT])
      by exact (ty_cast (escape RS) (escape RT) he hnL).
    assert (hcR : [Γ |- tCast (tSigW g FS' GS') (tSigW g FT' GT') e' n' : tSigW g FT GT]).
    { eapply ty_conv; [exact (ty_cast (escape (urefl RS)) (escape (urefl RT)) he' hnR')|].
      symmetry; exact (escapeEq RT). }
    eapply (fst (irrLR (LRSigW' ΣT) RT _ _)).
    exists (tCast (tSigW g FS GS) (tSigW g FT GT) e n) (tCast (tSigW g FS' GS') (tSigW g FT' GT') e' n'); cbn.
    + now eapply redtmwf_refl.
    + now eapply redtmwf_refl.
    + eapply convtm_convneu; [constructor|exact hc].
    + eapply SigWRedTmEq.neReq; split; [exact hcL|exact hcR|exact hc].
Qed.

Context (Rt : [RS | Γ ||- t ≅ t' : tSigW g FS GS]).

Lemma castSigWRedTm :
  [RT | Γ ||- tCast (tSigW g FS GS) (tSigW g FT GT) e t ≅ tCast (tSigW g FS' GS') (tSigW g FT' GT') e' t' : tSigW g FT GT].
Proof.
  pose proof (fst (irrLR RS (LRSigW' ΣS) _ _) Rt) as Rtn.
  destruct Rtn as [nL nR rL rR eqn prop]; cbn in *.
  eapply redSubstTmEq; [exact (castSigWRedNf prop eqn)| |].
  - exact (redtm_castSigWSubst w_hFS w_hGS w_hFT w_hGT he (tmr_wf_red rL)).
  - eapply redtm_castSigWSubst; [exact w_hFS'|exact w_hGS'|exact w_hFT'|exact w_hGT'|exact he'|].
    eapply redtm_conv; [exact (tmr_wf_red rR)|exact (escapeEq RS)].
Qed.

End Terms.

Lemma castSigWWh : castRedStmt RS RT.
Proof. intros e e' t t' he he' Rt; exact (castSigWRedTm he he' Rt). Qed.

End SigW.

(** ** Lists *)
Section List.
Context {Γ : context} {l : TypeLevel} {AS AS' AT AT' : term}
  (RS : [Γ ||-<l> tList AS ≅ tList AS']) (RT : [Γ ||-<l> tList AT ≅ tList AT']).

Context (hpar : forall Z Z2 Y Y2 (RZ : [Γ ||-<l> Z ≅ Z2]) (RY : [Γ ||-<l> Y ≅ Y2]),
    [Γ ||-<l> AS ≅ Z] -> [Γ ||-<l> AT ≅ Y] -> castRedStmt RZ RY).

Let RAS : [Γ ||-<l> AS ≅ AS'] := ListRedTy.parRed (normRedList RS).
Let RAT : [Γ ||-<l> AT ≅ AT'] := ListRedTy.parRed (normRedList RT).

Lemma ty_eqTyList_red {e A B} :
  [Γ |- e : tPrf (tEqTy (tList A) (tList B))] -> [Γ |- tList A] -> [Γ |- tList B] ->
  [Γ |- e : tPrf (tEqTy A B)].
Proof.
  intros he hA hB.
  pose proof (ty_eqTy_red_head (redtywf_refl hA) (redtywf_refl hB) HeadList HeadList he) as h.
  exact h.
Qed.

Section Terms.
Context {e e' : term}
  (he : [Γ |- e : tPrf (tEqTy (tList AS) (tList AT))])
  (he' : [Γ |- e' : tPrf (tEqTy (tList AS') (tList AT'))]).

Lemma castListAux :
  (forall t u (Rtu : [ListRed RAS | Γ ||- t ≅ u : _]),
     [ListRed RAT | Γ ||- tCast (tList AS) (tList AT) e t ≅ tCast (tList AS') (tList AT') e' u : _]) ×
  (forall t u (Rtu : ListPropEq (ListRed0 RAS) t u),
     [ListRed RAT | Γ ||- tCast (tList AS) (tList AT) e t ≅ tCast (tList AS') (tList AT') e' u : _]).
Proof.
  pose proof (escape RAS) as hAS; pose proof (escape (urefl RAS)) as hAS'.
  pose proof (escape RAT) as hAT; pose proof (escape (urefl RAT)) as hAT'.
  pose proof (escapeEq RAS) as cS; pose proof (escapeEq RAT) as cT.
  assert (cLS : [Γ |- tList AS ≅ tList AS']) by now eapply convty_list.
  assert (cLT : [Γ |- tList AT ≅ tList AT']) by now eapply convty_list.
  pose proof (ty_eqTyList_red he (wft_list hAS) (wft_list hAT)) as heE.
  pose proof (ty_eqTyList_red he' (wft_list hAS') (wft_list hAT')) as heE'.
  apply ListRedEqInduction.
  - intros t u nfL nfR redL redR eqnf prop ih.
    eapply redSubstTmEq; [exact ih| |].
    + exact (redtm_castListSubst hAS hAT he (tmr_wf_red redL)).
    + eapply redtm_castListSubst; [exact hAS'|exact hAT'|exact he'|].
      eapply redtm_conv; [exact (tmr_wf_red redR)|exact cLS].
  - intros P0 P0' wfP0 wfP0' eqP0 eqP0'; cbn in * |-.
    eapply redSubstTmEq; [exact (nilListRed RAT)| |].
    + exact (redtm_castListNil hAS hAT he wfP0 eqP0).
    + eapply redtm_castListNil; [exact hAS'|exact hAT'|exact he'|exact wfP0'|].
      etransitivity; [symmetry; exact cS|exact eqP0'].
  - intros P0 P0' hd hd' tl tl' wfP0 wfP0' eqP0 eqP0' Rhd Rtl ih; cbn in * |-.
    change [RAS | Γ ||- hd ≅ hd' : _] in Rhd.
    change [ListRed RAS | Γ ||- tl ≅ tl' : _] in Rtl.
    pose proof (escapeTm _ Rhd) as (hh & hh0 & _).
    assert (hh' : [Γ |- hd' : AS']) by (eapply ty_conv; [exact hh0|exact cS]).
    pose proof (escapeTm _ Rtl) as (htl & htl0 & _).
    assert (htl' : [Γ |- tl' : tList AS']) by (eapply ty_conv; [exact htl0|exact cLS]).
    pose proof (hpar _ _ _ _ RAS RAT (lrefl RAS) (lrefl RAT) e e' hd hd' heE heE' Rhd) as Rc.
    eapply redSubstTmEq; [exact (consListRed RAT Rc ih)| |].
    + exact (redtm_castListCons hAS hAT he wfP0 eqP0 hh htl).
    + eapply redtm_castListCons; [exact hAS'|exact hAT'|exact he'|exact wfP0'| |exact hh'|exact htl'].
      etransitivity; [symmetry; exact cS|exact eqP0'].
  - intros n n' Rn; cbn in * |-.
    destruct Rn as [hn hn0 hnc].
    assert (hn' : [Γ |- n' : tList AS']) by (eapply ty_conv; [exact hn0|exact cLS]).
    eapply reflectLR.
    + exact (ty_cast (wft_list hAS) (wft_list hAT) he hn).
    + eapply ty_conv; [exact (ty_cast (wft_list hAS') (wft_list hAT') he' hn')|symmetry; exact cLT].
    + exact (convneu_castList (wft_list hAS) (wft_list hAT) cLS cLT he he' hnc).
Qed.

End Terms.

Lemma castListWh : castRedStmt RS RT.
Proof.
  intros e e' t t' he he' Rt.
  pose proof (fst (irrLR RS (ListRed RAS) _ _) Rt) as Rt0.
  exact (fst (irrLR (ListRed RAT) RT _ _) (fst (castListAux he he') t t' Rt0)).
Qed.

End List.

(** ** Identity types

  A cast between identity types computes on a (Forded) reflexivity proof, where [castIdProof]
  moves the proof along the equality of the parameters, and is neutral on a neutral.  The relation
  at an identity type only asks the proof of a reflexivity to be typed, so this case needs no cast
  at the parameter types. *)
Lemma ty_eqTyId_red {Γ e A x y B u v} :
  [Γ |- e : tPrf (tEqTy (tId A x y) (tId B u v))] -> [Γ |- tId A x y] -> [Γ |- tId B u v] ->
  [Γ |- e : tPrf (eqTyId A x y B u v)].
Proof.
  intros he hA hB.
  exact (ty_eqTy_red_head (redtywf_refl hA) (redtywf_refl hB) HeadId HeadId he).
Qed.

Lemma castIdRest_inst A x y A' x' y' q :
  (pAnd (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) x⟨↑⟩) x'⟨↑⟩)
        (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) y⟨↑⟩) y'⟨↑⟩))[q..]
  = pAnd (tEq A' (tCast A A' q x) x') (tEq A' (tCast A A' q y) y').
Proof. rewrite pAnd_subst; cbn; now rewrite !shift_subst1. Qed.

Lemma ty_eqTyIdRest {Γ A x y A' x' y'} : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
  [Γ |- A'] -> [Γ |- x' : A'] -> [Γ |- y' : A'] ->
  [Γ |- eqTyIdRest A x y A' x' y' : tProp].
Proof.
  intros hA hx hy hA' hx' hy'; unfold eqTyIdRest.
  pose proof (gobs_wft_prf (ty_eqty hA hA')) as hE.
  pose proof (wft_wk1 hE hA) as hA1; pose proof (wft_wk1 hE hA') as hA'1.
  eapply ty_pall; [exact hE|].
  apply gobs_pAnd; apply ty_eq; try exact hA'1.
  - exact (ty_cast hA1 hA'1 (ty_var0 hE) (gobs_wk1 hE hx)).
  - exact (gobs_wk1 hE hx').
  - exact (ty_cast hA1 hA'1 (ty_var0 hE) (gobs_wk1 hE hy)).
  - exact (gobs_wk1 hE hy').
Qed.

Lemma ty_castIdProof {Γ A x y A' x' y' e p} : [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] ->
  [Γ |- A'] -> [Γ |- x' : A'] -> [Γ |- y' : A'] ->
  [Γ |- e : tPrf (eqTyId A x y A' x' y')] -> [Γ |- p : tPrf (tEq A x y)] ->
  [Γ |- castIdProof A x y A' x' y' e p : tPrf (tEq A' x' y')].
Proof.
  intros hA hx hy hA' hx' hy' he hp; unfold castIdProof; cbv zeta.
  pose proof (ty_eqty hA hA') as hE.
  pose proof (gobs_wft_prf hE) as hE'.
  pose proof (ty_eqTyIdRest hA hx hy hA' hx' hy') as hR.
  pose proof (gobs_pFst hE hR he) as hq.
  pose proof (gobs_pSnd hE hR he) as hsnd.
  generalize (pFst (tEqTy A A') (eqTyIdRest A x y A' x' y') e) hq; clear hq; intros q hq.
  generalize (pSnd (tEqTy A A') (eqTyIdRest A x y A' x' y') e) hsnd; clear hsnd; intros snd hsnd.
  unfold eqTyIdRest in hsnd.
  pose proof (wft_wk1 hE' hA) as hA1; pose proof (wft_wk1 hE' hA') as hA'1.
  assert (hbody : [Γ,, tPrf (tEqTy A A') |-
    pAnd (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) x⟨↑⟩) x'⟨↑⟩)
         (tEq A'⟨↑⟩ (tCast A⟨↑⟩ A'⟨↑⟩ (tRel 0) y⟨↑⟩) y'⟨↑⟩) : tProp]).
  { apply gobs_pAnd; apply ty_eq; try exact hA'1.
    - exact (ty_cast hA1 hA'1 (ty_var0 hE') (gobs_wk1 hE' hx)).
    - exact (gobs_wk1 hE' hx').
    - exact (ty_cast hA1 hA'1 (ty_var0 hE') (gobs_wk1 hE' hy)).
    - exact (gobs_wk1 hE' hy'). }
  pose proof (ty_papp hE' hbody hsnd hq) as hh.
  rewrite castIdRest_inst in hh.
  pose proof (ty_cast hA hA' hq hx) as hcx; pose proof (ty_cast hA hA' hq hy) as hcy.
  pose proof (ty_eq hA' hcx hx') as hP1; pose proof (ty_eq hA' hcy hy') as hP2.
  pose proof (gobs_pFst hP1 hP2 hh) as hhx.
  pose proof (gobs_pSnd hP1 hP2 hh) as hhy.
  assert (hf : [Γ,, A |- tCast A⟨↑⟩ A'⟨↑⟩ q⟨↑⟩ (tRel 0) : A'⟨↑⟩])
    by exact (ty_cast (wft_wk1 hA hA) (wft_wk1 hA hA') (gobs_wk1 hA hq) (ty_var0 hA)).
  assert (hfx : [Γ |- (tCast A⟨↑⟩ A'⟨↑⟩ q⟨↑⟩ (tRel 0))[x..] : A'])
    by (cbn; rewrite !shift_subst1; exact hcx).
  pose proof (gobs_eqAp hA hA' hf hfx hx hy hp) as hap.
  cbn in hap; rewrite !shift_subst1 in hap.
  eapply gobs_eqTrans; [exact hA'|exact hx'|exact hcx|exact hy'| |].
  - exact (gobs_eqSym hA' hcx hx' hhx).
  - exact (gobs_eqTrans hA' hcx hcy hy' hap hhy).
Qed.

Section Id.
Context {Γ : context} {l : TypeLevel} {AS xS yS AS' xS' yS' AT xT yT AT' xT' yT' : term}
  (RS : [Γ ||-<l> tId AS xS yS ≅ tId AS' xS' yS'])
  (RT : [Γ ||-<l> tId AT xT yT ≅ tId AT' xT' yT']).

Notation IS := (normRedId RS).
Notation IT := (normRedId RT).

Let RAS : [Γ ||-<l> AS ≅ AS'] := IdRedTy.tyRed IS.
Let RAT : [Γ ||-<l> AT ≅ AT'] := IdRedTy.tyRed IT.

(** The reflexivity at the target, with proofs typed at each side's parameters. *)
Lemma castIdReflT {q q'} :
  [Γ |- q : tPrf (tEq AT xT yT)] -> [Γ |- q' : tPrf (tEq AT' xT' yT')] ->
  [RT | Γ ||- tRefl AT xT yT q ≅ tRefl AT' xT' yT' q' : _].
Proof.
  intros hq hq'.
  pose proof (escape RAT) as hAT; pose proof (escape (urefl RAT)) as hAT'.
  pose proof (escapeEq RAT) as cAT.
  pose proof (escapeEq RT) as cIdT.
  pose proof (IdRedTy.lhsRed IT : [RAT | Γ ||- xT ≅ xT' : _]) as RxT.
  pose proof (IdRedTy.rhsRed IT : [RAT | Γ ||- yT ≅ yT' : _]) as RyT.
  pose proof (escapeTm _ RxT) as (hxT & hxT0 & cxT).
  pose proof (escapeTm _ RyT) as (hyT & hyT0 & cyT).
  assert (hxT' : [Γ |- xT' : AT']) by (eapply ty_conv; [exact hxT0|exact cAT]).
  assert (hyT' : [Γ |- yT' : AT']) by (eapply ty_conv; [exact hyT0|exact cAT]).
  assert (hq'L : [Γ |- q' : tPrf (tEq AT xT yT)])
    by (eapply ty_conv; [exact hq'|symmetry; exact (IdRedTy.eqPrf IT)]).
  pose proof (ty_refl hAT hxT hyT hq) as hrL.
  assert (hrR : [Γ |- tRefl AT' xT' yT' q' : tId AT xT yT])
    by (eapply ty_conv; [exact (ty_refl hAT' hxT' hyT' hq')|symmetry; exact cIdT]).
  enough (h : [LRId' IT | Γ ||- tRefl AT xT yT q ≅ tRefl AT' xT' yT' q' : _])
    by exact (fst (irrLR (LRId' IT) RT _ _) h).
  exists (tRefl AT xT yT q) (tRefl AT' xT' yT' q'); cbn.
  - exact (redtmwf_refl hrL).
  - exact (redtmwf_refl hrR).
  - exact (convtm_refl cAT cxT cyT hq hq').
  - eapply IdRedTmEq.reflReq; cbn; tea.
    all: first [exact RxT|exact RyT|exact (lrefl RxT)|exact (lrefl RyT)|now eapply lrefl].
Qed.

Lemma castIdWh : castRedStmt RS RT.
Proof.
  intros e e' t t' he he' Rt.
  pose proof (escape RS) as hIdS; pose proof (escape (urefl RS)) as hIdS'.
  pose proof (escape RT) as hIdT; pose proof (escape (urefl RT)) as hIdT'.
  pose proof (escapeEq RS) as cIdS; pose proof (escapeEq RT) as cIdT.
  pose proof (escape RAS) as hAS; pose proof (escape (urefl RAS)) as hAS'.
  pose proof (escape RAT) as hAT; pose proof (escape (urefl RAT)) as hAT'.
  pose proof (escapeEq RAS) as cAS; pose proof (escapeEq RAT) as cAT.
  pose proof (IdRedTy.lhsRed IS : [RAS | Γ ||- xS ≅ xS' : _]) as RxS.
  pose proof (IdRedTy.rhsRed IS : [RAS | Γ ||- yS ≅ yS' : _]) as RyS.
  pose proof (IdRedTy.lhsRed IT : [RAT | Γ ||- xT ≅ xT' : _]) as RxT.
  pose proof (IdRedTy.rhsRed IT : [RAT | Γ ||- yT ≅ yT' : _]) as RyT.
  pose proof (escapeTm _ RxS) as (hxS & hxS0 & _).
  pose proof (escapeTm _ RyS) as (hyS & hyS0 & _).
  pose proof (escapeTm _ RxT) as (hxT & hxT0 & _).
  pose proof (escapeTm _ RyT) as (hyT & hyT0 & _).
  assert (hxS' : [Γ |- xS' : AS']) by (eapply ty_conv; [exact hxS0|exact cAS]).
  assert (hyS' : [Γ |- yS' : AS']) by (eapply ty_conv; [exact hyS0|exact cAS]).
  assert (hxT' : [Γ |- xT' : AT']) by (eapply ty_conv; [exact hxT0|exact cAT]).
  assert (hyT' : [Γ |- yT' : AT']) by (eapply ty_conv; [exact hyT0|exact cAT]).
  pose proof (ty_eqTyId_red he hIdS hIdT) as heE.
  pose proof (ty_eqTyId_red he' hIdS' hIdT') as heE'.
  pose proof (fst (irrLR RS (LRId' IS) _ _) Rt) as Rtn.
  destruct Rtn as [nL nR rL rR eqn prop]; cbn in rL, rR.
  eapply redSubstTmEq; [| |].
  2: exact (redtm_castIdSubst hAS hxS hyS hAT hxT hyT he (tmr_wf_red rL)).
  2: eapply redtm_castIdSubst; [exact hAS'|exact hxS'|exact hyS'|exact hAT'|exact hxT'|exact hyT'
       |exact he'|eapply redtm_conv; [exact (tmr_wf_red rR)|exact cIdS]].
  destruct prop as [A A' x x' y y' p p' hA hA' hx hx' hy hy' hp hp' _ _ cA cA' Rx Rx' Ry Ry'|n n' Rn].
  - cbn in *.
    change [RAS | Γ ||- xS ≅ x : _] in Rx; change [RAS | Γ ||- xS ≅ x' : _] in Rx'.
    change [RAS | Γ ||- yS ≅ y : _] in Ry; change [RAS | Γ ||- yS ≅ y' : _] in Ry'.
    pose proof (escapeTm _ Rx) as (_ & _ & cx).
    pose proof (escapeTm _ Ry) as (_ & _ & cy).
    assert (Rx'' : [RAS | Γ ||- xS' ≅ x' : _]) by (etransitivity; [symmetry; exact RxS|exact Rx']).
    assert (Ry'' : [RAS | Γ ||- yS' ≅ y' : _]) by (etransitivity; [symmetry; exact RyS|exact Ry']).
    pose proof (escapeTm _ Rx'') as (_ & _ & cx').
    pose proof (escapeTm _ Ry'') as (_ & _ & cy').
    assert (hp'' : [Γ |- p' : tPrf (tEq AS' xS' yS')])
      by (eapply ty_conv; [exact hp'|exact (IdRedTy.eqPrf IS)]).
    pose proof (ty_castIdProof hAS hxS hyS hAT hxT hyT heE hp) as hq.
    pose proof (ty_castIdProof hAS' hxS' hyS' hAT' hxT' hyT' heE' hp'') as hq'.
    eapply redSubstTmEq; [exact (castIdReflT hq hq')| |].
    + eapply redtm_castIdRefl; tea.
      * eapply ty_conv; [exact hx|symmetry; exact cA].
      * eapply ty_conv; [exact hy|symmetry; exact cA].
    + eapply redtm_castIdRefl; tea.
      * eapply ty_conv; [exact hx'|etransitivity; [symmetry; exact cA'|exact cAS]].
      * eapply ty_conv; [exact hy'|etransitivity; [symmetry; exact cA'|exact cAS]].
      * etransitivity; [symmetry; exact cAS|exact cA'].
      * eapply convtm_conv; [exact cx'|exact cAS].
      * eapply convtm_conv; [exact cy'|exact cAS].
  - cbn in Rn; destruct Rn as [hn hn0 hnc].
    assert (hn' : [Γ |- n' : tId AS' xS' yS']) by (eapply ty_conv; [exact hn0|exact cIdS]).
    eapply reflectLR.
    + exact (ty_cast hIdS hIdT he hn).
    + eapply ty_conv; [exact (ty_cast hIdS' hIdT' he' hn')|symmetry; exact cIdT].
    + exact (convneu_castId hIdS hIdT cIdS cIdT he he' hnc).
Qed.

End Id.
End CastSigLR.
