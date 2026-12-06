(** * LogRel.LogicalRelation.Introductions.EqTyRed : reducibility of equalities of types
  (stage OB).

  [eqTyRedStmt l]: for two reducible types [B ≅ B'] and [C ≅ C'] at level [l], the proposition
  [tEqTy B C] is reducible, related to [tEqTy B' C'].  Both types are reduced to weak-head normal
  form; a neutral one makes the equality neutral; different heads make it false; equal heads
  make it the [eqTyRed] reduct, which is shallow except for the equalities it contains:
  the components of Π and Σ types (by induction on the first type, both orders at once, the
  codomains at casts, by [castRed]), the parameters of lists, and, for identity types, the
  equalities of the endpoints after a cast, which use the reducibility of [tEq] at the same
  level ([eqRedStmt]).  The latter needs [eqTyRedStmt] at the lower levels only
  ([eqRed_gen]), so the two are proved level by level. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe PropSort Cast CastPi CastSig
  CastRed PropConn EqRed.
From Stdlib Require Import PeanoNat.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section EqTyRed.
Context `{GenericTypingProperties}.

(** Both orders at once: the Π case compares the domains contravariantly. *)
Definition eqTyPair Γ B B' C C' : Type :=
  [Γ ||-Prop tEqTy B C ≅ tEqTy B' C' :Prop] × [Γ ||-Prop tEqTy C B ≅ tEqTy C' B' :Prop].

Lemma eqTyPair_sym {Γ B B' C C'} : eqTyPair Γ B B' C C' -> eqTyPair Γ C C' B B'.
Proof. intros [h1 h2]; exact (h2, h1). Qed.

(** ** Weak-head normal forms *)
Lemma eqTyRed_headNeq {A B} : isHeadType A -> isHeadType B -> head_eqb A B = false ->
  eqTyRed A B = pFalse.
Proof. intros hA hB e; destruct hA, hB; cbn in *; try discriminate e; try reflexivity; now rewrite e. Qed.

Lemma eqTyRed_one {Γ l l' B B' C C'} (RB : [Γ ||-<l> B ≅ B']) (RC : [Γ ||-<l'> C ≅ C']) :
  (isHeadType (whredtyL RB).(tyred_whnf) -> isHeadType (whredtyL RC).(tyred_whnf) ->
   head_eqb (whredtyL RB).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
   [Γ ||-Prop eqTyRed (whredtyL RB).(tyred_whnf) (whredtyL RC).(tyred_whnf)
     ≅ eqTyRed (whredtyR RB).(tyred_whnf) (whredtyR RC).(tyred_whnf) :Prop]) ->
  [Γ ||-Prop tEqTy B C ≅ tEqTy B' C' :Prop].
Proof.
  intros k.
  destruct (LR_whnf_facts' RB) as [hB hB2 cB cB2 cBB].
  destruct (LR_whnf_facts' RC) as [hC hC2 cC cC2 cCC].
  pose proof (escape RC) as wtC; pose proof (escape (urefl RC)) as wtC'.
  pose proof (escapeEq RC) as cCC0.
  destruct (LR_heads_class RB) as [[_ [_ neB]]|[wB [wB2 eB]]].
  - destruct neB as [N rN N' rN' eqN].
    eapply propRed_red; [exact (redtm_eqTyL (tyr_wf_red rN) wtC)
      |exact (redtm_eqTyL (tyr_wf_red rN') wtC')|].
    apply propRed_ne; [exact (ty_eqty (tyr_wf_r rN) wtC)|exact (ty_eqty (tyr_wf_r rN') wtC')|].
    exact (convneu_eqTyL (tyr_wf_r rN) wtC eqN cCC0).
  - pose proof (tyr_wf_r hB) as wtB; pose proof (tyr_wf_r hB2) as wtB'.
    eapply propRed_red; [exact (redtm_eqTyL (tyr_wf_red hB) wtC)
      |exact (redtm_eqTyL (tyr_wf_red hB2) wtC')|].
    destruct (LR_heads_class RC) as [[_ [_ neC]]|[wC [wC2 eC]]].
    + destruct neC as [N rN N' rN' eqN].
      eapply propRed_red; [exact (redtm_eqTyR wB wtB (tyr_wf_red rN))
        |exact (redtm_eqTyR wB2 wtB' (tyr_wf_red rN'))|].
      apply propRed_ne; [exact (ty_eqty wtB (tyr_wf_r rN))|exact (ty_eqty wtB' (tyr_wf_r rN'))|].
      exact (convneu_eqTyR wB wB2 wtB (tyr_wf_r rN) cBB eqN).
    + pose proof (tyr_wf_r hC) as wtCw; pose proof (tyr_wf_r hC2) as wtCw'.
      eapply propRed_red; [exact (redtm_eqTyR wB wtB (tyr_wf_red hC))
        |exact (redtm_eqTyR wB2 wtB' (tyr_wf_red hC2))|].
      eapply propRed_red; [exact (redtm_eqTyHead wB wC wtB wtCw)
        |exact (redtm_eqTyHead wB2 wC2 wtB' wtCw')|].
      destruct (head_eqb (whredtyL RB).(tyred_whnf) (whredtyL RC).(tyred_whnf)) eqn:hh.
      * exact (k wB wC eq_refl).
      * assert (hh' : head_eqb (whredtyR RB).(tyred_whnf) (whredtyR RC).(tyred_whnf) = false)
          by (rewrite head_eqb_sym, <- eB, head_eqb_sym, <- eC; exact hh).
        rewrite (eqTyRed_headNeq wB wC hh), (eqTyRed_headNeq wB2 wC2 hh').
        exact (propRed_pFalse (wfc_wft wtB)).
Qed.

Definition eqTyWh {Γ l l' B B' C C'} (RB : [Γ ||-<l> B ≅ B']) (RC : [Γ ||-<l'> C ≅ C']) : Type :=
  [Γ ||-Prop eqTyRed (whredtyL RB).(tyred_whnf) (whredtyL RC).(tyred_whnf)
    ≅ eqTyRed (whredtyR RB).(tyred_whnf) (whredtyR RC).(tyred_whnf) :Prop] ×
  [Γ ||-Prop eqTyRed (whredtyL RC).(tyred_whnf) (whredtyL RB).(tyred_whnf)
    ≅ eqTyRed (whredtyR RC).(tyred_whnf) (whredtyR RB).(tyred_whnf) :Prop].

Lemma eqTyDispatch {Γ l l' B B' C C'} (RB : [Γ ||-<l> B ≅ B']) (RC : [Γ ||-<l'> C ≅ C']) :
  (isHeadType (whredtyL RC).(tyred_whnf) ->
   head_eqb (whredtyL RB).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true -> eqTyWh RB RC) ->
  eqTyPair Γ B B' C C'.
Proof.
  intros k; split.
  - apply (eqTyRed_one RB RC); intros _ wC hh; exact (fst (k wC hh)).
  - apply (eqTyRed_one RC RB); intros wC _ hh.
    rewrite head_eqb_sym in hh; exact (snd (k wC hh)).
Qed.

(** ** Same heads without type components *)
Lemma eqTySameU {Γ l B B'} (hB : [Γ ||-U<l> B ≅ B']) {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRU_ hB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRU_ hB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (wfc_wft (escape RC)) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC UnivType (eq_sym eCL)) as [hC eRC]; subst RC; cbn.
  split; exact (propRed_pTrue hΓ).
Qed.

Lemma eqTySameNat {Γ l B B'} (hB : [Γ ||-Nat B ≅ B']) {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRNat_ l hB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRNat_ l hB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (wfc_wft (escape RC)) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC NatType (eq_sym eCL)) as [hC eRC]; subst RC; cbn.
  split; exact (propRed_pTrue hΓ).
Qed.

Lemma eqTySameEmpty {Γ l B B'} (hB : [Γ ||-Empty B ≅ B']) {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LREmpty_ l hB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LREmpty_ l hB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (wfc_wft (escape RC)) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC EmptyType (eq_sym eCL)) as [hC eRC]; subst RC; cbn.
  split; exact (propRed_pTrue hΓ).
Qed.

Lemma eqTySamePropSort {Γ l B B'} (hB : [Γ ||-Prop B ≅ B']) {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRPropSort_ l hB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRPropSort_ l hB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (wfc_wft (escape RC)) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC PropSortType (eq_sym eCL)) as [hC eRC]; subst RC; cbn.
  split; exact (propRed_pTrue hΓ).
Qed.

Lemma eqTySamePrf {Γ l B B'} (hB : [Γ ||-Prf B ≅ B']) {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRPrf_ l hB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRPrf_ l hB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC PrfType (eq_sym eCL)) as [hC [eRC eP]]; subst RC; cbn in eP |- *.
  subst P.
  destruct hB as [pL pR rL rR wL wR e]; destruct hC as [qL qR sL sR vL vR f]; cbn.
  split; apply propRed_pIff; tea.
Qed.

(** ** Lists: the equality of the parameters *)
Lemma eqTySameList {Γ l B B'} (LB : [Γ ||-List<l> B ≅ B'])
  (ih : forall C C' (RC : [Γ ||-<l> C ≅ C']),
    eqTyPair Γ (ListRedTy.parL LB) (ListRedTy.parR LB) C C')
  {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRList' LB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRList' LB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC ListType (eq_sym eCL)) as [LC [eRC eP]]; subst RC; cbn in eP |- *.
  subst F.
  exact (ih _ _ (ListRedTy.parRed LC)).
Qed.

(** ** Π and Σ: the codomains, at a cast of the variable along the equality of the domains *)
Lemma wk2_ren_on {Γ X Y} (t : term) : t⟨wk_step Y (@wk1 Γ X)⟩ = t⟨↑⟩⟨↑⟩.
Proof. rewrite wk_step_ren_on, wk1_ren_on; reflexivity. Qed.

Lemma subst_wk2 {Γ X Y} (G c : term) :
  G[c .: wk_step Y (@wk1 Γ X) >> tRel] = G[c .: ↑ >> (↑ >> tRel)].
Proof. bsimpl; reflexivity. Qed.

Lemma subst_wk2_var {Γ X Y} (G : term) :
  G[tRel 0 .: wk_step Y (@wk1 Γ X) >> tRel] = G⟨upRen_term_term ↑⟩.
Proof. rewrite subst_wk2; rsimpl. Qed.

(** The two binders of the rests of [eqTyPi] and [eqTySig]: a proof of the equality of the
  domains, then an element of the source domain. *)
Lemma restRed {Γ FS FT FS' FT' bL bR} :
  [Γ |- tEqTy FS FT : tProp] -> [Γ |- tEqTy FS' FT' : tProp] ->
  [Γ |- tEqTy FS FT ≅ tEqTy FS' FT' : tProp] ->
  [Γ |- FS] -> [Γ |- FS'] -> [Γ |- FS ≅ FS'] ->
  (forall X Y, [Γ |- X] -> [Γ |- X ≅ tPrf (tEqTy FS FT)] -> [Γ,, X |- Y] -> [Γ,, X |- Y ≅ FS⟨↑⟩] ->
    [Γ,, X,, Y |- bL : tProp] × [Γ,, X,, Y |- bR : tProp] × [Γ,, X,, Y |- bL ≅ bR : tProp]) ->
  [Γ ||-Prop pAnd (tEqTy FS FT) (tPall (tPrf (tEqTy FS FT)) (tPall FS⟨↑⟩ bL))
    ≅ pAnd (tEqTy FS' FT') (tPall (tPrf (tEqTy FS' FT')) (tPall FS'⟨↑⟩ bR)) :Prop].
Proof.
  intros tD tD' cD hFS hFS' cFS hb.
  pose proof (gobs_wft_prf tD) as hXL; pose proof (gobs_wft_prf tD') as hXR.
  pose proof (convty_term (convtm_prf cD)) as cX.
  pose proof (wft_wk1 hXL hFS) as hYL; pose proof (wft_wk1 hXR hFS') as hYR.
  assert (cXL : [Γ |- tPrf (tEqTy FS FT) ≅ tPrf (tEqTy FS FT)]) by (now eapply lrefl).
  assert (cXR : [Γ |- tPrf (tEqTy FS' FT') ≅ tPrf (tEqTy FS FT)]) by (now symmetry).
  assert (cYL : [Γ,, tPrf (tEqTy FS FT) |- FS⟨↑⟩ ≅ FS⟨↑⟩])
    by (apply convty_wk1; [exact hXL|now eapply lrefl]).
  assert (cYR : [Γ,, tPrf (tEqTy FS' FT') |- FS'⟨↑⟩ ≅ FS⟨↑⟩])
    by (apply convty_wk1; [exact hXR|now symmetry]).
  destruct (hb _ _ hXL cXL hYL cYL) as (tbL & _ & cb).
  destruct (hb _ _ hXR cXR hYR cYR) as (_ & tbR & _).
  apply propRed_pAnd; [exact tD|exact tD'| | |exact cD|].
  - exact (ty_pall hXL (ty_pall hYL tbL)).
  - exact (ty_pall hXR (ty_pall hYR tbR)).
  - exact (convtm_pall hXL cX (convtm_pall hYL (convty_wk1 hXL cFS) cb)).
Qed.

Section PolyBody.
Context {Γ l FS FS' GS GS' FT FT' GT GT'}
  (PS : PolyRed Γ l FS FS' GS GS') (PT : PolyRed Γ l FT FT' GT GT')
  (cD : [Γ |- tEqTy FS FT ≅ tEqTy FS' FT' : tProp])
  (ihpair : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b (ha : [PolyRed.shpRed PT ρ h | Δ ||- a ≅ b : _])
     c d (hc : [PolyRed.shpRed PS ρ h | Δ ||- c ≅ d : _]),
     eqTyPair Δ GT[a .: ρ >> tRel] GT'[b .: ρ >> tRel] GS[c .: ρ >> tRel] GS'[d .: ρ >> tRel]).

Lemma polyBody {X Y} : [Γ |- X] -> [Γ |- X ≅ tPrf (tEqTy FS FT)] ->
  [Γ,, X |- Y] -> [Γ,, X |- Y ≅ FS⟨↑⟩] ->
  eqTyPair (Γ,, X,, Y)
    GT[(tCast FS⟨↑⟩⟨↑⟩ FT⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]
    GT'[(tCast FS'⟨↑⟩⟨↑⟩ FT'⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]
    GS⟨upRen_term_term ↑⟩ GS'⟨upRen_term_term ↑⟩.
Proof.
  intros hX cX hY cY.
  assert (hΓX : [|- Γ,, X]) by (apply wfc_cons; [exact (wfc_wft hX)|exact hX]).
  assert (hΔ : [|- Γ,, X,, Y]) by (apply wfc_cons; tea).
  assert (Rv : [PolyRed.shpRed PS (wk_step Y (@wk1 Γ X)) hΔ | Γ,, X,, Y ||- tRel 0 ≅ tRel 0 : _]).
  { apply var0conv; [|exact hY]. rewrite wk2_ren_on. exact (convty_wk1 hY cY). }
  assert (he : [Γ,, X,, Y |- tRel 1 : tPrf (tEqTy FS⟨wk_step Y (@wk1 Γ X)⟩ FT⟨wk_step Y (@wk1 Γ X)⟩)]).
  { eapply ty_conv; [exact (ty_var hΔ (in_there _ _ _ _ (in_here Γ X)))|].
    pose proof (convty_wk (wk_step Y (@wk1 Γ X)) hΔ cX) as c; cbn in c.
    rewrite (wk2_ren_on X) in c; exact c. }
  assert (he' : [Γ,, X,, Y |- tRel 1 : tPrf (tEqTy FS'⟨wk_step Y (@wk1 Γ X)⟩ FT'⟨wk_step Y (@wk1 Γ X)⟩)]).
  { eapply ty_conv; [exact he|].
    exact (convty_wk (wk_step Y (@wk1 Γ X)) hΔ (convty_term (convtm_prf cD))). }
  pose proof (castRed (PolyRed.shpRed PS (wk_step Y (@wk1 Γ X)) hΔ)
    (PolyRed.shpRed PT (wk_step Y (@wk1 Γ X)) hΔ) _ _ _ _ he he' Rv) as Rc.
  pose proof (ihpair _ _ hΔ _ _ Rc _ _ Rv) as hp.
  rewrite !subst_wk2_var, !subst_wk2, !wk2_ren_on in hp.
  exact hp.
Qed.

End PolyBody.

Lemma eqTyPolyOne {Γ l FS FS' GS GS' FT FT' GT GT'}
  (PS : PolyRed Γ l FS FS' GS GS') (PT : PolyRed Γ l FT FT' GT GT')
  (hFS : [Γ |- FS]) (hFS' : [Γ |- FS'])
  (dom : [Γ ||-Prop tEqTy FS FT ≅ tEqTy FS' FT' :Prop])
  (ihpair : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b (ha : [PolyRed.shpRed PT ρ h | Δ ||- a ≅ b : _])
     c d (hc : [PolyRed.shpRed PS ρ h | Δ ||- c ≅ d : _]),
     eqTyPair Δ GT[a .: ρ >> tRel] GT'[b .: ρ >> tRel] GS[c .: ρ >> tRel] GS'[d .: ρ >> tRel]) :
  [Γ ||-Prop eqTyPi FT GT FS GS ≅ eqTyPi FT' GT' FS' GS' :Prop] ×
  [Γ ||-Prop eqTySig FS GS FT GT ≅ eqTySig FS' GS' FT' GT' :Prop].
Proof.
  destruct (escapeProp dom) as (tD & tD' & cD).
  pose proof (wfc_wft hFS) as hΓ.
  pose proof (escapeEq (PolyRed.shpRed PS wk_id hΓ)) as cFS; rewrite !wk_id_ren_on in cFS.
  split.
  - unfold eqTyPi, eqTyPiRest; apply restRed; tea.
    intros X Y hX cX hY cY; exact (escapeProp (fst (polyBody PS PT cD ihpair hX cX hY cY))).
  - unfold eqTySig, eqTySigRest; apply restRed; tea.
    intros X Y hX cX hY cY; exact (escapeProp (snd (polyBody PS PT cD ihpair hX cX hY cY))).
Qed.

(** Both orders, from the induction hypotheses on the first type only. *)
Lemma eqTyPolyIH {Γ l FB FB' GB GB' FC FC' GC GC'}
  (PB : PolyRed Γ l FB FB' GB GB') (PC : PolyRed Γ l FC FC' GC GC')
  (hFB : [Γ |- FB]) (hFB' : [Γ |- FB']) (hFC : [Γ |- FC]) (hFC' : [Γ |- FC'])
  (ihd : forall C C' (RC : [Γ ||-<l> C ≅ C']), eqTyPair Γ FB FB' C C')
  (ihc : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed PB ρ h | Δ ||- a ≅ b : _])
    C C' (RC : [Δ ||-<l> C ≅ C']), eqTyPair Δ GB[a .: ρ >> tRel] GB'[b .: ρ >> tRel] C C') :
  [× [Γ ||-Prop eqTyPi FB GB FC GC ≅ eqTyPi FB' GB' FC' GC' :Prop],
     [Γ ||-Prop eqTyPi FC GC FB GB ≅ eqTyPi FC' GC' FB' GB' :Prop],
     [Γ ||-Prop eqTySig FB GB FC GC ≅ eqTySig FB' GB' FC' GC' :Prop] &
     [Γ ||-Prop eqTySig FC GC FB GB ≅ eqTySig FC' GC' FB' GB' :Prop]].
Proof.
  pose proof (wfc_wft hFB) as hΓ.
  pose proof (ihd _ _ (PolyRed.shpRed PC wk_id hΓ)) as hd; rewrite !wk_id_ren_on in hd.
  destruct hd as [dBC dCB].
  assert (ipBC : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b (ha : [PolyRed.shpRed PB ρ h | Δ ||- a ≅ b : _])
     c d (hc : [PolyRed.shpRed PC ρ h | Δ ||- c ≅ d : _]),
     eqTyPair Δ GB[a .: ρ >> tRel] GB'[b .: ρ >> tRel] GC[c .: ρ >> tRel] GC'[d .: ρ >> tRel])
    by (intros; exact (ihc _ _ _ _ _ ha _ _ (PolyRed.posRed PC ρ h hc))).
  assert (ipCB : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b (ha : [PolyRed.shpRed PC ρ h | Δ ||- a ≅ b : _])
     c d (hc : [PolyRed.shpRed PB ρ h | Δ ||- c ≅ d : _]),
     eqTyPair Δ GC[a .: ρ >> tRel] GC'[b .: ρ >> tRel] GB[c .: ρ >> tRel] GB'[d .: ρ >> tRel])
    by (intros; exact (eqTyPair_sym (ihc _ _ _ _ _ hc _ _ (PolyRed.posRed PC ρ h ha)))).
  destruct (eqTyPolyOne PC PB hFC hFC' dCB ipBC) as [piBC sigCB].
  destruct (eqTyPolyOne PB PC hFB hFB' dBC ipCB) as [piCB sigBC].
  split; assumption.
Qed.

(** ** Same heads with type components *)
Lemma eqTySamePi {Γ l B B'} (ΠB : [Γ ||-Π<l> B ≅ B'])
  (ihd : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) C C' (RC : [Δ ||-<l> C ≅ C']),
    eqTyPair Δ (ParamRedTy.domL ΠB)⟨ρ⟩ (ParamRedTy.domR ΠB)⟨ρ⟩ C C')
  (ihc : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed ΠB ρ h | Δ ||- a ≅ b : _])
    C C' (RC : [Δ ||-<l> C ≅ C']),
    eqTyPair Δ (ParamRedTy.codL ΠB)[a .: ρ >> tRel] (ParamRedTy.codR ΠB)[b .: ρ >> tRel] C C')
  {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRPi' ΠB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRPi' ΠB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠB)) as hFB.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠB)) as hFB'.
  pose proof (wfc_wft hFB) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  apply Nat.eqb_eq in hh; subst gr.
  destruct (invLR_whnfEq RC ProdType (eq_sym eCL)) as [ΠC [eRC eF eG eg]]; subst RC;
    cbn in eF, eG, eg |- *.
  subst F G; rewrite eg, Nat.eqb_refl.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠC)) as hFC.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠC)) as hFC'.
  assert (ihd0 : forall C C' (RC : [Γ ||-<l> C ≅ C']),
    eqTyPair Γ (ParamRedTy.domL ΠB) (ParamRedTy.domR ΠB) C C').
  { intros C0 C0' RC0; pose proof (ihd Γ wk_id hΓ C0 C0' RC0) as h0.
    rewrite !wk_id_ren_on in h0; exact h0. }
  destruct (eqTyPolyIH ΠB ΠC hFB hFB' hFC hFC' ihd0 ihc) as [p1 p2 p3 p4].
  split; [exact p1|exact p2].
Qed.

Lemma eqTySameSig {Γ l B B'} (ΠB : [Γ ||-Σ<l> B ≅ B'])
  (ihd : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) C C' (RC : [Δ ||-<l> C ≅ C']),
    eqTyPair Δ (ParamRedTy.domL ΠB)⟨ρ⟩ (ParamRedTy.domR ΠB)⟨ρ⟩ C C')
  (ihc : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed ΠB ρ h | Δ ||- a ≅ b : _])
    C C' (RC : [Δ ||-<l> C ≅ C']),
    eqTyPair Δ (ParamRedTy.codL ΠB)[a .: ρ >> tRel] (ParamRedTy.codR ΠB)[b .: ρ >> tRel] C C')
  {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRSig' ΠB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRSig' ΠB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠB)) as hFB.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠB)) as hFB'.
  pose proof (wfc_wft hFB) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  apply Nat.eqb_eq in hh; subst gr.
  destruct (invLR_whnfEq RC SigType (eq_sym eCL)) as [ΠC [eRC eF eG eg]]; subst RC;
    cbn in eF, eG, eg |- *.
  subst F G; rewrite eg, Nat.eqb_refl.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠC)) as hFC.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠC)) as hFC'.
  assert (ihd0 : forall C C' (RC : [Γ ||-<l> C ≅ C']),
    eqTyPair Γ (ParamRedTy.domL ΠB) (ParamRedTy.domR ΠB) C C').
  { intros C0 C0' RC0; pose proof (ihd Γ wk_id hΓ C0 C0' RC0) as h0.
    rewrite !wk_id_ren_on in h0; exact h0. }
  destruct (eqTyPolyIH ΠB ΠC hFB hFB' hFC hFC' ihd0 ihc) as [p1 p2 p3 p4].
  split; [exact p3|exact p4].
Qed.

Lemma eqTySameSigW {Γ l B B'} (ΠB : [Γ ||-Σw<l> B ≅ B'])
  (ihd : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) C C' (RC : [Δ ||-<l> C ≅ C']),
    eqTyPair Δ (ParamRedTy.domL ΠB)⟨ρ⟩ (ParamRedTy.domR ΠB)⟨ρ⟩ C C')
  (ihc : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed ΠB ρ h | Δ ||- a ≅ b : _])
    C C' (RC : [Δ ||-<l> C ≅ C']),
    eqTyPair Δ (ParamRedTy.codL ΠB)[a .: ρ >> tRel] (ParamRedTy.codR ΠB)[b .: ρ >> tRel] C C')
  {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRSigW' ΠB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRSigW' ΠB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠB)) as hFB.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠB)) as hFB'.
  pose proof (wfc_wft hFB) as hΓ.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  apply Nat.eqb_eq in hh; subst gr.
  destruct (invLR_whnfEq RC SigWType (eq_sym eCL)) as [ΠC [eRC eF eG eg]]; subst RC;
    cbn in eF, eG, eg |- *.
  subst F G; rewrite eg, Nat.eqb_refl.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL ΠC)) as hFC.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redR ΠC)) as hFC'.
  assert (ihd0 : forall C C' (RC : [Γ ||-<l> C ≅ C']),
    eqTyPair Γ (ParamRedTy.domL ΠB) (ParamRedTy.domR ΠB) C C').
  { intros C0 C0' RC0; pose proof (ihd Γ wk_id hΓ C0 C0' RC0) as h0.
    rewrite !wk_id_ren_on in h0; exact h0. }
  destruct (eqTyPolyIH ΠB ΠC hFB hFB' hFC hFC' ihd0 ihc) as [p1 p2 p3 p4].
  split; [exact p3|exact p4].
Qed.

(** ** Identity types: the endpoints are compared after a cast, with [eqRedStmt] *)
Lemma restRed1 {Γ D D' bL bR} :
  [Γ |- D : tProp] -> [Γ |- D' : tProp] -> [Γ |- D ≅ D' : tProp] ->
  (forall X, [Γ |- X] -> [Γ |- X ≅ tPrf D] ->
    [Γ,, X |- bL : tProp] × [Γ,, X |- bR : tProp] × [Γ,, X |- bL ≅ bR : tProp]) ->
  [Γ ||-Prop pAnd D (tPall (tPrf D) bL) ≅ pAnd D' (tPall (tPrf D') bR) :Prop].
Proof.
  intros tD tD' cD hb.
  pose proof (gobs_wft_prf tD) as hXL; pose proof (gobs_wft_prf tD') as hXR.
  pose proof (convty_term (convtm_prf cD)) as cX.
  assert (cXL : [Γ |- tPrf D ≅ tPrf D]) by (now eapply lrefl).
  assert (cXR : [Γ |- tPrf D' ≅ tPrf D]) by (now symmetry).
  destruct (hb _ hXL cXL) as (tbL & _ & cb).
  destruct (hb _ hXR cXR) as (_ & tbR & _).
  apply propRed_pAnd; [exact tD|exact tD'| | |exact cD|].
  - exact (ty_pall hXL tbL).
  - exact (ty_pall hXR tbR).
  - exact (convtm_pall hXL cX cb).
Qed.

Section IdRest.
Context {l} (E : forall Γ A A' (RA : [Γ ||-<l> A ≅ A']), eqRedStmt RA).

Lemma idBody {Γ AS AS' AT AT' xS xS' yS yS' xT xT' yT yT'}
  (RS : [Γ ||-<l> AS ≅ AS']) (RT : [Γ ||-<l> AT ≅ AT'])
  (RxS : [RS | Γ ||- xS ≅ xS' : _]) (RyS : [RS | Γ ||- yS ≅ yS' : _])
  (RxT : [RT | Γ ||- xT ≅ xT' : _]) (RyT : [RT | Γ ||- yT ≅ yT' : _])
  (cD : [Γ |- tEqTy AS AT ≅ tEqTy AS' AT' : tProp]) {X} :
  [Γ |- X] -> [Γ |- X ≅ tPrf (tEqTy AS AT)] ->
  [Γ,, X ||-Prop pAnd (tEq AT⟨↑⟩ (tCast AS⟨↑⟩ AT⟨↑⟩ (tRel 0) xS⟨↑⟩) xT⟨↑⟩)
                       (tEq AT⟨↑⟩ (tCast AS⟨↑⟩ AT⟨↑⟩ (tRel 0) yS⟨↑⟩) yT⟨↑⟩)
     ≅ pAnd (tEq AT'⟨↑⟩ (tCast AS'⟨↑⟩ AT'⟨↑⟩ (tRel 0) xS'⟨↑⟩) xT'⟨↑⟩)
            (tEq AT'⟨↑⟩ (tCast AS'⟨↑⟩ AT'⟨↑⟩ (tRel 0) yS'⟨↑⟩) yT'⟨↑⟩) :Prop].
Proof.
  intros hX cX.
  assert (hΓX : [|- Γ,, X]) by (apply wfc_cons; [exact (wfc_wft hX)|exact hX]).
  pose (KS := wkLR _ _ _ RS); pose (KT := wkLR _ _ _ RT).
  pose (RS1 := wkRed KS (@wk1 Γ X) hΓX); pose (RT1 := wkRed KT (@wk1 Γ X) hΓX).
  assert (he : [Γ,, X |- tRel 0 : tPrf (tEqTy AS⟨@wk1 Γ X⟩ AT⟨@wk1 Γ X⟩)]).
  { rewrite !wk1_ren_on; eapply ty_conv; [exact (ty_var0 hX)|exact (convty_wk1 hX cX)]. }
  assert (he' : [Γ,, X |- tRel 0 : tPrf (tEqTy AS'⟨@wk1 Γ X⟩ AT'⟨@wk1 Γ X⟩)]).
  { eapply ty_conv; [exact he|]; rewrite !wk1_ren_on.
    exact (convty_wk1 (A := tPrf (tEqTy AS AT)) (B := tPrf (tEqTy AS' AT')) hX
      (convty_term (convtm_prf cD))). }
  pose proof (castRed RS1 RT1 _ _ _ _ he he' (wkRedTm KS (@wk1 Γ X) hΓX RxS)) as Rcx.
  pose proof (castRed RS1 RT1 _ _ _ _ he he' (wkRedTm KS (@wk1 Γ X) hΓX RyS)) as Rcy.
  pose proof (E _ _ _ RT1 _ _ _ _ Rcx (wkRedTm KT (@wk1 Γ X) hΓX RxT)) as Ex.
  pose proof (E _ _ _ RT1 _ _ _ _ Rcy (wkRedTm KT (@wk1 Γ X) hΓX RyT)) as Ey.
  rewrite !wk1_ren_on in Ex, Ey.
  destruct (escapeProp Ex) as (t1 & t1' & c1); destruct (escapeProp Ey) as (t2 & t2' & c2).
  exact (propRed_pAnd t1 t1' t2 t2' c1 c2).
Qed.

Lemma idRest {Γ AS AS' AT AT' xS xS' yS yS' xT xT' yT yT'}
  (RS : [Γ ||-<l> AS ≅ AS']) (RT : [Γ ||-<l> AT ≅ AT'])
  (RxS : [RS | Γ ||- xS ≅ xS' : _]) (RyS : [RS | Γ ||- yS ≅ yS' : _])
  (RxT : [RT | Γ ||- xT ≅ xT' : _]) (RyT : [RT | Γ ||- yT ≅ yT' : _])
  (dom : [Γ ||-Prop tEqTy AS AT ≅ tEqTy AS' AT' :Prop]) :
  [Γ ||-Prop eqTyId AS xS yS AT xT yT ≅ eqTyId AS' xS' yS' AT' xT' yT' :Prop].
Proof.
  destruct (escapeProp dom) as (tD & tD' & cD).
  unfold eqTyId, eqTyIdRest; apply restRed1; tea.
  intros X hX cX; exact (escapeProp (idBody RS RT RxS RyS RxT RyT cD hX cX)).
Qed.

Lemma eqTySameId {Γ B B'} (IB : [Γ ||-Id<l> B ≅ B'])
  (ih : forall C C' (RC : [Γ ||-<l> C ≅ C']), eqTyPair Γ (IdRedTy.tyL IB) (IdRedTy.tyR IB) C C')
  {C C'} (RC : [Γ ||-<l> C ≅ C']) :
  isHeadType (whredtyL RC).(tyred_whnf) ->
  head_eqb (whredtyL (LRId' IB)).(tyred_whnf) (whredtyL RC).(tyred_whnf) = true ->
  eqTyWh (LRId' IB) RC.
Proof.
  intros wC hh; unfold eqTyWh.
  remember (whredtyL RC).(tyred_whnf) as CL eqn:eCL.
  destruct wC as [s|gr F G| | |gr F G|F x y|gr F G|F| |P]; cbn in hh; try discriminate hh.
  destruct (invLR_whnfEq RC IdType (eq_sym eCL)) as [IC [eRC eA ex ey]]; subst RC;
    cbn in eA, ex, ey |- *.
  subst F x y.
  destruct (ih _ _ (IdRedTy.tyRed IC)) as [dBC dCB].
  split.
  - exact (idRest (IdRedTy.tyRed IB) (IdRedTy.tyRed IC) (IdRedTy.lhsRed IB) (IdRedTy.rhsRed IB)
      (IdRedTy.lhsRed IC) (IdRedTy.rhsRed IC) dBC).
  - exact (idRest (IdRedTy.tyRed IC) (IdRedTy.tyRed IB) (IdRedTy.lhsRed IC) (IdRedTy.rhsRed IC)
      (IdRedTy.lhsRed IB) (IdRedTy.rhsRed IB) dCB).
Qed.

End IdRest.

(** ** The main theorem, at a level where the equalities of terms are reducible *)
Theorem eqTyRed_lvl {l} (E : forall Γ A A' (RA : [Γ ||-<l> A ≅ A']), eqRedStmt RA)
  {Γ B B'} (RB : [Γ ||-<l> B ≅ B']) :
  forall C C' (RC : [Γ ||-<l> C ≅ C']), eqTyPair Γ B B' C C'.
Proof.
  revert E; indLR RB.
  - intros h E C C' RC; apply (eqTyDispatch (LRU_ h) RC); exact (eqTySameU h RC).
  - intros neB E C C' RC; apply (eqTyDispatch (LRne_ l neB) RC); intros _ hh; exfalso.
    destruct neB as [N rN N' rN' eqN]; cbn in hh.
    rewrite head_eqb_sym, (whne_head_eqb (convneu_whne eqN)) in hh; discriminate hh.
  - intros ΠB ihd ihc E C C' RC; apply (eqTyDispatch (LRPi' ΠB) RC).
    exact (eqTySamePi ΠB (fun Δ ρ h => @ihd Δ ρ h E) (fun Δ a b ρ h ha => @ihc Δ a b ρ h ha E) RC).
  - intros NB E C C' RC; apply (eqTyDispatch (LRNat_ l NB) RC); exact (eqTySameNat NB RC).
  - intros NB E C C' RC; apply (eqTyDispatch (LREmpty_ l NB) RC); exact (eqTySameEmpty NB RC).
  - intros ΣB ihd ihc E C C' RC; apply (eqTyDispatch (LRSig' ΣB) RC).
    exact (eqTySameSig ΣB (fun Δ ρ h => @ihd Δ ρ h E) (fun Δ a b ρ h ha => @ihc Δ a b ρ h ha E) RC).
  - intros IB ih E C C' RC; apply (eqTyDispatch (LRId' IB) RC); exact (eqTySameId E IB (ih E) RC).
  - intros ΣB ihd ihc E C C' RC; apply (eqTyDispatch (LRSigW' ΣB) RC).
    exact (eqTySameSigW ΣB (fun Δ ρ h => @ihd Δ ρ h E) (fun Δ a b ρ h ha => @ihc Δ a b ρ h ha E) RC).
  - intros LB ih E C C' RC; apply (eqTyDispatch (LRList' LB) RC); exact (eqTySameList LB (ih E) RC).
  - intros PB E C C' RC; apply (eqTyDispatch (LRPropSort_ l PB) RC); exact (eqTySamePropSort PB RC).
  - intros PB E C C' RC; apply (eqTyDispatch (LRPrf_ l PB) RC); exact (eqTySamePrf PB RC).
Qed.

(** ** Level by level *)
Corollary eqTyRedLR0 : eqTyRedStmt zero.
Proof.
  intros Γ B B' C C' RB RC.
  exact (fst (eqTyRed_lvl (fun Γ0 A A' RA => eqRed0 RA) RB C C' RC)).
Qed.

Theorem eqRedLR {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) : eqRedStmt RA.
Proof. apply eqRed_gen; intros l' h; destruct h; exact eqTyRedLR0. Qed.

Theorem eqTyRedLR {l} : eqTyRedStmt l.
Proof.
  intros Γ B B' C C' RB RC.
  exact (fst (eqTyRed_lvl (fun Γ0 A A' RA => eqRedLR RA) RB C C' RC)).
Qed.

End EqTyRed.
