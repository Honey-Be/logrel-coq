(** * LogRel.Validity.Introductions.List : validity of list types, nil, cons and the list
    eliminator (graded fork, stage I4). *)
From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe SimpleArr Application List.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe Pi SimpleArr ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma subst_listElim {gp gq gr A P hn hc t σ} :
  (tListElim gp gq gr A P hn hc t)[σ] = tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] t[σ].
Proof. reflexivity. Qed.

Lemma subst_list_shift {A ρ} : (tList A⟨↑⟩)[ρ] = tList A[↑ >> ρ].
Proof. cbn; f_equal; now asimpl. Qed.

Lemma consHyp_P1_subst {P ρ} :
  P[tRel 0 .: (↑ >> (↑ >> tRel))][ρ] = P[ρ var_zero .: ↑ >> (↑ >> ρ)].
Proof. now asimpl. Qed.

Lemma consHyp_P2_subst {A P ρ} :
  P[consVars A .: (↑ >> (↑ >> tRel))][ρ] = P[tCons A[↑ >> (↑ >> ρ)] (ρ 1) (ρ 0) .: ↑ >> (↑ >> ρ)].
Proof.
  unfold consVars; asimpl; apply ext_term; intros [|n]; cbn; [|reflexivity].
  f_equal; now asimpl.
Qed.

Section List.
Context `{GenericTypingProperties}.

Lemma ListValid {Γ Γ' l A A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A' | VΓ]) :
  [Γ ||-v<l> tList A ≅ tList A' | VΓ].
Proof.
  unshelve econstructor; intros; cbn; now eapply ListRed, validTyExt.
Defined.

Lemma ListValidU {Γ Γ' A A'} (VΓ : [||-v Γ ≅ Γ'])
  (VAU : [Γ ||-v<one> A ≅ A' : U | VΓ | UValid VΓ]) :
  [Γ ||-v<one> tList A ≅ tList A' : U | VΓ | UValid VΓ].
Proof.
  constructor; intros; instValid Vσσ'.
  unshelve eapply ListCongRedU; refold; tea.
  eapply UnivEq; exact RVAU.
Qed.

Lemma nilValid {Γ Γ' l A B A' A''} (VΓ : [||-v Γ ≅ Γ'])
  (VA : [Γ ||-v<l> A ≅ B | VΓ])
  (VA' : [Γ ||-v<l> A ≅ A' | VΓ])
  (VA'' : [Γ ||-v<l> A ≅ A'' | VΓ]) :
  [Γ ||-v<l> tNil A' ≅ tNil A'' : tList A | VΓ | ListValid VΓ VA].
Proof.
  constructor; intros; instValid Vσσ'; cbn; escape.
  eapply nilRed0; cbn; tea.
Qed.

Lemma consValid {Γ Γ' l A B A' A'' hd hd' tl tl'} (VΓ : [||-v Γ ≅ Γ'])
  (VA : [Γ ||-v<l> A ≅ B | VΓ])
  (VA' : [Γ ||-v<l> A ≅ A' | VΓ])
  (VA'' : [Γ ||-v<l> A ≅ A'' | VΓ])
  (Vhd : [Γ ||-v<l> hd ≅ hd' : A | VΓ | VA])
  (Vtl : [Γ ||-v<l> tl ≅ tl' : tList A | VΓ | ListValid VΓ VA]) :
  [Γ ||-v<l> tCons A' hd tl ≅ tCons A'' hd' tl' : tList A | VΓ | ListValid VΓ VA].
Proof.
  constructor; intros; instValid Vσσ'; cbn; escape.
  eapply consRed0; cbn; tea.
Qed.

Section ListElimValid.
  Context {Γ Γ' l A A'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [Γ ||-v<l> A ≅ A' | VΓ])
    (VL := ListValid VΓ VA)
    (VΓL := validSnoc VΓ VL)
    (VΓA := validSnoc VΓ VA).

  Lemma ListWkValid : [Γ,, A ||-v<l> tList A⟨↑⟩ ≅ tList A'⟨↑⟩ | VΓA].
  Proof.
    constructor; intros Δ wfΔ ρ ρ' [Vσ _].
    rewrite 2!subst_list_shift; exact (ListRed (validTyExt VA wfΔ Vσ)).
  Defined.

  Context {P P'} (VP : [Γ,, tList A ||-v<l> P ≅ P' | VΓL]).

  Let VΓAL := validSnoc VΓA ListWkValid.

  Lemma consHypP1Valid :
    [Γ,, A,, tList A⟨↑⟩ ||-v<l> P[tRel 0 .: (↑ >> (↑ >> tRel))] ≅ P'[tRel 0 .: (↑ >> (↑ >> tRel))] | VΓAL].
  Proof.
    constructor; intros Δ wfΔ ρ ρ' [Vt Rb].
    pose proof Vt as [Vσ Ra].
    rewrite 2!consHyp_P1_subst.
    eapply (validTyExt VP); unshelve eapply (consSubst _ wfΔ Vσ VL).
    eapply irrLREq; [|exact Rb]; exact subst_list_shift.
  Qed.

  Lemma consHypP2Valid :
    [Γ,, A,, tList A⟨↑⟩ ||-v<l> P[consVars A .: (↑ >> (↑ >> tRel))] ≅ P'[consVars A' .: (↑ >> (↑ >> tRel))] | VΓAL].
  Proof.
    constructor; intros Δ wfΔ ρ ρ' [Vt Rb].
    pose proof Vt as [Vσ Ra].
    rewrite 2!consHyp_P2_subst.
    eapply (validTyExt VP); unshelve eapply (consSubst _ wfΔ Vσ VL).
    eapply consListRed; [exact Ra|].
    eapply irrLREq; [|exact Rb]; exact subst_list_shift.
  Qed.

  Lemma elimConsHypTyValid {gp gq gr} :
    [Γ ||-v<l> elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' P' | VΓ].
  Proof.
    unfold elimConsHypTy.
    unshelve eapply PiValid; [exact VA|].
    unshelve eapply PiValid; [exact ListWkValid|].
    eapply simpleArrValid.
    + exact consHypP1Valid.
    + exact consHypP2Valid.
  Qed.

  Lemma nilValidL : [Γ ||-v<l> tNil A ≅ tNil A' : tList A | VΓ | VL].
  Proof. eapply nilValid; [now eapply lrefl| exact VA]. Qed.

  Lemma listElimCongValid {gp gq gr hn hn' hc hc'}
    (VPn := substS VP nilValidL)
    (Vhn : [Γ ||-v<l> hn ≅ hn' : P[(tNil A)..] | VΓ | VPn])
    (Vhc : [Γ ||-v<l> hc ≅ hc' : _ | VΓ | elimConsHypTyValid (gp:=gp) (gq:=gq) (gr:=gr)])
    {t t'}
    (Vt : [Γ ||-v<l> t ≅ t' : tList A | VΓ | VL])
    (VPt := substS VP Vt) :
    [Γ ||-v<l> tListElim gp gq gr A P hn hc t ≅ tListElim gp gq gr A' P' hn' hc' t' : _ | VΓ | VPt].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite 2!subst_listElim.
    pose (RA := validTyExt VA wfΔ Vσσ').
    pose proof (Rt := validTmExt Vt wfΔ Vσσ').
    pose proof (Rhn := validTmExt Vhn wfΔ Vσσ').
    pose proof (Rhc := validTmExt Vhc wfΔ Vσσ').
    pose proof (RPQc := validTyExt (elimConsHypTyValid (gp:=gp) (gq:=gq) (gr:=gr)) wfΔ Vσσ').
    pose proof (RPl := validTyExt VP _ (liftSubst' VL (lrefl Vσσ'))).
    pose proof (RP := validTyExt VP _ (liftSubst' VL Vσσ')).
    (* the motive on the right, in the context extended with [tList A'] *)
    assert (WtQ : [Δ,, tList A'[σ'] |- P'[up_term_term σ']]).
    { pose proof (Vs := liftSubst' (symValidTy' VL) (symSubst _ _ _ wfΔ Vσσ')).
      set (wfΔ' := wfc_cons _ _) in Vs.
      now unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vs))). }
    assert (RPQext : forall u u' (Ruu' : [ListRed RA | Δ ||- u ≅ u' : _]),
      [Δ ||-<l> P[up_term_term σ][u..] ≅ P'[up_term_term σ'][u'..]]).
    { intros u u' Ruu'; rewrite 2!up_single_subst.
      eapply (validTyExt VP); unshelve eapply (consSubst _ wfΔ Vσσ' VL); exact Ruu'. }
    assert (RPQc' : [Δ ||-<l> elimConsHypTy gp gq gr A[σ] P[up_term_term σ] ≅ elimConsHypTy gp gq gr A'[σ'] P'[up_term_term σ']])
      by (rewrite <- 2!elimConsHypTy_subst; exact RPQc).
    assert (Rhc' : [RPQc' | Δ ||- hc[σ] ≅ hc'[σ'] : _]) by (eapply irrLREq; [|exact Rhc]; now rewrite <- elimConsHypTy_subst).
    assert (Rhn' : [RPQext _ _ (nilListRed RA) | Δ ||- hn[σ] ≅ hn'[σ'] : _]).
    { eapply irrLREq; [|exact Rhn]; now rewrite singleSubstComm'. }
    escape.
    eapply irrLREq; [now rewrite singleSubstComm'|].
    unshelve eapply (listElimRedEq RA _ _ _ RPQext Rhn' RPQc' Rhc'); tea.
  Qed.

End ListElimValid.

Section ListElimRedValid.
  Context {Γ l gp gq gr A P hn hc}
    (VΓ : [||-v Γ])
    (VA : [Γ ||-v<l> A | VΓ])
    (VL := ListValid VΓ VA)
    (VΓL := validSnoc VΓ VL)
    (VP : [Γ,, tList A ||-v<l> P | VΓL])
    (VPn := substS VP (nilValidL VΓ VA))
    (Vhn : [Γ ||-v<l> hn : P[(tNil A)..] | VΓ | VPn])
    (Vhc : [Γ ||-v<l> hc : _ | VΓ | elimConsHypTyValid VΓ VA VP (gp:=gp) (gq:=gq) (gr:=gr)]).

  Lemma listElimNilValid {A0} (VA0 : [Γ ||-v<l> A ≅ A0 | VΓ]) :
    [Γ ||-v<l> tListElim gp gq gr A P hn hc (tNil A0) ≅ hn : _ | VΓ | substS VP (nilValid VΓ VA VA0 VA0)].
  Proof.
    eapply redSubstValid.
    - constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite subst_listElim, singleSubstComm'.
      pose (RA := validTyExt VA wfΔ Vσσ').
      pose proof (RA0 := validTyExt VA0 wfΔ (lrefl Vσσ')).
      pose proof (Rhn := validTmExt Vhn wfΔ (lrefl Vσσ')).
      pose proof (Rhc := validTmExt Vhc wfΔ (lrefl Vσσ')).
      pose proof (RP := validTyExt VP _ (liftSubst' VL (lrefl Vσσ'))).
      escape.
      eapply redtm_listElimNil; tea.
      + now rewrite <- (singleSubstComm' _ (tNil A) σ).
      + now rewrite <- elimConsHypTy_subst.
    - eapply irrValidTm; [|exact Vhn].
      exact (substS VP (nilValid VΓ VA VA VA0)).
  Qed.

  Lemma listElimConsValid {A0 hd tl} (VA0 : [Γ ||-v<l> A ≅ A0 | VΓ])
    (Vhd : [Γ ||-v<l> hd : A | VΓ | VA])
    (Vtl : [Γ ||-v<l> tl : tList A | VΓ | VL]) :
    [Γ ||-v<l> tListElim gp gq gr A P hn hc (tCons A0 hd tl) ≅
      tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl) : _ | VΓ
      | substS VP (consValid VΓ VA VA0 VA0 Vhd Vtl)].
  Proof.
    eapply redSubstValid.
    - constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite subst_listElim, singleSubstComm'.
      pose (RA := validTyExt VA wfΔ Vσσ').
      pose proof (RA0 := validTyExt VA0 wfΔ (lrefl Vσσ')).
      pose proof (Rhn := validTmExt Vhn wfΔ (lrefl Vσσ')).
      pose proof (Rhc := validTmExt Vhc wfΔ (lrefl Vσσ')).
      pose proof (Rhd := validTmExt Vhd wfΔ (lrefl Vσσ')).
      pose proof (Rtl := validTmExt Vtl wfΔ (lrefl Vσσ')).
      pose proof (RP := validTyExt VP _ (liftSubst' VL (lrefl Vσσ'))).
      escape.
      eapply redtm_listElimCons; tea.
      + now rewrite <- (singleSubstComm' _ (tNil A) σ).
      + now rewrite <- elimConsHypTy_subst.
    - constructor; intros Δ wfΔ σ σ' Vσσ'.
      cbn [subst_term].
      pose (RA := validTyExt VA wfΔ Vσσ').
      pose proof (Rhd := validTmExt Vhd wfΔ Vσσ').
      pose proof (Rtl := validTmExt Vtl wfΔ Vσσ').
      pose proof (Rhn := validTmExt Vhn wfΔ Vσσ').
      pose proof (Rhc := validTmExt Vhc wfΔ Vσσ').
      pose proof (RPQc := validTyExt (elimConsHypTyValid VΓ VA VP (gp:=gp) (gq:=gq) (gr:=gr)) wfΔ Vσσ').
      assert (RPQext : forall u u' (Ruu' : [ListRed RA | Δ ||- u ≅ u' : _]),
        [Δ ||-<l> P[up_term_term σ][u..] ≅ P[up_term_term σ'][u'..]]).
      { intros u u' Ruu'; rewrite 2!up_single_subst.
        eapply (validTyExt VP); unshelve eapply (consSubst _ wfΔ Vσσ' VL); exact Ruu'. }
      assert (RPQc' : [Δ ||-<l> elimConsHypTy gp gq gr A[σ] P[up_term_term σ] ≅ elimConsHypTy gp gq gr A[σ'] P[up_term_term σ']])
        by (rewrite <- 2!elimConsHypTy_subst; exact RPQc).
      assert (Rhc' : [RPQc' | Δ ||- hc[σ] ≅ hc[σ'] : _]) by (eapply irrLREq; [|exact Rhc]; now rewrite <- elimConsHypTy_subst).
      (* the motive at [tCons A hd tl] versus [tCons A0 hd tl] *)
      pose proof (Rc := consListRed RA Rhd Rtl).
      pose proof (VcA := consValid VΓ VA (lrefl VA) VA0 Vhd Vtl).
      pose proof (RPc := validTyExt (substS VP VcA) wfΔ Vσσ').
      pose proof (RPc0 := validTyExt (substS VP (consValid VΓ VA VA0 VA0 Vhd Vtl)) wfΔ Vσσ').
      eapply irrLRConv; [|unshelve eapply (listElimConsStep RA RPQext RPQc' Rhc' Rhd Rtl (RPQext _ _ Rc))].
      + assert (e : P[up_term_term σ][(tCons A[σ] hd[σ] tl[σ])..] = P[(tCons A hd tl)..][σ])
          by now rewrite singleSubstComm'.
        rewrite e; etransitivity; [exact RPc|symmetry; exact RPc0].
      + escape.
        assert (Rhn' : [RPQext _ _ (nilListRed RA) | Δ ||- hn[σ] ≅ hn[σ'] : _]).
        { eapply irrLREq; [|exact Rhn]; now rewrite singleSubstComm'. }
        unshelve eapply (listElimRedEq RA _ _ _ RPQext Rhn' RPQc' Rhc').
        all: tea.
        * pose proof (RPl := validTyExt VP _ (liftSubst' VL (lrefl Vσσ'))); now escape.
        * pose proof (Vs := liftSubst' (symValidTy' VL) (symSubst _ _ _ wfΔ Vσσ')).
          set (wfΔ' := wfc_cons _ _) in Vs.
          now unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vs))).
        * pose proof (RP := validTyExt VP _ (liftSubst' VL Vσσ')); now escape.
  Qed.

End ListElimRedValid.

End List.
