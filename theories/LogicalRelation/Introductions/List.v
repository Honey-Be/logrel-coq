(** * LogRel.LogicalRelation.Introductions.List : reducibility of list types, nil, cons and the
    list eliminator (graded fork, stage I4). *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe SimpleArr Application.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

(** Substitution facts for the cons hypothesis of the eliminator. *)

Lemma consHyp_inst1 gq gr A P hd :
  (tProd gq (tList A⟨↑⟩) (arr gr P[tRel 0 .: (↑ >> (↑ >> tRel))] P[consVars A .: (↑ >> (↑ >> tRel))]))[hd..]
  = tProd gq (tList A) (arr gr P[tRel 0 .: (↑ >> (↑ >> tRel))] P[consVars A .: (↑ >> (↑ >> tRel))])[up_term_term hd..].
Proof.
  cbn. f_equal. f_equal. now asimpl.
Qed.

Lemma consHyp_inst2 gr A P hd tl :
  (arr gr P[tRel 0 .: (↑ >> (↑ >> tRel))] P[consVars A .: (↑ >> (↑ >> tRel))])[up_term_term hd..][tl..]
  = arr gr P[tl..] P[(tCons A hd tl)..].
Proof.
  unfold consVars; cbn. f_equal.
  - now asimpl.
  - asimpl. now rewrite <- !rinstInst'_term.
Qed.

Section ListRed.
  Context `{GenericTypingProperties}.

  Lemma ListRed0 {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) : [Γ ||-List<l> tList A ≅ tList A'].
  Proof.
    unshelve refine {| ListRedTy.parL := A ; ListRedTy.parR := A' ; ListRedTy.parRed := RA |}.
    all: escape; first [eapply redtywf_refl; now eapply wft_list | now eapply convty_list | typeclasses eauto].
  Defined.

  Lemma ListRed {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) : [Γ ||-<l> tList A ≅ tList A'].
  Proof. apply LRList'; now eapply ListRed0. Defined.

  Lemma ListCongRedU@{i j k l} {Γ l A A'}
      (RU : [LogRel@{i j k l} l | Γ ||- U ≅ U])
      (RU' := invLRU RU)
      (RA : [LogRel@{i j k l} (URedTy.level RU') | Γ ||- A ≅ A']) :
    [RU | _ ||- A ≅ A' : U] ->
    [RU | _ ||- tList A ≅ tList A' : U].
  Proof.
    intros RAU.
    enough [LRU_ RU' | _ ||- tList A ≅ tList A': U] by now eapply irrLREq.
    escape.
    unshelve eexists {| URedTm.te := tList A |} {| URedTm.te := tList A' |}; cbn.
    2,4: constructor.
    1,2: eapply redtmwf_refl.
    1-3: gtyping.
    unshelve eapply redTyRecBwd, ListRed.
    now eapply cumLR.
  Qed.

  Lemma nilRed0 {Γ l X Y A' A''} (LA : [Γ ||-List<l> X ≅ Y])
    (wfA' : [Γ |- A']) (wfA'' : [Γ |- A''])
    (eq' : [Γ |- LA.(ListRedTy.parL) ≅ A']) (eq'' : [Γ |- LA.(ListRedTy.parL) ≅ A'']) :
    [LRList' LA | Γ ||- tNil A' ≅ tNil A'' : _].
  Proof.
    pose proof (Rp := LA.(ListRedTy.parRed)); escape.
    assert [Γ |- tList A' ≅ tList (ListRedTy.parL LA)] by (eapply convty_list; now symmetry).
    assert [Γ |- tList A'' ≅ tList (ListRedTy.parL LA)] by (eapply convty_list; now symmetry).
    exists (tNil A') (tNil A'').
    1,2: eapply redtmwf_refl; cbn; eapply ty_conv; [now eapply ty_nil|tea].
    - cbn. transitivity (tNil (ListRedTy.parL LA)); [symmetry|]; now eapply convtm_nil.
    - now constructor.
  Qed.

  Lemma consRed0 {Γ l X Y A' A'' hd hd' tl tl'} (LA : [Γ ||-List<l> X ≅ Y])
    (wfA' : [Γ |- A']) (wfA'' : [Γ |- A''])
    (eq' : [Γ |- LA.(ListRedTy.parL) ≅ A']) (eq'' : [Γ |- LA.(ListRedTy.parL) ≅ A''])
    (Rhd : [LA.(ListRedTy.parRed) | Γ ||- hd ≅ hd' : _])
    (Rtl : [LRList' LA | Γ ||- tl ≅ tl' : _]) :
    [LRList' LA | Γ ||- tCons A' hd tl ≅ tCons A'' hd' tl' : _].
  Proof.
    pose proof (Rp := LA.(ListRedTy.parRed)); pose proof (whredL_conv (LRList' LA)); escape.
    cbn in *.
    assert [Γ |- tList A' ≅ tList (ListRedTy.parL LA)] by (eapply convty_list; now symmetry).
    assert [Γ |- tList A'' ≅ tList (ListRedTy.parL LA)] by (eapply convty_list; now symmetry).
    assert [Γ |- tl ≅ tl' : tList (ListRedTy.parL LA)] by now eapply convtm_conv.
    assert [Γ |- tl : tList (ListRedTy.parL LA)] by now eapply ty_conv.
    assert [Γ |- tl' : tList (ListRedTy.parL LA)] by now eapply ty_conv.
    exists (tCons A' hd tl) (tCons A'' hd' tl').
    1,2: eapply redtmwf_refl; cbn; eapply ty_conv; [eapply ty_cons|tea]; tea.
    1-4: eapply ty_conv; tea; now eapply convty_list.
    - cbn. transitivity (tCons (ListRedTy.parL LA) hd tl); [symmetry|]; eapply convtm_cons; tea.
      1: now eapply lrefl.
      now eapply lrefl.
    - econstructor; tea.
  Qed.

  Lemma nilListRed {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) :
    [ListRed RA | Γ ||- tNil A ≅ tNil A' : _].
  Proof.
    escape; eapply nilRed0; cbn; tea; now eapply lrefl.
  Qed.

  Lemma consListRed {Γ l A A' hd hd' tl tl'} (RA : [Γ ||-<l> A ≅ A'])
    (Rhd : [RA | Γ ||- hd ≅ hd' : _])
    (Rtl : [ListRed RA | Γ ||- tl ≅ tl' : _]) :
    [ListRed RA | Γ ||- tCons A hd tl ≅ tCons A' hd' tl' : _].
  Proof.
    escape; eapply consRed0; cbn; tea; now eapply lrefl.
  Qed.


Section ListElimRedEq.
  Context {Γ gp gq gr l A A' P Q hn hn' hc hc'}
    (RA : [Γ ||-<l> A ≅ A'])
    (RL := ListRed RA)
    (WtP : [Γ ,, tList A |- P])
    (WtQ : [Γ ,, tList A' |- Q])
    (eqPQ : [Γ,, tList A |- P ≅ Q])
    (RPQext : forall t u (Rtu : [Γ ||-<l> t ≅ u : _ | RL]),
      [Γ ||-<l> P[t..] ≅ Q[u..]])
    (RPQn := RPQext _ _ (nilListRed RA))
    (Rhn : [Γ ||-<l> hn ≅ hn' : _ | RPQn])
    (RPQc : [Γ ||-<l> elimConsHypTy gp gq gr A P ≅ elimConsHypTy gp gq gr A' Q])
    (Rhc : [Γ ||-<l> hc ≅ hc' : _ | RPQc ]).

  #[local]
  Lemma RPext : forall t u (Rtu : [Γ ||-<l> t ≅ u : _ | RL]),
      [Γ ||-<l> P[t..] ≅ P[u..]].
  Proof.
    intros; etransitivity; [|symmetry];  eapply RPQext; tea; now eapply urefl.
  Qed.

  Lemma listElimConsStep {hd hd' tl tl'}
    (Rhd : [RA | Γ ||- hd ≅ hd' : _])
    (Rtl : [RL | Γ ||- tl ≅ tl' : _])
    (RPcons : [Γ ||-<l> P[(tCons A hd tl)..] ≅ Q[(tCons A' hd' tl')..]])
    (ih : [RPQext _ _ Rtl | Γ ||- tListElim gp gq gr A P hn hc tl ≅ tListElim gp gq gr A' Q hn' hc' tl' : _]) :
    [RPcons | Γ ||- tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)
      ≅ tApp gr (tApp gq (tApp gp hc' hd') tl') (tListElim gp gq gr A' Q hn' hc' tl') : _].
  Proof.
    unfold elimConsHypTy in RPQc, Rhc.
    pose proof (R1 := codSubst RPQc Rhd).
    pose proof (A1 := appcongTerm RPQc Rhc Rhd R1).
    assert (R1' : [Γ ||-<l> tProd gq (tList A) (arr gr P[tRel 0 .: (↑ >> (↑ >> tRel))] P[consVars A .: (↑ >> (↑ >> tRel))])[up_term_term hd..]
      ≅ tProd gq (tList A') (arr gr Q[tRel 0 .: (↑ >> (↑ >> tRel))] Q[consVars A' .: (↑ >> (↑ >> tRel))])[up_term_term hd'..]]).
    1: rewrite <- 2!consHyp_inst1; exact R1.
    pose proof (A1' := irrLREq R1 R1' (consHyp_inst1 _ _ _ _ _) A1).
    pose proof (R2 := codSubst R1' Rtl).
    pose proof (A2 := appcongTerm R1' A1' Rtl R2).
    assert (R2' : [Γ ||-<l> arr gr P[tl..] P[(tCons A hd tl)..] ≅ arr gr Q[tl'..] Q[(tCons A' hd' tl')..]]).
    1: now eapply ArrRedTy.
    pose proof (A2' := irrLREq R2 R2' (consHyp_inst2 _ _ _ _ _) A2).
    eapply simple_appcongTerm; tea.
  Qed.

  Lemma listElimRedEqAux :
    (forall t u (Rtu : [Γ ||-<l> t ≅ u : _ | RL]),
      [Γ ||-<l> tListElim gp gq gr A P hn hc t ≅ tListElim gp gq gr A' Q hn' hc' u : _ | RPQext _ _ Rtu ]) ×
    (forall t u (Rtu : ListPropEq (ListRed0 RA) t u) (RP : [Γ ||-<l> P[t..] ≅ Q[u..]]),
      [Γ ||-<l> tListElim gp gq gr A P hn hc t ≅ tListElim gp gq gr A' Q hn' hc' u : _ | RP ]).
  Proof.
    pose proof (whredL_conv RL); escape.
    assert [Γ |- tList A ≅ tList A'] by now eapply convty_list.
    assert [Γ |- hn' : Q[(tNil A')..]] by now eapply ty_conv.
    assert [Γ |- hc' : elimConsHypTy gp gq gr A' Q] by now eapply ty_conv.
    apply ListRedEqInduction.
    - intros t u nfL nfR redL redR eqnf prop ih.
      set (Rtu := Build_ListRedTmEq _ _ redL redR eqnf prop : [Γ ||-<l> t ≅ u : _ | RL]).
      pose proof (redTmFwd' Rtu) as []; eapply redSubstTmEq.
      + unshelve eapply irrLRConv, ih;
        first [eapply RPQext| eapply RPext]; tea; now symmetry.
      + eapply redtm_listElim; tea; exact (tmr_wf_red redL).
      + eapply redtm_listElim; tea.
        eapply redtm_conv; [exact (tmr_wf_red redR)|tea].
    - intros P0 P0' wfP0 wfP0' eqP0 eqP0' RP; cbn in *.
      assert [Γ |- A' ≅ P0'] by (etransitivity; [symmetry|]; tea).
      assert (Rn : [RL | Γ ||- tNil A ≅ tNil P0 : _]) by (eapply nilRed0; cbn; tea; now eapply lrefl).
      eapply redSubstTmEq.
      + eapply irrLRConv; [eapply (RPext _ _ Rn)| exact Rhn].
      + now eapply redtm_listElimNil.
      + now eapply redtm_listElimNil.
    - intros P0 P0' hd hd' tl tl' wfP0 wfP0' eqP0 eqP0' Rhd Rtl ih RP; cbn in *.
      assert [Γ |- A' ≅ P0'] by (etransitivity; [symmetry|]; tea).
      change [RL | Γ ||- tl ≅ tl' : _] in Rtl.
      change [RA | Γ ||- hd ≅ hd' : _] in Rhd.
      pose proof (Rcons := consListRed RA Rhd Rtl).
      assert (Rcons' : [RL | Γ ||- tCons A hd tl ≅ tCons P0 hd tl : _]).
      1: eapply consRed0; cbn; tea; [now eapply lrefl| now eapply lrefl| now eapply lrefl].
      pose proof (Rhd' := Rhd); pose proof (Rtl' := Rtl); escape.
      eapply redSubstTmEq.
      + eapply irrLRConv; [eapply (RPext _ _ Rcons')|].
        exact (listElimConsStep Rhd Rtl (RPQext _ _ Rcons) ih).
      + eapply redtm_listElimCons; tea.
      + eapply redtm_listElimCons; tea.
        all: try now eapply ty_conv.
    - intros n n' Rn RP0; cbn in *.
      eapply reflectLR.
      + destruct Rn; now eapply ty_listElim.
      + eapply ty_conv ; [| eapply escapeEq; now symmetry].
        destruct Rn; eapply ty_listElim; tea.
        now eapply ty_conv.
      + destruct Rn; now eapply convneu_listElim.
  Unshelve. all: exact (perLRTm RL).
  Qed.

  Lemma listElimRedEq :
    (forall t u (Rtu : [Γ ||-<l> t ≅ u : _ | RL]),
      [Γ ||-<l> tListElim gp gq gr A P hn hc t ≅ tListElim gp gq gr A' Q hn' hc' u : _ | RPQext _ _ Rtu ]).
  Proof. intros; now apply (fst listElimRedEqAux). Qed.
End ListElimRedEq.

End ListRed.

Arguments listElimConsStep {_ _ _ _ _ _ _ _ _ _ Γ gp gq gr l A A' P Q hn hn' hc hc'} RA RPQext RPQc Rhc {hd hd' tl tl'} Rhd Rtl RPcons ih.
