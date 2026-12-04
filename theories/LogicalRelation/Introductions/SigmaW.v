(** * LogRel.LogicalRelation.Introductions.SigmaW : reducibility of weak pairs and of [prodrec] *)
(** Graded fork, stage R2.  Weak pairs are compared through their Σ types: a pair annotated [A1 B1]
    is related to a pair of the reducible type [tSigW gr A B] when [tSigW gr A B ≅ tSigW gr A1 B1],
    not when the annotations are convertible one by one (the generic interface has no context
    conversion, so the components cannot be compared directly). *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Poly.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SigmaWRed.

Context `{GenericTypingProperties}.

Lemma redΣwdom {Γ gr F F' G G' l} : [Γ ||-<l> tSigW gr F G ≅ tSigW gr F' G'] -> [Γ ||-<l> F ≅ F'].
Proof.
  intros RΣ0; unshelve eapply (instKripke _ (normRedΣw RΣ0).(PolyRed.shpRed)).
  escape; gtyping.
Qed.

Lemma redΣwcod {Γ gr F F' G G' l} : [Γ ||-<l> tSigW gr F G ≅ tSigW gr F' G'] -> [Γ,, F ||-<l> G ≅ G'].
Proof.
  intros RΣ0; unshelve eapply (instKripkeFam _ (normRedΣw RΣ0).(PolyRed.posRed)).
  escape; gtyping.
Qed.

Lemma redΣwcodfst {Γ gr F F' G G' l} (RΣ: [Γ ||-<l> tSigW gr F G ≅ tSigW gr F' G']) [RA : [Γ ||-<l> F ≅ F']] [a a'] :
  [_ ||-<l> a ≅ a' : _ | RA] -> [Γ ||-<l> G[a..] ≅ G'[a'..]].
Proof.
  intros Ra.
  unshelve now eapply (instKripkeSubst (normRedΣw RΣ).(PolyRed.posRed)); eapply irrLR.
  apply (redΣwdom (LRSigW' (normRedΣw RΣ))).
Qed.

Lemma redΣwcodconv {Γ gr F F' G G' l} (RΣ: [Γ ||-<l> tSigW gr F G ≅ tSigW gr F' G']) [RA : [Γ ||-<l> F ≅ F']] [a a'] :
  [_ ||-<l> a ≅ a' : _ | RA] -> [Γ ||-<l> G[a..] ≅ G[a'..]].
Proof.
  intros Ra.
  unshelve now eapply (instKripkeSubst (kripkeLRlrefl (normRedΣw RΣ).(PolyRed.posRed))); eapply irrLR.
  apply (redΣwdom (LRSigW' (normRedΣw RΣ))).
Qed.

Lemma SigWRed {Γ gr F F' G G' l} (wfΓ : [|- Γ]) (PA : PolyRed Γ l F F' G G') :
  [Γ ||-<l> tSigW gr F G ≅ tSigW gr F' G'].
Proof.
  eapply LRSigW', mkParamRedTy; tea; intros; gtyping.
Qed.

(** Two weak pairs with arbitrary annotations, each convertible to the type at the level of Σ types,
    and with related components. *)
Lemma pairWCongRed' {Γ gr A A' B B' A1 B1 A2 B2 a a' b b' l}
  (RΣ0 : [Γ ||-<l> tSigW gr A B ≅ tSigW gr A' B'])
  (RΣ := normRedΣw RΣ0)
  (wfA1 : [Γ |- A1]) (wfB1 : [Γ,, A1 |- B1])
  (wfA2 : [Γ |- A2]) (wfB2 : [Γ,, A2 |- B2])
  (eq1 : [Γ |- tSigW gr A B ≅ tSigW gr A1 B1])
  (eq2 : [Γ |- tSigW gr A B ≅ tSigW gr A2 B2])
  (wta1 : [Γ |- a : A1]) (wtb1 : [Γ |- b : B1[a..]])
  (wta2 : [Γ |- a' : A2]) (wtb2 : [Γ |- b' : B2[a'..]])
  (RA : [Γ ||-<l> A ≅ A'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tPairW gr A1 B1 a b ≅ tPairW gr A2 B2 a' b' : _ | LRSigW' RΣ].
Proof.
  assert (wfΓ : [|-Γ]) by (escape; gtyping).
  pose proof (RB := redΣwcod RΣ0).
  escape.
  assert [Γ |- tPairW gr A1 B1 a b : tSigW gr A B].
  1: eapply ty_conv; [now eapply ty_pairW| now symmetry].
  assert [Γ |- tPairW gr A2 B2 a' b' : tSigW gr A B].
  1: eapply ty_conv; [now eapply ty_pairW| now symmetry].
  exists (tPairW gr A1 B1 a b) (tPairW gr A2 B2 a' b'); cbn.
  1,2: now eapply redtmwf_refl.
  - transitivity (tPairW gr A B a b).
    + symmetry; eapply convtm_pairW; tea; now eapply lrefl.
    + eapply convtm_pairW; tea.
  - pairw_req; tea; cbn; intros.
    + now unshelve now eapply irrLR, wkLR.
    + now unshelve now eapply irrLREq, wkLR; tea; rewrite subst_ren_subst_mixed.
Qed.

Lemma pairWCongRed {Γ gr A A' B B' a a' b b' l}
  (RΣ0 : [Γ ||-<l> tSigW gr A B ≅ tSigW gr A' B'])
  (RΣ := normRedΣw RΣ0)
  (RA : [Γ ||-<l> A ≅ A'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tPairW gr A B a b ≅ tPairW gr A' B' a' b' : _ | LRSigW' RΣ].
Proof.
  assert (wfΓ : [|-Γ]) by (escape; gtyping).
  pose proof (RB := redΣwcod RΣ0).
  pose proof (wtB' := escape (symmetry (instKripkeFamConv wfΓ RΣ.(PolyRed.posRed)))).
  pose proof (Rb' := Rb); escape.
  eapply (pairWCongRed' (A1:=A) (B1:=B) (A2:=A') (B2:=B') RΣ0); tea.
  - eapply lrefl; exact (escapeEq RΣ0).
  - eapply ty_conv; [tea| exact (escapeEq RA)].
  - eapply ty_conv; [tea| exact (escapeEq RBa)].
Qed.

(** The same, with the conversions of the annotations given by reducibility. *)
Lemma pairWCongRedSem {Γ gr A A' B B' A1 B1 A2 B2 a a' b b' l}
  (RΣ0 : [Γ ||-<l> tSigW gr A B ≅ tSigW gr A' B'])
  (RΣ1 : [Γ ||-<l> tSigW gr A B ≅ tSigW gr A1 B1])
  (RΣ2 : [Γ ||-<l> tSigW gr A B ≅ tSigW gr A2 B2])
  (RA : [Γ ||-<l> A ≅ A'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tPairW gr A1 B1 a b ≅ tPairW gr A2 B2 a' b' : _ | LRSigW' (normRedΣw RΣ0)].
Proof.
  assert (wfΓ : [|-Γ]) by (escape; gtyping).
  pose proof (RA1 := redΣwdom RΣ1); pose proof (RA2 := redΣwdom RΣ2).
  pose proof (wtB1 := escape (symmetry (instKripkeFamConv wfΓ (normRedΣw RΣ1).(PolyRed.posRed)))).
  pose proof (wtB2 := escape (symmetry (instKripkeFamConv wfΓ (normRedΣw RΣ2).(PolyRed.posRed)))).
  assert (Ra1 : [RA1 | Γ ||- a ≅ a : _]) by (eapply irrLR, lrefl; exact Ra).
  assert (Ra2 : [RA2 | Γ ||- a ≅ a' : _]) by (eapply irrLR; exact Ra).
  pose proof (RB1 := redΣwcodfst RΣ1 Ra1); pose proof (RB2 := redΣwcodfst RΣ2 Ra2).
  pose proof (eA1 := escapeEq RA1); pose proof (eA2 := escapeEq RA2).
  pose proof (eB1 := escapeEq RB1); pose proof (eB2 := escapeEq RB2).
  pose proof (e1 := escapeEq RΣ1); pose proof (e2 := escapeEq RΣ2).
  pose proof (Rb' := Rb); pose proof (Ra' := Ra); escape.
  unshelve eapply (pairWCongRed' RΣ0 _ _ _ _ e1 e2 _ _ _ _ RA RBa Ra Rb); tea.
  all: eapply ty_conv; tea.
Qed.

(** [prodrec] on related whnfs of a weak Σ type. *)
Section ProdRec.
  Context {Γ l} {r gr : grade} {A A' B B' C C' u u'}
    (RΣ0 : [Γ ||-<l> tSigW gr A B ≅ tSigW gr A' B'])
    (RΣ := normRedΣw RΣ0)
    (wfC : [Γ,, tSigW gr A B |- C])
    (wfC' : [Γ,, tSigW gr A' B' |- C'])
    (eqC : [Γ,, tSigW gr A B |- C ≅ C'])
    (RC : forall {t t'} (Rt : [Γ ||-<l> t ≅ t' : _ | LRSigW' RΣ]), [Γ ||-<l> C[t..] ≅ C'[t'..]])
    (wtu : [Γ,, A,, B |- u : prodRecMotive gr A B C])
    (wtu' : [Γ,, A',, B' |- u' : prodRecMotive gr A' B' C'])
    (equ : [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C])
    (Ru : forall {a a' b b'} (RA : [Γ ||-<l> A ≅ A']) (Ra : [Γ ||-<l> a ≅ a' : _ | RA])
      (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..]]) (Rb : [Γ ||-<l> b ≅ b' : _ | RBa])
      (RCab : [Γ ||-<l> C[(tPairW gr A B a b)..] ≅ C'[(tPairW gr A' B' a' b')..]]),
      [Γ ||-<l> u[b .: a..] ≅ u'[b' .: a'..] : _ | RCab]).

  Lemma prodRecPropCongRed {t t'}
    (Rt : [Γ ||-<l> t ≅ t' : _ | LRSigW' RΣ])
    (Ptt' : SigWPropEq (ParamRedTy.toPack RΣ) t t')
    (RCt : [Γ ||-<l> C[t..] ≅ C'[t'..]]) :
    [Γ ||-<l> tProdRec r gr C t u ≅ tProdRec r gr C' t' u' : _ | RCt].
  Proof.
    assert (wfΓ : [|-Γ]) by (escape; gtyping).
    pose proof (RA := redΣwdom RΣ0).
    pose proof (RB := redΣwcod RΣ0).
    pose proof (wtB' := escape (symmetry (instKripkeFamConv wfΓ RΣ.(PolyRed.posRed)))).
    pose proof (wtA' := escape (urefl RA)).
    destruct Ptt' as [A0 A0' B0 B0' a a' b b' wfA0 wfB0 wta wtb wfA0' wfB0' wta' wtb' eq0 eq0' rfst rsnd|n n' Rn];
      cbn in *.
    - pose proof (Ra := instKripkeTm wfΓ rfst); cbn in Ra.
      pose proof (RBa := redΣwcodfst RΣ0 Ra).
      pose proof (RBaa := redΣwcodconv RΣ0 Ra).
      assert (Rb : [Γ ||-<l> b ≅ b' : _ | RBa]).
      { pose proof (rsnd _ wk_id wfΓ) as hb; cbn -[wk_id] in hb.
        rewrite <-(wk_id_ren_on Γ b), <-(wk_id_ren_on Γ b').
        eapply irrLREq; [|exact hb]; now rewrite <- eq_subst_scons. }
      pose proof (Ra' := fst (irrLR _ RA _ _) Ra).
      pose proof (RCp := RC _ _ (pairWCongRed RΣ0 RA RBa Ra' Rb)).
      assert (Raa : [RA | Γ ||- a ≅ a : _]) by now eapply irrLR, lrefl.
      pose proof (RBa0 := redΣwcodfst RΣ0 Raa).
      assert (Rbb : [RBa0 | Γ ||- b ≅ b : _]).
      1: eapply irrLR, lrefl; exact (fst (irrLR _ RBa0 _ _) Rb).
      assert (Rpp0 : [Γ ||-<l> tPairW gr A B a b ≅ tPairW gr A0 B0 a b : _ | LRSigW' RΣ]).
      { pose proof (escapeEq RΣ0); pose proof RB; escape.
        unshelve eapply (pairWCongRed' RΣ0 _ _ _ _ _ _ _ _ _ _ RA RBa0 Raa Rbb); tea; now eapply lrefl. }
      assert (Rtt : [Γ ||-<l> tPairW gr A0 B0 a b ≅ tPairW gr A0 B0 a b : _ | LRSigW' RΣ]).
      1: eapply irrLR; eapply urefl; exact Rpp0.
      pose proof (RC00 := RC _ _ Rtt).
      pose proof (RCpp0 := RC _ _ Rpp0).
      pose proof (escapeEq RΣ0); pose proof RB; escape.
      assert [Γ |- tSigW gr A' B' ≅ tSigW gr A0' B0'].
      1: etransitivity; [symmetry|]; tea.
      eapply redSubstTmEq; cycle 1.
      + eapply (redtm_prodRecBeta (A := A) (B := B) (C := C) (A' := A0) (B' := B0)); tea.
      + eapply (redtm_prodRecBeta (A := A') (B := B') (C := C') (A' := A0') (B' := B0')); tea.
        * eapply ty_conv; [|exact (escapeEq RA)]; tea.
        * eapply ty_conv; [|exact (escapeEq RBa)]; tea.
      + eapply irrLRConv; [|exact (Ru _ _ _ _ RA Ra' RBa Rb RCp)].
        etransitivity; [exact RCpp0|]; symmetry; exact RC00.
    - assert [Γ |- tSigW gr A B ≅ tSigW gr A' B'] by (escape; tea).
      destruct Rn as [wtn wtn' convn]; cbn in *.
      escape.
      eapply reflectLR.
      + eapply (ty_prodRec (A := A) (B := B)); tea.
      + eapply ty_conv; [|symmetry; tea].
        eapply (ty_prodRec (A := A') (B := B')); tea.
        now eapply ty_conv.
      + now eapply (convneu_prodRec (A := A) (B := B)).
  Qed.

  Lemma prodRecCongRed {t t'}
    (Rt : [Γ ||-<l> t ≅ t' : _ | LRSigW' RΣ])
    (RCt : [Γ ||-<l> C[t..] ≅ C'[t'..]]) :
    [Γ ||-<l> tProdRec r gr C t u ≅ tProdRec r gr C' t' u' : _ | RCt].
  Proof.
    pose proof (redTmFwd' Rt) as [Rtnf Rnf Rnft' _ _].
    pose proof (RA := redΣwdom RΣ0).
    pose proof (RB := redΣwcod RΣ0).
    eapply redSubstTmEq.
    + eapply irrLRConv.
      2: exact (prodRecPropCongRed Rnf Rt.(SigWRedTmEq.prop) (RC _ _ Rnf)).
      etransitivity; [eapply (RC _ t')|symmetry; eapply (RC _ t' Rt)].
      etransitivity; [exact Rnf| exact Rnft'].
    + escape; eapply (redtm_prodRec (A := A) (B := B)); tea.
      eapply tmr_wf_red; exact (whredtmL Rt).(tmred_whnf_red).
    + assert (wfΓ : [|-Γ]) by (escape; gtyping).
      pose proof (wtB' := escape (symmetry (instKripkeFamConv wfΓ RΣ.(PolyRed.posRed)))).
      escape; eapply (redtm_prodRec (A := A') (B := B')); tea.
      eapply redtm_conv; [eapply tmr_wf_red; exact (whredtmR Rt).(tmred_whnf_red)|].
      exact (escapeEq RΣ0).
  Qed.
End ProdRec.

End SigmaWRed.
