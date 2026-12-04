(** * LogRel.Validity.Introductions.SigmaW : validity of weak Σ types, weak pairs and [prodrec] *)
(** Graded fork, stage R2. *)
From Stdlib Require Import ssrbool CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe Poly SigmaW.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe Poly ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma subst_sigW {gr A B σ} : (tSigW gr A B)[σ] = tSigW gr A[σ] B[up_term_term σ].
Proof. reflexivity. Qed.

Lemma subst_pairW {gr A B a b σ} : (tPairW gr A B a b)[σ] = tPairW gr A[σ] B[up_term_term σ] a[σ] b[σ].
Proof. reflexivity. Qed.

Lemma subst_prodRec {r gr C t u σ} :
  (tProdRec r gr C t u)[σ] = tProdRec r gr C[up_term_term σ] t[σ] u[up_term_term (up_term_term σ)].
Proof. reflexivity. Qed.

Lemma prodRecMotive_scons2 gr A B C a b σ :
  (prodRecMotive gr A B C)[b .: (a .: σ)] = C[(tPairW gr A[σ] B[up_term_term σ] a b) .: σ].
Proof. unfold prodRecMotive, pairWVars; now asimpl. Qed.

Lemma prodRecMotive_split gr A B C ρ :
  (prodRecMotive gr A B C)[ρ] =
  C[(tPairW gr A[↑ >> (↑ >> ρ)] B[up_term_term (↑ >> (↑ >> ρ))] (ρ 1) (ρ 0)) .: ↑ >> (↑ >> ρ)].
Proof. unfold prodRecMotive, pairWVars; now asimpl. Qed.

Lemma upup_scons2 (P a b : term) (σ : nat -> term) :
  P[up_term_term (up_term_term σ)][b .: a..] = P[b .: (a .: σ)].
Proof. now asimpl. Qed.

Lemma subst_scons2_comm (P a b : term) (σ : nat -> term) :
  P[b .: a..][σ] = P[b[σ] .: (a[σ] .: σ)].
Proof. now asimpl. Qed.

Lemma subst_scons2_up (P a b : term) (σ : nat -> term) :
  P[b .: a..][σ] = P[up_term_term (up_term_term σ)][b[σ] .: a[σ]..].
Proof. now asimpl. Qed.

Section SigmaWCongRed.

Context `{GenericTypingProperties}.

Lemma validΣwdom {Γ Γ' F F' G G' l}
  {gr} {VΓ : [||-v Γ ≅ Γ']}
  (VΣ : [Γ ||-v<l> tSigW gr F G ≅ tSigW gr F' G' | VΓ]) :
  [Γ ||-v<l> F ≅ F' | VΓ].
Proof.
  constructor; intros ? wfΔ ?? Vσ; eapply redΣwdom, (validTyExt VΣ wfΔ Vσ).
Qed.

Lemma validΣwcod {Γ Γ' F F' G G' l}
  {gr} {VΓ : [||-v Γ ≅ Γ']}
  (VΣ : [Γ ||-v<l> tSigW gr F G ≅ tSigW gr F' G' | VΓ]) :
  [Γ,, F ||-v<l> G ≅ G' | validSnoc VΓ (validΣwdom VΣ)].
Proof.
  constructor; intros ? wfΔ ?? [Vσ hd].
  pose proof (RΠ := validTyExt VΣ wfΔ Vσ).
  rewrite 2!subst_sigW in RΠ.
  generalize (instKripkeSubst (normRedΣw RΠ).(PolyRed.posRed) _ hd).
  cbn -[wk1]; now rewrite 2!eta_up_single_subst.
Qed.

Lemma SigWRed {Γ Γ' F G F' G' l}
  (VΓ : [||-v Γ ≅ Γ'])
  (VF : [ Γ ||-v< l > F ≅ F' | VΓ ])
  (VG : [ Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF ])
  {gr Δ σ σ'} (wfΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ])
  : [ Δ ||-< l > (tSigW gr F G)[σ] ≅ (tSigW gr F' G')[σ'] ].
Proof.
  rewrite 2!subst_sigW; eapply LRSigW', substParamRedTy; tea.
  - intros; now eapply wft_sigW.
  - intros; now eapply convty_sigW.
Qed.

Lemma SigWValid {Γ gr Γ' F G F' G' l}
  (VΓ : [||-v Γ ≅ Γ'])
  (VF : [ Γ ||-v< l > F ≅ F' | VΓ ])
  (VG : [ Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF ])
  : [Γ ||-v< l > tSigW gr F G ≅ tSigW gr F' G' | VΓ].
Proof. constructor; intros; now eapply SigWRed. Qed.
End SigmaWCongRed.


Section SigWTmValidity.
  Context `{GenericTypingProperties}.

  Section Lemmas.
  Context {Γ Γ' F  F' G  G'} {VΓ : [||-v Γ ≅ Γ']}
    {VF : [ Γ ||-v< one > F ≅ F' | VΓ ]}
    (VU : [ Γ ,, F ||-v< one > U | validSnoc VΓ VF ])
    (VFeqU : [ Γ ||-v< one > F ≅ F' : U | VΓ | UValid VΓ ])
    (VGeqU : [ Γ ,, F ||-v< one > G ≅ G' : U | validSnoc VΓ VF | VU ]).

  Lemma SigWURedTm {gr Δ σ σ'} (tΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | tΔ])
    : URedTm zero Δ (tSigW gr F G)[σ].
  Proof.
    exists (tSigW gr F G)[σ].
    2: constructor.
    pose proof (Vuσσ := liftSubst' VF Vσ); instValid Vσ ; instValid Vuσσ; escape;
      eapply redtmwf_refl; cbn; now eapply ty_sigW.
  Defined.
  End Lemmas.

  Context {Γ Γ' F  F' G  G'} {gr : grade} {VΓ : [||-v Γ ≅ Γ']}
    {VF : [ Γ ||-v< one > F ≅ F' | VΓ ]}
    {VU : [ Γ ,, F ||-v< one > U | validSnoc VΓ VF ]}
    (VFU : [ Γ ||-v< one > F ≅ F' : U | VΓ | UValid VΓ ])
    (VGU : [ Γ ,, F ||-v< one > G ≅ G' : U | validSnoc VΓ VF | VU ]).

  Lemma SigWRedU {Δ σ σ'} (tΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | tΔ])
    : [ Δ ||-< one > (tSigW gr F G)[σ] ≅ (tSigW gr F' G')[σ'] : U | validTyExt (UValid VΓ) tΔ Vσ ].
  Proof.
    set (RΣ := SigWURedTm (gr:=gr) VU VFU VGU tΔ Vσ).
    pose (v := validSnoc VΓ (urefl VF)).
    unshelve epose (RΣ' := @SigWURedTm _ _ F' F' G' G' _ _ _ _ _ gr _ _ _ _ (urefl Vσ)).
    1-4: ltac2:(Control.enter irrValid).
    unshelve eexists RΣ RΣ'.
    - cbn; instValid Vσ; instValid (liftSubst' VF Vσ); escape; cbn in *.
      eapply convtm_sigW; tea.
    - unshelve (eapply redTyRecBwd, cumLR, SigWRed; tea).
      all: unshelve (eapply univValid; tea; irrValid).
      eapply UValid.
  Qed.

  Lemma SigWValidU : [ Γ ||-v< one > tSigW gr F G ≅ tSigW gr F' G' : U | VΓ | UValid VΓ ].
  Proof. econstructor; intros Δ tΔ  σ σ' Vσσ'; eapply SigWRedU. Qed.

End SigWTmValidity.


Section PairWValidity.
  Context `{GenericTypingProperties}.

  Lemma pairWCongValid {Γ Γ' gr A A' B B' A1 B1 A2 B2 a a' b b' l}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [Γ ||-v<l> A ≅ A' | VΓ])
    (VB : [Γ,, A ||-v<l> B ≅ B' | validSnoc VΓ VA])
    (VΣ := SigWValid (gr:=gr) VΓ VA VB)
    (VΣ1 : [Γ ||-v<l> tSigW gr A B ≅ tSigW gr A1 B1 | VΓ])
    (VΣ2 : [Γ ||-v<l> tSigW gr A B ≅ tSigW gr A2 B2 | VΓ])
    (Va : [Γ ||-v<l> a ≅ a' : A | VΓ | VA])
    (Vb : [Γ ||-v<l> b ≅ b' : B[a..] | VΓ | substS VB Va]) :
    [Γ ||-v<l> tPairW gr A1 B1 a b ≅ tPairW gr A2 B2 a' b' : _ | VΓ | VΣ].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite 2!subst_pairW.
    pose proof (RΣ := validTyExt VΣ wfΔ Vσσ').
    pose proof (RΣ1 := validTyExt VΣ1 wfΔ (lrefl Vσσ')).
    pose proof (RΣ2 := validTyExt VΣ2 wfΔ Vσσ').
    pose proof (RA := validTyExt VA wfΔ Vσσ').
    pose proof (Ra := validTmExt Va wfΔ Vσσ').
    pose proof (Rb := validTmExt Vb wfΔ Vσσ').
    assert (RBa : [Δ ||-<l> B[up_term_term σ][a[σ]..] ≅ B'[up_term_term σ'][a'[σ']..]]).
    { rewrite <-2!singleSubstComm'; exact (validTyExt (substS VB Va) wfΔ Vσσ'). }
    assert (Rb' : [RBa | Δ ||- b[σ] ≅ b'[σ'] : _]).
    { eapply irrLREq; [|exact Rb]; now rewrite singleSubstComm'. }
    eapply irrLREq; [|exact (pairWCongRedSem RΣ RΣ1 RΣ2 _ RBa Ra Rb')]; reflexivity.
  Qed.

End PairWValidity.


Section ProdRecValidity.
  Context `{GenericTypingProperties}.

  Context {Γ l} {gr : grade} {A B : term}
    (VΓ : [||-v Γ])
    (VA : [Γ ||-v<l> A | VΓ])
    (VB : [Γ,, A ||-v<l> B | validSnoc VΓ VA])
    (VΣ := SigWValid (gr:=gr) VΓ VA VB)
    (VΓAB := validSnoc (validSnoc VΓ VA) VB).

  Lemma pairWSubstRed {Δ σ σ' a a' b b'} (wfΔ : [|- Δ]) (Vσσ' : [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ])
    {RA : [Δ ||-<l> A[σ] ≅ A[σ']]} (Ra : [RA | Δ ||- a ≅ a' : _])
    {RB : [Δ ||-<l> B[a .: σ] ≅ B[a' .: σ']]} (Rb : [RB | Δ ||- b ≅ b' : _]) :
    [validTyExt VΣ wfΔ Vσσ' | Δ ||- tPairW gr A[σ] B[up_term_term σ] a b ≅ tPairW gr A[σ'] B[up_term_term σ'] a' b' : _].
  Proof.
    pose proof (RΣ := validTyExt VΣ wfΔ Vσσ').
    assert (RBa : [Δ ||-<l> B[up_term_term σ][a..] ≅ B[up_term_term σ'][a'..]]).
    { rewrite 2!up_single_subst; exact RB. }
    assert (Rb' : [RBa | Δ ||- b ≅ b' : _]).
    { eapply irrLREq; [|exact Rb]; now rewrite up_single_subst. }
    eapply irrLR; exact (pairWCongRed RΣ RA RBa Ra Rb').
  Qed.

  Context {C C'} (VC : [Γ,, tSigW gr A B ||-v<l> C ≅ C' | validSnoc VΓ VΣ]).

  Lemma prodRecMotiveValid :
    [Γ,, A,, B ||-v<l> prodRecMotive gr A B C ≅ prodRecMotive gr A B C' | VΓAB].
  Proof.
    constructor; intros Δ wfΔ ρ ρ' [Vt Rb].
    pose proof Vt as [Vσ Ra].
    assert (eB : forall ρ, B[↑ >> ρ] = B[((↑ >> ρ) var_zero) .: ↑ >> (↑ >> ρ)]) by (intros; now bsimpl).
    rewrite 2!prodRecMotive_split.
    eapply (validTyExt VC); unshelve eapply (consSubst _ wfΔ Vσ VΣ).
    unshelve eapply (pairWSubstRed wfΔ Vσ Ra).
    + rewrite <-2!eB; exact (validTyExt VB wfΔ Vt).
    + eapply irrLREq; [|exact Rb]; apply eB.
  Qed.

  Lemma prodRecCongValid {r t t' u u'}
    (Vt : [Γ ||-v<l> t ≅ t' : _ | VΓ | VΣ])
    (Vu : [Γ,, A,, B ||-v<l> u ≅ u' : _ | VΓAB | prodRecMotiveValid]) :
    [Γ ||-v<l> tProdRec r gr C t u ≅ tProdRec r gr C' t' u' : _ | VΓ | substS VC Vt].
  Proof.
    constructor; intros Δ wfΔ σ σ' Vσσ'; rewrite 2!subst_prodRec.
    pose proof (RΣ := validTyExt VΣ wfΔ Vσσ').
    assert (RC : forall t0 t0', [LRSigW' (normRedΣw RΣ) | Δ ||- t0 ≅ t0' : _] ->
      [Δ ||-<l> C[up_term_term σ][t0..] ≅ C'[up_term_term σ'][t0'..]]).
    { intros t0 t0' Rt0; rewrite 2!up_single_subst.
      eapply (validTyExt VC); unshelve eapply (consSubst _ wfΔ Vσσ' VΣ); eapply irrLR; exact Rt0. }
    pose proof (RCl := validTyExt VC _ (liftSubst' VΣ Vσσ')).
    pose proof (RCr := validTyExt VC _ (liftSubst' VΣ (urefl Vσσ'))).
    pose proof (Ruu := validTmExt Vu _ (liftSubst' VB (liftSubst' VA Vσσ'))).
    pose proof (Ruu' := validTmExt Vu _ (liftSubst' VB (liftSubst' VA (urefl Vσσ')))).
    pose proof (RM' := validTyExt prodRecMotiveValid _ (liftSubst' VB (liftSubst' VA (urefl Vσσ')))).
    pose proof (Rt := validTmExt Vt wfΔ Vσσ').
    escape.
    rewrite !prodRecMotive_subst in *.
    eapply irrLREq; [now rewrite singleSubstComm'|].
    unshelve eapply (prodRecCongRed RΣ _ _ _ RC _ _ _ _ (fst (irrLR _ _ _ _) Rt) (RC _ _ (fst (irrLR _ _ _ _) Rt))).
    all: tea.
    - eapply ty_conv; tea.
    - intros * Ra ? Rb RCab.
      assert (Vabσ : [VΓAB | Δ ||-v (b .: (a .: σ)) ≅ (b' .: (a' .: σ')) : _ | wfΔ]).
      { unshelve eapply consSubst.
        1: unshelve eapply (consSubst _ wfΔ Vσσ' VA); eapply irrLR; exact Ra.
        eapply irrLREq; [|exact Rb]; exact up_single_subst. }
      pose proof (h := validTmExt Vu wfΔ Vabσ).
      rewrite 2!upup_scons2.
      eapply irrLREq; [|exact h].
      now rewrite prodRecMotive_scons2, up_single_subst.
  Qed.

  Lemma prodRecBetaValid {r A0 B0 a b u}
    (VΣ0 : [Γ ||-v<l> tSigW gr A B ≅ tSigW gr A0 B0 | VΓ])
    (Va : [Γ ||-v<l> a : A | VΓ | VA])
    (Vb : [Γ ||-v<l> b : B[a..] | VΓ | substS VB Va])
    (Vp := pairWCongValid VΓ VA VB VΣ0 VΣ0 Va Vb)
    (Vu : [Γ,, A,, B ||-v<l> u : _ | VΓAB | prodRecMotiveValid]) :
    [Γ ||-v<l> tProdRec r gr C (tPairW gr A0 B0 a b) u ≅ u[b .: a..] : _ | VΓ | substS VC Vp].
  Proof.
    eapply redSubstValid.
    - constructor; intros Δ wfΔ σ σ' Vσσ'.
      rewrite subst_prodRec, singleSubstComm', subst_scons2_up, subst_pairW.
      pose proof (Vσ := lrefl Vσσ').
      pose proof (RΣ0 := validTyExt VΣ0 wfΔ Vσ).
      pose proof (RA := validTyExt VA wfΔ Vσ).
      pose proof (RB := validTyExt VB _ (liftSubst' VA Vσ)).
      pose proof (RC := validTyExt VC _ (liftSubst' VΣ Vσ)).
      pose proof (Ra := validTmExt Va wfΔ Vσ).
      pose proof (Rb := validTmExt Vb wfΔ Vσ).
      pose proof (Ru := validTmExt Vu _ (liftSubst' VB (liftSubst' VA Vσ))).
      pose proof (RA0 := redΣwdom RΣ0).
      assert (Ra0 : [RA0 | Δ ||- a[σ] ≅ a[σ] : _]) by (eapply irrLR; exact Ra).
      pose proof (RB0 := redΣwcodfst RΣ0 Ra0).
      pose proof (wtB0 := escape (symmetry (instKripkeFamConv wfΔ (normRedΣw RΣ0).(PolyRed.posRed)))).
      pose proof (eΣ := escapeEq RΣ0).
      pose proof (eA0 := escapeEq RA0); pose proof (eB0 := escapeEq RB0).
      escape.
      assert [Δ |- b[σ] : B[up_term_term σ][a[σ]..]] by (rewrite <-singleSubstComm'; tea).
      rewrite prodRecMotive_subst in *.
      eapply (redtm_prodRecBeta (A := A[σ]) (B := B[up_term_term σ]) (C := C[up_term_term σ])
        (A' := A0[σ]) (B' := B0[up_term_term σ])); tea.
      all: eapply ty_conv; tea.
    - constructor; intros Δ wfΔ σ σ' Vσσ'.
      rewrite 2!subst_scons2_comm.
      assert (Vabσ : [VΓAB | Δ ||-v (b[σ] .: (a[σ] .: σ)) ≅ (b[σ'] .: (a[σ'] .: σ')) : _ | wfΔ]).
      { unshelve eapply consSubst.
        1: unshelve eapply (consSubst _ wfΔ Vσσ' VA); exact (validTmExt Va wfΔ Vσσ').
        eapply irrLREq; [|exact (validTmExt Vb wfΔ Vσσ')]; now bsimpl. }
      pose proof (h := validTmExt Vu wfΔ Vabσ).
      eapply irrLRConv; [|exact h].
      rewrite prodRecMotive_scons2, singleSubstComm.
      eapply (validTyExt (lrefl VC)); unshelve eapply (consSubst _ wfΔ (lrefl Vσσ') VΣ).
      exact (validTmExt (pairWCongValid VΓ VA VB VΣ VΣ0 Va Vb) wfΔ (lrefl Vσσ')).
  Qed.

End ProdRecValidity.
