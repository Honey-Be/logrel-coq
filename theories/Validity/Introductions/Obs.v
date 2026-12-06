(** * LogRel.Validity.Introductions.Obs : validity of the rules of observational equality
  (stage OB): [tEq], [tEqTy], their proofs, [tCast], Cast-Refl, and the computation rules. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.Syntax Require Import ObsSubst.
From LogRel.LogicalRelation Require Import Properties Reduction.
From LogRel.LogicalRelation.Introductions Require Import Universe PropSort PropConn EqRed EqTyRed
  CastRed CastRefl.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe ValidityTactics.
From LogRel.Validity.Introductions Require Import PropSort.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section ObsValidity.
Context `{GenericTypingProperties}.

(** ** Propositions *)

Lemma propTmEq_of {Γ l t u B} (RP : [Γ ||-<l> tProp ≅ B]) :
  [Γ ||-Prop t ≅ u :Prop] -> [RP | Γ ||- t ≅ u : tProp].
Proof.
  intros h.
  assert (wfΓ : [|- Γ]) by (eapply wfc_wft; now escape).
  exact (fst (irrLR (LRPropSort_ l (propSortRedTy wfΓ)) RP _ _) h).
Qed.

Lemma eqValid {Γ Γ' l A A' a a' b b'} {VΓ : [||-v Γ ≅ Γ']} {VA : [Γ ||-v<l> A ≅ A' | VΓ]}
  (VP : [Γ ||-v<l> tProp | VΓ])
  (Va : [Γ ||-v<l> a ≅ a' : A | VΓ | VA]) (Vb : [Γ ||-v<l> b ≅ b' : A | VΓ | VA]) :
  [Γ ||-v<l> tEq A a b ≅ tEq A' a' b' : tProp | VΓ | VP].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ; cbn.
  apply propTmEq_of.
  exact (eqRedLR (validTyExt VA wfΔ Vσ) _ _ _ _ (validTmExt Va wfΔ Vσ) (validTmExt Vb wfΔ Vσ)).
Qed.

Lemma eqTyValid {Γ Γ' l A A' B B'} {VΓ : [||-v Γ ≅ Γ']} (VP : [Γ ||-v<l> tProp | VΓ])
  (VA : [Γ ||-v<l> A ≅ A' | VΓ]) (VB : [Γ ||-v<l> B ≅ B' | VΓ]) :
  [Γ ||-v<l> tEqTy A B ≅ tEqTy A' B' : tProp | VΓ | VP].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ; cbn.
  apply propTmEq_of.
  exact (eqTyRedLR (l := l) _ _ _ _ _ (validTyExt VA wfΔ Vσ) (validTyExt VB wfΔ Vσ)).
Qed.

(** ** Proofs of equalities: weak-head normal proofs *)

Lemma eqReflValid {Γ l A a} {VΓ : [||-v Γ]} {VA : [Γ ||-v<l> A | VΓ]}
  (Va : [Γ ||-v<l> a : A | VΓ | VA]) (VPrf : [Γ ||-v<l> tPrf (tEq A a a) | VΓ]) :
  [Γ ||-v<l> tEqRefl A a : tPrf (tEq A a a) | VΓ | VPrf].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ.
  pose proof (escapeTm _ (validTmExt Va wfΔ (lrefl Vσ))) as (ha & _ & _).
  pose proof (escapeTm _ (validTmExt Va wfΔ (urefl Vσ))) as (ha' & _ & _).
  pose proof (escapeEq (validTyExt VPrf wfΔ Vσ)) as cP.
  pose proof (escape (validTyExt VA wfΔ (lrefl Vσ))) as hA.
  pose proof (escape (validTyExt VA wfΔ (urefl Vσ))) as hA'.
  cbn in *.
  eapply prfTmEq_whnf; [| |constructor|constructor|intros h; inversion h|intros h; inversion h].
  - now eapply ty_eqrefl.
  - eapply ty_conv; [now eapply ty_eqrefl|now symmetry].
Qed.

Lemma eqTyReflValid {Γ l A} {VΓ : [||-v Γ]} (VA : [Γ ||-v<l> A | VΓ])
  (VPrf : [Γ ||-v<l> tPrf (tEqTy A A) | VΓ]) :
  [Γ ||-v<l> tEqTyRefl A : tPrf (tEqTy A A) | VΓ | VPrf].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ.
  pose proof (escapeEq (validTyExt VPrf wfΔ Vσ)) as cP.
  pose proof (escape (validTyExt VA wfΔ (lrefl Vσ))) as hA.
  pose proof (escape (validTyExt VA wfΔ (urefl Vσ))) as hA'.
  cbn in *.
  eapply prfTmEq_whnf; [| |constructor|constructor|intros h; inversion h|intros h; inversion h].
  - now eapply ty_eqtyrefl.
  - eapply ty_conv; [now eapply ty_eqtyrefl|now symmetry].
Qed.

Lemma eqTranspValid {Γ l A a P b e d} {VΓ : [||-v Γ]} {VA : [Γ ||-v<l> A | VΓ]}
  (Va : [Γ ||-v<l> a : A | VΓ | VA])
  {VPA : [Γ,, A ||-v<l> tProp | validSnoc VΓ VA]}
  (VP : [Γ,, A ||-v<l> P : tProp | validSnoc VΓ VA | VPA])
  (Vb : [Γ ||-v<l> b : A | VΓ | VA])
  {VE : [Γ ||-v<l> tPrf (tEq A a b) | VΓ]} (Ve : [Γ ||-v<l> e : _ | VΓ | VE])
  {VPa : [Γ ||-v<l> tPrf P[a..] | VΓ]} (Vd : [Γ ||-v<l> d : _ | VΓ | VPa])
  (VPb : [Γ ||-v<l> tPrf P[b..] | VΓ]) :
  [Γ ||-v<l> tEqTransp A a P b e d : tPrf P[b..] | VΓ | VPb].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ.
  assert (side : forall τ (Vτ : [Δ ||-v τ ≅ τ : Γ | VΓ | wfΔ]),
    [Δ |- (tEqTransp A a P b e d)[τ] : (tPrf P[b..])[τ]]).
  { intros τ Vτ.
    pose proof (escape (validTyExt VA wfΔ Vτ)) as hA.
    pose proof (escapeTm _ (validTmExt Va wfΔ Vτ)) as (ha & _ & _).
    pose proof (escapeTm _ (validTmExt Vb wfΔ Vτ)) as (hb & _ & _).
    pose proof (escapeTm _ (validTmExt Ve wfΔ Vτ)) as (he & _ & _).
    pose proof (escapeTm _ (validTmExt Vd wfΔ Vτ)) as (hd & _ & _).
    pose proof (escapeTm _ (validTmExt VP _ (liftSubst' VA Vτ))) as (hP & _ & _).
    cbn in *; rewrite singleSubstComm' in hd |- *.
    now eapply ty_eqtransp. }
  pose proof (escapeEq (validTyExt VPb wfΔ Vσ)) as cP.
  eapply prfTmEq_whnf; [| |constructor|constructor|intros h; inversion h|intros h; inversion h].
  - exact (side σ (lrefl Vσ)).
  - eapply ty_conv; [exact (side σ' (urefl Vσ))|now symmetry].
Qed.

(** ** Casts *)

Lemma castValid {Γ l A A' B B' e e' t t'} {VΓ : [||-v Γ]}
  {VA : [Γ ||-v<l> A ≅ A' | VΓ]} (VB : [Γ ||-v<l> B ≅ B' | VΓ]) (VBl : [Γ ||-v<l> B | VΓ])
  {VE : [Γ ||-v<l> tPrf (tEqTy A B) | VΓ]} {VE' : [Γ ||-v<l> tPrf (tEqTy A' B') | VΓ]}
  (Ve : [Γ ||-v<l> e : _ | VΓ | VE]) (Ve' : [Γ ||-v<l> e' : _ | VΓ | VE'])
  (Vt : [Γ ||-v<l> t ≅ t' : A | VΓ | VA]) :
  [Γ ||-v<l> tCast A B e t ≅ tCast A' B' e' t' : B | VΓ | VBl].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ; cbn.
  pose proof (escapeTm _ (validTmExt Ve wfΔ (lrefl Vσ))) as (he & _ & _).
  pose proof (escapeTm _ (validTmExt Ve' wfΔ (urefl Vσ))) as (he' & _ & _).
  cbn in he, he'.
  pose (RB := validTyExt VB wfΔ Vσ).
  exact (fst (irrLR RB (validTyExt VBl wfΔ Vσ) _ _)
    (castRed (validTyExt VA wfΔ Vσ) RB _ _ _ _ he he' (validTmExt Vt wfΔ Vσ))).
Qed.

Lemma castReflValid {Γ l A B e t} {VΓ : [||-v Γ]} {VA : [Γ ||-v<l> A | VΓ]}
  (VB : [Γ ||-v<l> B | VΓ]) (VAB : [Γ ||-v<l> A ≅ B | VΓ])
  {VE : [Γ ||-v<l> tPrf (tEqTy A B) | VΓ]} (Ve : [Γ ||-v<l> e : _ | VΓ | VE])
  (Vt : [Γ ||-v<l> t : A | VΓ | VA]) :
  [Γ ||-v<l> tCast A B e t ≅ t : B | VΓ | VB].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ; cbn.
  pose proof (escapeTm _ (validTmExt Ve wfΔ (lrefl Vσ))) as (he & _ & _).
  cbn in he.
  pose (RST := validTyExt VAB wfΔ (lrefl Vσ)).
  pose proof (fst (irrLR (validTyExt VA wfΔ Vσ) RST _ _) (validTmExt Vt wfΔ Vσ)) as Rt.
  exact (irrLRConv RST RST (validTyExt VB wfΔ Vσ) (castRefl RST _ _ _ he Rt)).
Qed.

(** ** Computation rules *)

(** A term related to itself whose substitutions reduce to weak-head normal forms is related to
    them: no reducibility of the reduct is needed. *)
Lemma redWhnfValid {Γ l A t u} {VΓ : [||-v Γ]} {VA : [Γ ||-v<l> A | VΓ]}
  (Vt : [Γ ||-v<l> t : A | VΓ | VA])
  (red : forall σ, [t[σ] ⤳* u[σ]]) (wh : forall σ, whnf u[σ]) :
  [Γ ||-v<l> t ≅ u : A | VΓ | VA].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ.
  pose proof (validTmExt Vt wfΔ Vσ) as R.
  etransitivity; [exact R|exact (redTmWhnfFwd (urefl R) (red σ') (wh σ'))].
Qed.

Lemma redFwdValid {Γ l A t u} {VΓ : [||-v Γ]} {VA : [Γ ||-v<l> A | VΓ]}
  (Vt : [Γ ||-v<l> t : A | VΓ | VA]) (Vu : [Γ ||-v<l> u : A | VΓ | VA])
  (red : forall σ, [t[σ] ⤳* u[σ]]) :
  [Γ ||-v<l> t ≅ u : A | VΓ | VA].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ.
  exact (redTmFwdRel (validTmExt Vt wfΔ Vσ) (validTmExt Vu wfΔ Vσ) (red σ)).
Qed.

Lemma red1 {t u} : [t ⤳ u] -> [t ⤳* u].
Proof. intros r; econstructor; [exact r|reflexivity]. Qed.

End ObsValidity.

Lemma isHeadType_subst σ {A} : isHeadType A -> isHeadType A[σ].
Proof. intros []; constructor. Qed.

Lemma eqTyRed_whnf_nonList {A B} : isHeadType A -> isHeadType B ->
  (forall A1 B1, A = tList A1 -> B = tList B1 -> False) -> whnf (eqTyRed A B).
Proof.
  intros hA hB hL; destruct hA; destruct hB; cbn; try (destruct (Nat.eqb _ _));
    try solve [unfold pTrue, pFalse, pIff, pAnd, eqTyPi, eqTySig, eqTyId; constructor].
  exfalso; eapply hL; reflexivity.
Qed.

Section ListPar.
Context `{GenericTypingProperties}.

Lemma listParValid {Γ Γ' l A A'} {VΓ : [||-v Γ ≅ Γ']} (VL : [Γ ||-v<l> tList A ≅ tList A' | VΓ]) :
  [Γ ||-v<l> A ≅ A' | VΓ].
Proof.
  constructor; intros Δ wfΔ σ σ' Vσ.
  exact (ListRedTy.parRed (normRedList (validTyExt VL wfΔ Vσ))).
Qed.

End ListPar.
