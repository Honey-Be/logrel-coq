(** * LogRel.Validity.Introductions.PropSort : validity of the rules for the sort of impredicative
  propositions, proof types, propositions and proofs (stage J). *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe PropSort.
From LogRel.Validity Require Import Validity Irrelevance Properties Universe ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section PropSortValidity.
Context `{GenericTypingProperties}.

Lemma propSortValid {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']) : [Γ ||-v<l> tProp | VΓ].
Proof. constructor; intros; cbn; now eapply propSortRed. Defined.

Lemma prfValid {Γ Γ' l P P'} {VΓ : [||-v Γ ≅ Γ']} {VP : [Γ ||-v<l> tProp | VΓ]}
  (VPP' : [Γ ||-v<l> P ≅ P' : tProp | VΓ | VP]) :
  [Γ ||-v<l> tPrf P ≅ tPrf P' | VΓ].
Proof.
  constructor; intros ? wfΔ ?? Vσ; instValid Vσ; cbn in *; escape.
  now eapply prfRed.
Qed.

Lemma prfValidU {Γ Γ' P P'} {VΓ : [||-v Γ ≅ Γ']} {VP : [Γ ||-v<one> tProp | VΓ]}
  (VPP' : [Γ ||-v<one> P ≅ P' : tProp | VΓ | VP]) :
  [Γ ||-v<one> tPrf P ≅ tPrf P' : U | VΓ | UValid VΓ].
Proof.
  constructor; intros ? wfΔ ?? Vσ; instValid Vσ; cbn in *; escape.
  now eapply prfTermRed.
Qed.

Lemma pallValid {Γ A A' B B'}
  (VΓ : [||-v Γ])
  (VA : [Γ ||-v<one> A ≅ A' | VΓ])
  (VΓA := validSnoc VΓ VA)
  (VP : [Γ ||-v<one> tProp | VΓ])
  (VPA : [Γ,, A ||-v<one> tProp | VΓA])
  (VB : [Γ,, A ||-v<one> B ≅ B' : tProp | VΓA | VPA]) :
  [Γ ||-v<one> tPall A B ≅ tPall A' B' : tProp | VΓ | VP].
Proof.
  constructor; intros ? wfΔ ?? Vσ.
  pose (v := validSnoc VΓ (urefl VA)).
  assert (VB' : [_ ||-v<one> B ≅ B' : _ | _ | propSortValid v]) by irrValid.
  pose proof (Vuσ := liftSubst' VA Vσ).
  pose proof (Vuσ' := liftSubst' (urefl VA) (urefl Vσ)).
  instValid Vuσ'; instValid Vuσ; instValid Vσ; escape; cbn in *.
  eapply propTmEq_whnf; [constructor|constructor|..].
  - now eapply ty_pall.
  - now eapply ty_pall.
  - now eapply convtm_pall.
  - constructor; [tea|].
    intros Ξ ρ X wfΞ wX hX.
    pose proof (Vσρ := wkSubst VΓ wfΔ wfΞ ρ Vσ).
    pose proof (Vσρ1 := wk1Subst VΓ wfΞ wX Vσρ); cbn zeta in Vσρ1.
    pose (wfΞX := wfc_cons wfΞ wX).
    pose (RA := validTyExt VA wfΞX Vσρ1).
    assert (Rv : [Ξ,, X ||-<one> tRel 0 ≅ tRel 0 : A[σ⟨ρ⟩⟨@wk1 Ξ X⟩] | RA]).
    { eapply var0conv; [|exact wX].
      replace (A[σ⟨ρ⟩⟨@wk1 Ξ X⟩]) with (A[σ]⟨ρ⟩⟨@wk1 Ξ X⟩) by now bsimpl.
      rewrite <- (wk1_ren_on Ξ X X).
      now eapply convty_wk. }
    pose proof (Vc := consSubst VΓ wfΞX Vσρ1 VA Rv).
    instValid Vc; escape.
    replace (B[up_term_term σ]⟨upRen_term_term ρ⟩) with (B[tRel 0 .: σ⟨ρ⟩⟨@wk1 Ξ X⟩]) by now bsimpl.
    replace (B'[up_term_term σ']⟨upRen_term_term ρ⟩) with (B'[tRel 0 .: σ'⟨ρ⟩⟨@wk1 Ξ X⟩]) by now bsimpl.
    tea.
Qed.

Lemma plamValid {Γ A B t}
  (VΓ : [||-v Γ])
  (VA : [Γ ||-v<one> A | VΓ])
  (VΓA := validSnoc VΓ VA)
  (VPA : [Γ,, A ||-v<one> tProp | VΓA])
  (VB : [Γ,, A ||-v<one> B : tProp | VΓA | VPA])
  (VPrfB : [Γ,, A ||-v<one> tPrf B | VΓA])
  (Vt : [Γ,, A ||-v<one> t : tPrf B | VΓA | VPrfB])
  (VPrf : [Γ ||-v<one> tPrf (tPall A B) | VΓ]) :
  [Γ ||-v<one> tPlam A t : tPrf (tPall A B) | VΓ | VPrf].
Proof.
  constructor; intros ? wfΔ ?? Vσ.
  pose proof (Vuσ := liftSubst' VA Vσ).
  pose proof (Vuσ' := liftSubst' VA (urefl Vσ)).
  instValid Vuσ'; instValid Vuσ; instValid Vσ; escape; cbn in *.
  eapply prfTmEq_whnf; [| |constructor|constructor|intros h; inversion h|intros h; inversion h].
  - now eapply ty_plam.
  - eapply ty_conv; [now eapply ty_plam|now symmetry].
Qed.

Lemma pappValid {Γ A B f a}
  (VΓ : [||-v Γ])
  (VA : [Γ ||-v<one> A | VΓ])
  (VΓA := validSnoc VΓ VA)
  (VPA : [Γ,, A ||-v<one> tProp | VΓA])
  (VB : [Γ,, A ||-v<one> B : tProp | VΓA | VPA])
  (VPrfPi : [Γ ||-v<one> tPrf (tPall A B) | VΓ])
  (Vf : [Γ ||-v<one> f : tPrf (tPall A B) | VΓ | VPrfPi])
  (Va : [Γ ||-v<one> a : A | VΓ | VA])
  (VPrfBa : [Γ ||-v<one> tPrf B[a..] | VΓ]) :
  [Γ ||-v<one> tPapp f a : tPrf B[a..] | VΓ | VPrfBa].
Proof.
  constructor; intros ? wfΔ ?? Vσ.
  pose proof (Vuσ := liftSubst' VA Vσ).
  pose proof (Vuσ' := liftSubst' VA (urefl Vσ)).
  instValid Vuσ'; instValid Vuσ; instValid Vσ; escape; cbn in *.
  eapply prfTmEq_whnf; [| |constructor|constructor|intros h; inversion h|intros h; inversion h].
  - rewrite singleSubstComm'; now eapply (ty_papp (A:=A[σ])).
  - eapply ty_conv; [|symmetry; tea].
    rewrite singleSubstComm'; now eapply (ty_papp (A:=A[σ'])).
Qed.

Lemma pabsurdValid {Γ A A' e e'}
  (VΓ : [||-v Γ])
  (VA : [Γ ||-v<one> A ≅ A' | VΓ])
  (VAl : [Γ ||-v<one> A | VΓ])
  (VF : [Γ ||-v<one> tPrf pFalse | VΓ])
  (Ve : [Γ ||-v<one> e : tPrf pFalse | VΓ | VF])
  (Ve' : [Γ ||-v<one> e' : tPrf pFalse | VΓ | VF]) :
  [Γ ||-v<one> tPAbsurd A e ≅ tPAbsurd A' e' : A | VΓ | VAl].
Proof.
  constructor; intros ? wfΔ ?? Vσ.
  instValid Vσ; escape; cbn in *; rewrite ?pFalse_subst in *.
  eapply (irrLR RlVAl).
  eapply neNfTermEq; constructor.
  - now eapply ty_pabsurd.
  - eapply ty_conv; [eapply ty_pabsurd; tea|].
    now symmetry.
  - eapply convneu_pabsurd; tea.
Qed.

Lemma proofIrrValid {Γ P t u}
  (VΓ : [||-v Γ])
  (VPrf : [Γ ||-v<one> tPrf P | VΓ])
  (Vt : [Γ ||-v<one> t : tPrf P | VΓ | VPrf])
  (Vu : [Γ ||-v<one> u : tPrf P | VΓ | VPrf]) :
  [Γ ||-v<one> t ≅ u : tPrf P | VΓ | VPrf].
Proof.
  constructor; intros ? wfΔ ?? Vσ; instValid Vσ; cbn in *.
  now eapply prfTmEq_irr.
Qed.

End PropSortValidity.
