(** * LogRel.LogicalRelation.Introductions.PropConn : conversion and reducibility of the
  impredicatively encoded connectives (stage OB).

  The reducts of [tEq] and [tEqTy] are built from [tPall] and the connectives of [Extra.v]
  ([pImp], [pAnd], [pIff], [pTrue], [pFalse]).  These lemmas give their conversion from that of
  their components, and their reducibility as propositions ([PropRedTmEq]) from that conversion:
  a quantification is reducible as soon as its domains are convertible and its bodies are
  convertible in every weakening, under any domain convertible to the weakened domain. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import PropSort.

Set Universe Polymorphism.

Section PropConn.
Context `{GenericTypingProperties}.

(** ** Conversion *)

Lemma conv_wk1 {Γ X t u A} : [Γ |- X] -> [Γ |- t ≅ u : A] -> [Γ,, X |- t⟨↑⟩ ≅ u⟨↑⟩ : A⟨↑⟩].
Proof.
  intros hX h; rewrite <- (wk1_ren_on Γ X t), <- (wk1_ren_on Γ X u), <- (wk1_ren_on Γ X A).
  apply convtm_wk; [apply wfc_cons; [exact (wfc_wft hX)|exact hX]|exact h].
Qed.

Lemma convty_wk1 {Γ X A B} : [Γ |- X] -> [Γ |- A ≅ B] -> [Γ,, X |- A⟨↑⟩ ≅ B⟨↑⟩].
Proof.
  intros hX h; rewrite <- (wk1_ren_on Γ X A), <- (wk1_ren_on Γ X B).
  apply convty_wk; [apply wfc_cons; [exact (wfc_wft hX)|exact hX]|exact h].
Qed.

Lemma conv_var_prop {Γ n T} : [Γ |- tRel n : T] -> [Γ |- T ≅ tProp] ->
  [Γ |- tRel n : tProp] × [Γ |- tRel n ≅ tRel n : tProp].
Proof.
  intros ht hT; assert (h : [Γ |- tRel n : tProp]) by now eapply ty_conv.
  split; [exact h|]; eapply convtm_convneu; [exact PropSortPos|now eapply convneu_var].
Qed.

Lemma conv_var0_prop {Γ X} : [Γ |- X] -> [Γ |- X ≅ tProp] ->
  [Γ,, X |- tRel 0 : tProp] × [Γ,, X |- tRel 0 ≅ tRel 0 : tProp].
Proof.
  intros hX hXP; eapply conv_var_prop; [now eapply ty_var0|].
  exact (convty_wk1 (A := X) (B := tProp) hX hXP).
Qed.

Lemma conv_pImp {Γ P P' Q Q'} : [Γ |- P : tProp] ->
  [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] -> [Γ |- pImp P Q ≅ pImp P' Q' : tProp].
Proof.
  intros hP cP cQ; pose proof (gobs_wft_prf hP) as hP'.
  apply convtm_pall; [exact hP'|apply convty_term, convtm_prf, cP|].
  exact (conv_wk1 (A := tProp) hP' cQ).
Qed.

(** The body of [pAnd P Q], under a binder of a type convertible to [tProp]. *)
Lemma conv_pAndBody {Γ X P P' Q Q'} : [Γ |- X] -> [Γ |- X ≅ tProp] ->
  [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] ->
  [Γ,, X |- pImp (pImp P⟨↑⟩ (pImp Q⟨↑⟩ (tRel 0))) (tRel 0)
    ≅ pImp (pImp P'⟨↑⟩ (pImp Q'⟨↑⟩ (tRel 0))) (tRel 0) : tProp].
Proof.
  intros hX hXP hP hQ cP cQ.
  destruct (conv_var0_prop hX hXP) as [h0 c0].
  pose proof (gobs_prop_wk1 hX hP) as hP1; pose proof (gobs_prop_wk1 hX hQ) as hQ1.
  pose proof (conv_wk1 (A := tProp) hX cP) as cP1; pose proof (conv_wk1 (A := tProp) hX cQ) as cQ1.
  apply conv_pImp; [exact (gobs_pImp hP1 (gobs_pImp hQ1 h0))| |exact c0].
  apply conv_pImp; [exact hP1|exact cP1|].
  apply conv_pImp; [exact hQ1|exact cQ1|exact c0].
Qed.

Lemma conv_pAnd {Γ P P' Q Q'} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
  [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] -> [Γ |- pAnd P Q ≅ pAnd P' Q' : tProp].
Proof.
  intros hP hQ cP cQ; pose proof (wfc_ty hP) as hΓ.
  apply convtm_pall; [exact (wft_propsort hΓ)|exact (convty_propsort hΓ)|].
  exact (conv_pAndBody (wft_propsort hΓ) (convty_propsort hΓ) hP hQ cP cQ).
Qed.

Lemma conv_pIff {Γ P P' Q Q'} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
  [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] -> [Γ |- pIff P Q ≅ pIff P' Q' : tProp].
Proof.
  intros hP hQ cP cQ.
  apply conv_pAnd; [exact (gobs_pImp hP hQ)|exact (gobs_pImp hQ hP)|..].
  - now apply conv_pImp.
  - apply conv_pImp; [exact hQ|exact cQ|exact cP].
Qed.

Lemma conv_pTrueBody {Γ X} : [Γ |- X] -> [Γ |- X ≅ tProp] ->
  [Γ,, X |- pImp (tRel 0) (tRel 0) ≅ pImp (tRel 0) (tRel 0) : tProp].
Proof.
  intros hX hXP; destruct (conv_var0_prop hX hXP) as [h0 c0].
  now apply conv_pImp.
Qed.

Lemma conv_pTrue {Γ} : [|- Γ] -> [Γ |- pTrue ≅ pTrue : tProp].
Proof.
  intros hΓ; apply convtm_pall; [exact (wft_propsort hΓ)|exact (convty_propsort hΓ)|].
  exact (conv_pTrueBody (wft_propsort hΓ) (convty_propsort hΓ)).
Qed.

Lemma conv_pFalse {Γ} : [|- Γ] -> [Γ |- pFalse ≅ pFalse : tProp].
Proof.
  intros hΓ; apply convtm_pall; [exact (wft_propsort hΓ)|exact (convty_propsort hΓ)|].
  exact (snd (conv_var0_prop (wft_propsort hΓ) (convty_propsort hΓ))).
Qed.

(** ** Reducibility *)

Lemma wk_id_up_ren_on {Γ} (B : term) : B⟨upRen_term_term (@wk_id Γ)⟩ = B.
Proof. exact (wk_id_ren_on (Γ,, tProp) B). Qed.

Lemma propRed_pall {Γ A A' B B'} :
  [Γ |- A] -> [Γ |- A'] -> [Γ |- A ≅ A'] ->
  [Γ,, A |- B : tProp] -> [Γ,, A' |- B' : tProp] ->
  (forall Δ (ρ : Δ ≤ Γ) X, [|- Δ] -> [Δ |- X] -> [Δ |- X ≅ A⟨ρ⟩] ->
    [Δ,, X |- B⟨upRen_term_term ρ⟩ ≅ B'⟨upRen_term_term ρ⟩ : tProp]) ->
  [Γ ||-Prop tPall A B ≅ tPall A' B' :Prop].
Proof.
  intros hA hA' cA hB hB' body.
  assert (hΓ : [|- Γ]) by exact (wfc_wft hA).
  assert (cB : [Γ,, A |- B ≅ B' : tProp]).
  { pose proof (body Γ wk_id A hΓ hA) as h; rewrite !wk_id_up_ren_on, wk_id_ren_on in h.
    apply h; now eapply lrefl. }
  exists (tPall A B) (tPall A' B').
  1,2: apply redtmwf_refl; now apply ty_pall.
  1,2: constructor.
  - now apply convtm_pall.
  - constructor; [exact cA|exact body].
Qed.

(** Reducibility is closed under reduction. *)
Lemma propRed_red {Γ t t' u u'} :
  [Γ |- t ⤳* t' : tProp] -> [Γ |- u ⤳* u' : tProp] ->
  [Γ ||-Prop t' ≅ u' :Prop] -> [Γ ||-Prop t ≅ u :Prop].
Proof.
  intros rt ru [nfL nfR [wl rl] [wr rr] pl pr eq sh].
  exists nfL nfR; tea; constructor; tea; now etransitivity.
Qed.

Lemma propRed_ne {Γ n n'} : [Γ |- n : tProp] -> [Γ |- n' : tProp] -> [Γ |- n ~ n' : tProp] ->
  [Γ ||-Prop n ≅ n' :Prop].
Proof.
  intros hn hn' c.
  exists n n'.
  1,2: now apply redtmwf_refl.
  1,2: constructor; eapply convneu_whne; first [exact c|now symmetry].
  - eapply convtm_convneu; [exact PropSortPos|exact c].
  - now constructor.
Qed.

Lemma escapeProp {Γ t u} : [Γ ||-Prop t ≅ u :Prop] ->
  [Γ |- t : tProp] × [Γ |- u : tProp] × [Γ |- t ≅ u : tProp].
Proof.
  intros [nfL nfR [wl rl] [wr rr] pl pr eq sh].
  assert (hΓ : [|- Γ]) by exact (wfc_ty wl).
  repeat split.
  1,2: now eapply redtm_ty_src.
  eapply convtm_exp; tea; [exact (wft_propsort hΓ)|exact (convty_propsort hΓ)].
Qed.

(** The connectives. *)
Lemma propRed_pImp {Γ P P' Q Q'} :
  [Γ |- P : tProp] -> [Γ |- P' : tProp] -> [Γ |- Q : tProp] -> [Γ |- Q' : tProp] ->
  [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] -> [Γ ||-Prop pImp P Q ≅ pImp P' Q' :Prop].
Proof.
  intros hP hP' hQ hQ' cP cQ; unfold pImp.
  apply propRed_pall.
  1,2: now apply gobs_wft_prf.
  - apply convty_term, convtm_prf, cP.
  - exact (gobs_prop_wk1 (gobs_wft_prf hP) hQ).
  - exact (gobs_prop_wk1 (gobs_wft_prf hP') hQ').
  - intros Δ ρ X hΔ hX _.
    rewrite <- !shift_upRen.
    exact (conv_wk1 (A := tProp) hX (convtm_wk ρ hΔ cQ)).
Qed.

Lemma propRed_pAnd {Γ P P' Q Q'} :
  [Γ |- P : tProp] -> [Γ |- P' : tProp] -> [Γ |- Q : tProp] -> [Γ |- Q' : tProp] ->
  [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] -> [Γ ||-Prop pAnd P Q ≅ pAnd P' Q' :Prop].
Proof.
  intros hP hP' hQ hQ' cP cQ; pose proof (wfc_ty hP) as hΓ; unfold pAnd.
  pose proof (wft_propsort hΓ) as hp.
  apply propRed_pall; [exact hp|exact hp|exact (convty_propsort hΓ)| | |].
  1,2: refine (gobs_pImp (gobs_pImp (gobs_prop_wk1 hp _) (gobs_pImp (gobs_prop_wk1 hp _) _)) _);
    first [eassumption|exact (gobs_rel0_prop hΓ)].
  intros Δ ρ X hΔ hX hXP.
  rewrite !pImp_ren, <- !shift_upRen; cbn.
  apply conv_pAndBody; [exact hX|exact hXP|..].
  1,2: change tProp with tProp⟨ρ⟩; now apply ty_wk.
  1,2: change tProp with tProp⟨ρ⟩; now apply convtm_wk.
Qed.

Lemma propRed_pIff {Γ P P' Q Q'} :
  [Γ |- P : tProp] -> [Γ |- P' : tProp] -> [Γ |- Q : tProp] -> [Γ |- Q' : tProp] ->
  [Γ |- P ≅ P' : tProp] -> [Γ |- Q ≅ Q' : tProp] -> [Γ ||-Prop pIff P Q ≅ pIff P' Q' :Prop].
Proof.
  intros hP hP' hQ hQ' cP cQ; unfold pIff.
  apply propRed_pAnd.
  1-4: now apply gobs_pImp.
  - now apply conv_pImp.
  - apply conv_pImp; [exact hQ|exact cQ|exact cP].
Qed.

Lemma propRed_pTrue {Γ} : [|- Γ] -> [Γ ||-Prop pTrue ≅ pTrue :Prop].
Proof.
  intros hΓ; pose proof (wft_propsort hΓ) as hp; unfold pTrue.
  apply propRed_pall; [exact hp|exact hp|exact (convty_propsort hΓ)| | |].
  1,2: pose proof (gobs_rel0_prop hΓ) as h0; exact (gobs_pImp h0 h0).
  intros Δ ρ X hΔ hX hXP; rewrite !pImp_ren; cbn.
  exact (conv_pTrueBody hX hXP).
Qed.

Lemma propRed_pFalse {Γ} : [|- Γ] -> [Γ ||-Prop pFalse ≅ pFalse :Prop].
Proof.
  intros hΓ; pose proof (wft_propsort hΓ) as hp; unfold pFalse.
  apply propRed_pall; [exact hp|exact hp|exact (convty_propsort hΓ)| | |].
  1,2: exact (gobs_rel0_prop hΓ).
  intros Δ ρ X hΔ hX hXP; cbn.
  exact (snd (conv_var0_prop hX hXP)).
Qed.

End PropConn.
