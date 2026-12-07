From Stdlib Require Import CRelationClasses.
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Induction Escape Irrelevance Symmetry Transitivity.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Neutral.
Context `{GenericTypingProperties}.

Definition neu {l Γ A B} : [Γ |- A] -> [Γ |- B] -> [ Γ |- A ~ B : U] -> [Γ ||-<l> A ≅ B].
Proof.
  intros; apply LRne_.
  exists A B ; tea; gtyping.
Defined.

Lemma neU {l l' Γ A B n n'} (h : [Γ ||-U<l> A ≅ B]) :
  [Γ |- n : A] ->
  [Γ |- n ~ n' : A] ->  URedTm l' Γ n.
Proof.
  assert [Γ |- A ≅ U] by (destruct h; gen_typing).
  intros; exists n.
  * eapply redtmwf_conv; tea; now eapply redtmwf_refl.
  * now eapply NeType, convneu_whne.
Defined.

Definition reflect {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) :=
 forall n n',
    [Γ |- n : A] ->
    [Γ |- n' : A] ->
    [Γ |- n ~ n' : A] ->
    [Γ ||-<l> n ≅ n' : _ | RA].


Lemma reflect_diag {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) (c : reflect RA) :
  forall n, [Γ |- n : A] -> [Γ |- n ~ n : A] -> [Γ ||-<l> n : A | RA].
Proof.
  intros; eapply c.
  all: eassumption.
Qed.

Lemma reflect_var0 {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  reflect RA ->
  [Γ ,, A |- A⟨↑⟩ ≅ A'] ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof.
  intros cRA conv HA.
  assert [Γ ,, A |- tRel 0 : A'].
  1:{
    eapply ty_conv; tea; escape.
    unshelve eapply (ty_var _ (in_here _ _)).
    now eapply wfc_wft.
  }
  eapply reflect_diag; tea.
  eapply convneu_var; tea.
Qed.


Lemma reflect_U {l Γ A B} (h : [Γ ||-U<l> A ≅ B]) : reflect (LRU_ h).
Proof.
  assert [Γ |- A ≅ U] by (destruct h; gen_typing).
  intros n n' tyn tyn' conv.
  exists (neU h tyn conv) (neU h tyn' (symmetry conv)).
  * cbn; eapply convtm_convneu; [constructor|]; now eapply convneu_conv.
  * eapply redTyRecBwd, neu.
    1,2: gtyping.
    now eapply convneu_conv.
Qed.


Lemma reflect_ne {l Γ A B} (RA : [Γ ||-ne A ≅ B]) : reflect (LRne_ l RA).
Proof.
  intros ? **. pose proof (h := whredL_conv (LRne_ l RA)); cbn in h.
  exists n n'; cbn.
  1,2: eapply redtmwf_refl ; eapply ty_conv; gen_typing.
  gen_typing.
Qed.


Section ReflectPi.
Context {l Γ A B} (RA : [Γ ||-Π< l > A ≅ B]).

Let convΠ : [Γ |- A ≅ outTyL RA] := whredL_conv (LRPi' RA).

#[local]
Definition funred {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> PiRedTm RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined.

Lemma reflect_Pi
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRPi' RA).
Proof.
  destruct (ParamRedTy.redL RA).
  pose proof (ParamRedTy.grdNZ RA).
  intros ???? h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply funred.
  * cbn; eapply convtm_eta ; tea.
    1-4: first [now eapply ty_conv| constructor; now eapply convneu_conv].
    rewrite <-(@var0_wk1_id Γ RA.(ParamRedTy.domL) RA.(ParamRedTy.codL)).
    assert [Γ,, PiRedTy.domL RA |-[ ta ] tRel 0 : (PiRedTy.domL RA)⟨@wk1 Γ (PiRedTy.domL RA)⟩]
    by (rewrite wk1_ren_on; eapply ty_var0; now destruct RA as [????? []]).
    unshelve eapply escapeTm, ihcod.
    2: gtyping.
    2: eapply reflect_var0; [eapply ihdom| | eassumption].
    all: erewrite <-!wk1_ren_on.
    2,3: now eapply ty_app_ren.
    1: apply convty_wk; [gtyping| destruct RA; now eapply lrefl].
    eapply convneu_app_ren; tea.
    eapply escapeTm, ihdom; tea; now apply convneu_var.
    Unshelve. gtyping.
  * cbn; intros; apply ihcod; cbn.
    + escape; now eapply ty_app_ren.
    + eapply ty_conv.
      1: escape; now eapply ty_app_ren.
      pose proof (kripkeLRlrefl (PolyRed.posRed RA) _ _ hab).
      escape; now symmetry.
    + eapply convneu_app_ren.
      1,2: eassumption.
      now escape.
Qed.

End ReflectPi.

Section ReflectSig.
Context {l Γ A B} (RA : [Γ ||-Σ< l > A ≅ B]).

Let convΣ : [Γ |- A ≅ outTyL RA] := whredL_conv (LRSig' RA).

#[local]
Definition sigred {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> SigRedTm RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined.

#[local]
Definition hconv_fst
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  {n n' Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ])  :
  [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] ->
  [PolyRed.shpRed RA ρ h | Δ ||- tFst (ParamRedTy.grd RA) n⟨ρ⟩ ≅ tFst (ParamRedTy.grd RA) n'⟨ρ⟩ : _].
Proof.
  pose proof (ParamRedTy.grdNZ RA).
  intros; eapply ihdom; rewrite !wk_fst.
  1,2: eapply ty_wk; tea; (eapply ty_fst; [now eapply ty_conv | assumption]).
  eapply convneu_wk; tea; (eapply convneu_fst; [now eapply convneu_conv | assumption]).
Qed.

#[local]
Definition hconv_snd
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  {n n' Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ])
  (tyn : [Γ |- n : A]) (tyn' : [Γ |- n' : A]) (convnn' : [Γ |- n ~ n' : A])
  (hfst := hconv_fst ihdom ρ h tyn tyn' convnn') :
  [PolyRed.posRed RA ρ h hfst | Δ ||- tSnd (ParamRedTy.grd RA) n⟨ρ⟩ ≅ tSnd (ParamRedTy.grd RA) n'⟨ρ⟩ : _].
Proof.
  intros; eapply ihcod; rewrite !wk_fst, !wk_snd, <-subst_ren_subst_mixed.
  1,2: eapply ty_wk; tea.
  * now eapply ty_snd, ty_conv.
  * eapply ty_conv.
    1: now eapply ty_snd, ty_conv.
    assert (wfΓ : [|-Γ]) by gtyping.
    pose (hfst' := hconv_fst ihdom wk_id wfΓ tyn tyn' convnn').
    pose proof (kr := kripkeLRlrefl (PolyRed.posRed RA) wk_id wfΓ hfst').
    rewrite 2!wk_fst,<-2!eq_subst_scons in kr; escape; now symmetry.
  * eapply convneu_wk; tea; now eapply convneu_snd, convneu_conv.
Qed.

Lemma reflect_Sig
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRSig' RA).
Proof.
  destruct (ParamRedTy.redL RA).
  pose proof (ParamRedTy.grdNZ RA).
  intros ???? h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply sigred.
  * intros; now eapply hconv_fst.
  * assert (wfΓ : [|-Γ]) by gtyping.
    unshelve epose proof (hfst := hconv_fst ihdom wk_id wfΓ _ _ h); tea.
    unshelve epose proof (hsnd := hconv_snd ihdom ihcod wk_id wfΓ _ _ h); tea.
    cbn in hsnd; escape.
    rewrite !wk_fst,<-?eq_subst_scons,!wk_id_ren_on in *.
    eapply convtm_eta_sig ; cbn in * ; tea.
    all: first [now eapply ty_conv| constructor; now eapply convneu_conv].
  * intros; now eapply hconv_snd.
Qed.
End ReflectSig.

(** ** Stage O: the grade-0 formers *)

(** At Π0, the η premise of [convtm_eta0] is the reflection of [f·0 x ≅ g·0 x] in [Γ,, A];
    the applications to two reducible arguments are related by [convneu_app0], which does
    not compare the arguments. *)
Section ReflectPi0.
Context {l Γ A B} (RA : [Γ ||-Π0< l > A ≅ B]).

Let convΠ : [Γ |- A ≅ outTyL0 RA] := whredL_conv (LRPi0' RA).

#[local]
Definition funred0 {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> PiRedTm0 RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined.

(** Applications of weakenings of two related neutrals to two arguments of the domain. *)
#[local]
Lemma app0_neu {n n' Δ a b} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
  [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] ->
  [Δ |- a : (ParamRedTy0.domL RA)⟨ρ⟩] -> [Δ |- b : (ParamRedTy0.domL RA)⟨ρ⟩] ->
  [× [Δ |- tApp (ParamRedTy0.grd RA) n⟨ρ⟩ a : (ParamRedTy0.codL RA)⟨ρ⟩],
     [Δ |- tApp (ParamRedTy0.grd RA) n'⟨ρ⟩ b : (ParamRedTy0.codL RA)⟨ρ⟩] &
     [Δ |- tApp (ParamRedTy0.grd RA) n⟨ρ⟩ a ~ tApp (ParamRedTy0.grd RA) n'⟨ρ⟩ b : (ParamRedTy0.codL RA)⟨ρ⟩]].
Proof.
  intros tyn tyn' conv tya tyb; split.
  - rewrite <- (shift_subst_scons (B := ParamRedTy0.codL RA) (a := a) ρ).
    eapply ty_app_ren; tea.
  - rewrite <- (shift_subst_scons (B := ParamRedTy0.codL RA) (a := b) ρ).
    eapply ty_app_ren; tea.
  - eapply (convneu_app0 (A := (ParamRedTy0.domL RA)⟨ρ⟩)); tea.
    2: apply ParamRedTy0.grdZ.
    rewrite wk_prod0; eapply convneu_wk; tea.
    now eapply convneu_conv.
Qed.

Lemma reflect_Pi0
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (ArrRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (ArrRed.posRed RA ρ h))
  : reflect (LRPi0' RA).
Proof.
  destruct (ParamRedTy0.redL RA).
  pose proof (ParamRedTy0.grdZ RA).
  intros n n' tyn tyn' h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply funred0.
  * cbn; eapply convtm_eta0 ; tea.
    1-4: first [now eapply ty_conv| constructor; now eapply convneu_conv].
    assert (wfΓA : [|- Γ,, ParamRedTy0.domL RA]) by gtyping.
    assert [Γ,, ParamRedTy0.domL RA |-[ ta ] tRel 0 : (ParamRedTy0.domL RA)⟨@wk1 Γ (ParamRedTy0.domL RA)⟩]
    by (rewrite wk1_ren_on; now eapply ty_var0).
    destruct (app0_neu (@wk1 Γ (ParamRedTy0.domL RA)) wfΓA tyn tyn' h ltac:(eassumption) ltac:(eassumption))
      as [ty1 ty2 neq].
    rewrite <- (wk1_ren_on Γ (ParamRedTy0.domL RA) n), <- (wk1_ren_on Γ (ParamRedTy0.domL RA) n'),
      <- (wk1_ren_on Γ (ParamRedTy0.domL RA) (ParamRedTy0.codL RA)).
    eapply escapeTm, (ihcod _ _ wfΓA); tea.
  * cbn; intros Δ a b ρ wfΔ ha hb.
    destruct (escapeTm _ ha) as [tya _], (escapeTm _ hb) as [tyb _].
    destruct (app0_neu ρ wfΔ tyn tyn' h tya tyb) as [ty1 ty2 neq].
    now apply ihcod.
Qed.

End ReflectPi0.

(** At Σ0, the η premise of [convtm_eta_sig0] compares second projections only. *)
Section ReflectSig0.
Context {l Γ A B} (RA : [Γ ||-Σ0< l > A ≅ B]).

Let convΣ : [Γ |- A ≅ outTyL0 RA] := whredL_conv (LRSig0' RA).

#[local]
Definition sigred0 {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> SigRedTm0 RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined.

#[local]
Lemma snd0_neu {n n' Δ} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
  [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] ->
  [× [Δ |- tSnd (ParamRedTy0.grd RA) n⟨ρ⟩ : (ParamRedTy0.codL RA)⟨ρ⟩],
     [Δ |- tSnd (ParamRedTy0.grd RA) n'⟨ρ⟩ : (ParamRedTy0.codL RA)⟨ρ⟩] &
     [Δ |- tSnd (ParamRedTy0.grd RA) n⟨ρ⟩ ~ tSnd (ParamRedTy0.grd RA) n'⟨ρ⟩ : (ParamRedTy0.codL RA)⟨ρ⟩]].
Proof.
  intros tyn tyn' conv; rewrite 2!wk_snd; split.
  1,2: eapply ty_wk; tea.
  3: eapply convneu_wk; tea.
  - rewrite <- (shift_subst1 (B := ParamRedTy0.codL RA) (a := tFst (ParamRedTy0.grd RA) n)).
    now eapply ty_snd, ty_conv.
  - rewrite <- (shift_subst1 (B := ParamRedTy0.codL RA) (a := tFst (ParamRedTy0.grd RA) n')).
    now eapply ty_snd, ty_conv.
  - rewrite <- (shift_subst1 (B := ParamRedTy0.codL RA) (a := tFst (ParamRedTy0.grd RA) n)).
    now eapply convneu_snd, convneu_conv.
Qed.

Lemma reflect_Sig0
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (ArrRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (ArrRed.posRed RA ρ h))
  : reflect (LRSig0' RA).
Proof.
  destruct (ParamRedTy0.redL RA).
  pose proof (ParamRedTy0.grdZ RA).
  intros n n' tyn tyn' h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply sigred0.
  * assert (wfΓ : [|-Γ]) by gtyping.
    destruct (snd0_neu wk_id wfΓ tyn tyn' h) as [ty1 ty2 neq].
    pose proof (hsnd := ihcod _ wk_id wfΓ _ _ ty1 ty2 neq).
    destruct (escapeTm _ hsnd) as [_ [_ hconv]].
    rewrite !wk_id_ren_on in hconv.
    cbn; eapply convtm_eta_sig0 ; tea.
    all: first [now eapply ty_conv| constructor; now eapply convneu_conv].
  * intros Δ ρ wfΔ.
    destruct (snd0_neu ρ wfΔ tyn tyn' h) as [ty1 ty2 neq].
    now apply ihcod.
Qed.
End ReflectSig0.

Lemma reflect_SigW0 {l Γ A B} (ΣA : [Γ ||-Σw0<l> A ≅ B]) :
  reflect (LRSigW0' ΣA).
Proof.
  red; intros; pose proof (whredL_conv (LRSigW0' ΣA)).
  assert [Γ |- n : outTyL0 ΣA] by now eapply ty_conv.
  assert [Γ |- n' : outTyL0 ΣA] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  all: now eapply convneu_conv.
Qed.

Lemma reflect_Nat {l Γ A B} (NA : [Γ ||-Nat A ≅ B]) : reflect (LRNat_ l NA).
Proof.
  red; intros; pose proof (whredL_conv (LRNat_ l NA)).
  assert [Γ |- n : tNat] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  1,3: eapply convneu_conv; [|eassumption]; tea.
  eapply ty_conv; eassumption.
Qed.

Lemma reflect_Empty {l Γ A B} (NA : [Γ ||-Empty A ≅ B]) : reflect (LREmpty_ l NA).
Proof.
  red; intros; pose proof (whredL_conv (LREmpty_ l NA)).
  assert [Γ |- n : tEmpty] by now eapply ty_conv.
  assert [Γ |- n' : tEmpty] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  constructor; tea; now eapply convneu_conv.
Qed.

Lemma reflect_Id {l Γ A B} (IA : [Γ ||-Id<l> A ≅ B]) :
  reflect (LRId' IA).
Proof.
  red; intros; pose proof (whredL_conv (LRId' IA)).
  assert [Γ |- n : IdRedTy.outTy IA] by now eapply ty_conv.
  assert [Γ |- n' : IdRedTy.outTy IA] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  all: now eapply convneu_conv.
Qed.

Lemma reflect_SigW {l Γ A B} (ΣA : [Γ ||-Σw<l> A ≅ B]) :
  reflect (LRSigW' ΣA).
Proof.
  red; intros; pose proof (whredL_conv (LRSigW' ΣA)).
  assert [Γ |- n : outTyL ΣA] by now eapply ty_conv.
  assert [Γ |- n' : outTyL ΣA] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  all: now eapply convneu_conv.
Qed.

Lemma reflect_List {l Γ A B} (LA : [Γ ||-List<l> A ≅ B]) :
  reflect (LRList' LA).
Proof.
  red; intros; pose proof (whredL_conv (LRList' LA)).
  assert [Γ |- n : ListRedTy.outTy LA] by now eapply ty_conv.
  assert [Γ |- n' : ListRedTy.outTy LA] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: eapply ListRedTmEq.neReq; constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  all: now eapply convneu_conv.
Qed.

Lemma reflect_PropSort {l Γ A B} (PA : [Γ ||-Prop A ≅ B]) : reflect (LRPropSort_ l PA).
Proof.
  red; intros; pose proof (whredL_conv (LRPropSort_ l PA)).
  assert [Γ |- n : tProp] by now eapply ty_conv.
  assert [Γ |- n' : tProp] by now eapply ty_conv.
  exists n n'.
  1,2: now eapply redtmwf_refl.
  1: eapply NeProp, convneu_whne; eassumption.
  1: eapply NeProp, convneu_whne; symmetry; eassumption.
  2: constructor; now eapply convneu_conv.
  eapply convtm_convneu; [now constructor|]; now eapply convneu_conv.
Qed.

Lemma reflect_Prf {l Γ A B} (PA : [Γ ||-Prf A ≅ B]) : reflect (LRPrf_ l PA).
Proof.
  red; intros; pose proof (whredL_conv (LRPrf_ l PA)); cbn in *.
  exists n n'; unfold PrfRedTy.outTy.
  1,2: eapply redtmwf_refl; now eapply ty_conv.
  1: eapply whnf_whne, convneu_whne; eassumption.
  1: eapply whnf_whne, convneu_whne; symmetry; eassumption.
  all: intros _; eapply convneu_conv; [|eassumption].
  - etransitivity; [eassumption|now symmetry].
  - etransitivity; [symmetry|]; eassumption.
Qed.

Lemma reflectLR {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof.
  indLR RA; intros.
  - now apply reflect_U.
  - now apply reflect_ne.
  - now apply reflect_Pi.
  - now apply reflect_Nat.
  - now apply reflect_Empty.
  - now apply reflect_Sig.
  - now apply reflect_Id.
  - now apply reflect_SigW.
  - now apply reflect_List.
  - now apply reflect_PropSort.
  - now apply reflect_Prf.
  - now apply reflect_Pi0.
  - now apply reflect_Sig0.
  - now apply reflect_SigW0.
Qed.

Definition neuTerm {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) {n} :=
  reflect_diag RA (reflectLR RA) n.

Lemma neNfTermEq {Γ l A n n'} (RA : [Γ ||-<l> A]) : [Γ ||-NeNf n ≅ n' : A] -> [RA | Γ ||- n ≅ n' : A].
Proof. intros []; now eapply reflectLR. Qed.


Lemma var0conv {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  [Γ,, A |- A⟨↑⟩ ≅ A'] ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof.
  apply reflect_var0 ; now eapply reflectLR.
Qed.

Lemma var0 {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  A⟨↑⟩ = A' ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof.
  intros; subst; apply var0conv; tea.
  eapply lrefl; now escape.
Qed.

End Neutral.


