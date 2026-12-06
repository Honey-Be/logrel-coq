(** * LogRel.LogicalRelation.Introductions.CastPi: reducibility of casts between Π types (stage OB).

  A cast between Π types is an η-expansion ([castPi]): its domain casts the argument back, and
  its codomain casts the result.  The typing of the pieces of [castPi] needs substitution, which
  the generic typing interface does not have; it comes from reducibility instead (the induction
  hypotheses on the domains and codomains). *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Cast.
From Stdlib Require Import PeanoNat.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

(** ** Syntax of [castPi] *)

Ltac rsimpl := asimpl; rewrite ?rinstInst'_term; asimpl; rewrite ?rinstInst'_term; reflexivity.

Definition castPiRestPf (A B A' B' e : term) : term :=
  pSnd (tEqTy A' A) (eqTyPiRest A B A' B') e.

Definition castPiBody (gr : grade) (A B A' B' e f : term) : term :=
  let a := tCast A'⟨↑⟩ A⟨↑⟩ (castPiDom A B A' B' e)⟨↑⟩ (tRel 0) in
  let e2 := tPapp (tPapp (pSnd (tEqTy A' A) (eqTyPiRest A B A' B') e)⟨↑⟩
                         (castPiDom A B A' B' e)⟨↑⟩) (tRel 0) in
  tCast B[a .: (↑ >> tRel)] B' e2 (tApp gr f⟨↑⟩ a).

#[global] Arguments castPiBody : simpl never.

Lemma castPi_lam gr A B A' B' e f :
  castPi gr A B A' B' e f = tLambda gr A' (castPiBody gr A B A' B' e f).
Proof. reflexivity. Qed.

Lemma castPiBody_subst_gen gr A B A' B' d s f x (ξ : nat -> nat) :
  (tCast B[(tCast A'⟨↑⟩ A⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (↑ >> tRel)] B' (tPapp (tPapp s⟨↑⟩ d⟨↑⟩) (tRel 0))
    (tApp gr f⟨↑⟩ (tCast A'⟨↑⟩ A⟨↑⟩ d⟨↑⟩ (tRel 0))))[x .: ξ >> tRel] =
  tCast B[(tCast A'⟨ξ⟩ A⟨ξ⟩ d⟨ξ⟩ x) .: ξ >> tRel] B'[x .: ξ >> tRel]
    (tPapp (tPapp s⟨ξ⟩ d⟨ξ⟩) x) (tApp gr f⟨ξ⟩ (tCast A'⟨ξ⟩ A⟨ξ⟩ d⟨ξ⟩ x)).
Proof.
  assert (hc : (tCast A'⟨↑⟩ A⟨↑⟩ d⟨↑⟩ (tRel 0))[x .: ξ >> tRel] = tCast A'⟨ξ⟩ A⟨ξ⟩ d⟨ξ⟩ x)
    by (cbn; f_equal; rsimpl).
  cbn; f_equal.
  - rewrite <- hc; now asimpl.
  - f_equal; try f_equal; rsimpl.
  - f_equal; [rsimpl|exact hc].
Qed.

Lemma castPiBody_subst gr A B A' B' e f x (ξ : nat -> nat) :
  (castPiBody gr A B A' B' e f)[x .: ξ >> tRel] =
  tCast B[(tCast A'⟨ξ⟩ A⟨ξ⟩ (castPiDom A B A' B' e)⟨ξ⟩ x) .: ξ >> tRel] B'[x .: ξ >> tRel]
    (tPapp (tPapp (castPiRestPf A B A' B' e)⟨ξ⟩ (castPiDom A B A' B' e)⟨ξ⟩) x)
    (tApp gr f⟨ξ⟩ (tCast A'⟨ξ⟩ A⟨ξ⟩ (castPiDom A B A' B' e)⟨ξ⟩ x)).
Proof. exact (castPiBody_subst_gen gr A B A' B' _ _ f x ξ). Qed.

(** ** Typing of the proof pieces of [castPi] *)
Section EqTyPiTyping.
Context `{GenericTypingProperties}.

(** [hG]: the instances of the source codomain at a cast of the variable are types; it comes from
  reducibility, since the generic typing interface has no substitution. *)
Context {Γ : context} {FS GS FT GT : term}
  (hFS : [Γ |- FS]) (hFT : [Γ |- FT]) (hGT : [Γ,, FT |- GT])
  (hG : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
     [Δ,, FT⟨ρ⟩ |- q : tPrf (tEqTy FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩)] ->
     [Δ,, FT⟨ρ⟩ |- GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]]).

Definition eqTyPiInner : term :=
  tPall FT⟨↑⟩ (tEqTy GS[(tCast FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]
    GT⟨upRen_term_term ↑⟩).

Lemma eqTyPiRest_unfold : eqTyPiRest FS GS FT GT = tPall (tPrf (tEqTy FT FS)) eqTyPiInner.
Proof. reflexivity. Qed.

Lemma ty_eqTyPiInner : [Γ,, tPrf (tEqTy FT FS) |- eqTyPiInner : tProp].
Proof using All.
  pose proof (gobs_wft_prf (ty_eqty hFT hFS)) as hP.
  assert (hΓP : [|- Γ,, tPrf (tEqTy FT FS)]) by (apply wfc_cons; [exact (wfc_wft hFT)|exact hP]).
  assert (hFT1 : [Γ,, tPrf (tEqTy FT FS) |- FT⟨↑⟩])
    by (rewrite <- (wk1_ren_on Γ (tPrf (tEqTy FT FS)) FT); now apply wft_wk).
  assert (hΞ : [|- Γ,, tPrf (tEqTy FT FS),, FT⟨↑⟩]) by (apply wfc_cons; tea).
  eapply ty_pall; [exact hFT1|].
  eapply ty_eqty; [|exact (gobs_wft_up1 hP hFT hGT)].
  pose proof (hG (Γ,, tPrf (tEqTy FT FS)) (wk1 (tPrf (tEqTy FT FS))) (tRel 1)) as h.
  rewrite !wk1_ren_on in h.
  assert (h1 : [Γ,, tPrf (tEqTy FT FS),, FT⟨↑⟩ |- tRel 1 : tPrf (tEqTy FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩)]).
  { eapply ty_var; [exact hΞ|].
    change (tPrf (tEqTy FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩)) with ((tPrf (tEqTy FT FS))⟨↑⟩⟨↑⟩).
    do 2 constructor. }
  specialize (h hΓP h1).
  replace (GS[(tCast FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))])
    with (GS[(tCast FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (@wk1 Γ (tPrf (tEqTy FT FS)) >> (↑ >> tRel))]);
    [exact h|].
  now bsimpl.
Qed.

Lemma ty_eqTyPiRest : [Γ |- eqTyPiRest FS GS FT GT : tProp].
Proof using All.
  rewrite eqTyPiRest_unfold.
  exact (ty_pall (gobs_wft_prf (ty_eqty hFT hFS)) ty_eqTyPiInner).
Qed.

Lemma ty_castPiDom {e} : [Γ |- e : tPrf (eqTyPi FS GS FT GT)] ->
  [Γ |- castPiDom FS GS FT GT e : tPrf (tEqTy FT FS)].
Proof using All. intros he; exact (gobs_pFst (ty_eqty hFT hFS) ty_eqTyPiRest he). Qed.

Lemma ty_castPiRestPf {e} : [Γ |- e : tPrf (eqTyPi FS GS FT GT)] ->
  [Γ |- castPiRestPf FS GS FT GT e : tPrf (eqTyPiRest FS GS FT GT)].
Proof using All. intros he; exact (gobs_pSnd (ty_eqty hFT hFS) ty_eqTyPiRest he). Qed.

Lemma eqTyPiInner_inst (ρ : nat -> nat) d :
  eqTyPiInner⟨upRen_term_term ρ⟩[d..] =
  tPall FT⟨ρ⟩ (tEqTy GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (ρ >> (↑ >> tRel))]
    GT⟨upRen_term_term ρ⟩).
Proof.
  unfold eqTyPiInner; cbn; f_equal; [rsimpl|f_equal; [|rsimpl]].
  asimpl; apply ext_term; intros [|n]; cbn; [f_equal; rsimpl|reflexivity].
Qed.

Lemma eqTyPiInner_inst2 (ρ : nat -> nat) d x :
  (tEqTy GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ d⟨↑⟩ (tRel 0)) .: (ρ >> (↑ >> tRel))] GT⟨upRen_term_term ρ⟩)[x..]
  = tEqTy GS[(tCast FT⟨ρ⟩ FS⟨ρ⟩ d x) .: ρ >> tRel] GT[x .: ρ >> tRel].
Proof.
  cbn; f_equal; [|rsimpl].
  asimpl; apply ext_term; intros [|n]; cbn; [f_equal; rsimpl|reflexivity].
Qed.

Lemma ty_castPiE2 {Δ} (ρ : Δ ≤ Γ) {s d x} : [|- Δ] ->
  [Γ |- s : tPrf (eqTyPiRest FS GS FT GT)] -> [Γ |- d : tPrf (tEqTy FT FS)] -> [Δ |- x : FT⟨ρ⟩] ->
  [Δ |- tPapp (tPapp s⟨ρ⟩ d⟨ρ⟩) x :
    tPrf (tEqTy GS[(tCast FT⟨ρ⟩ FS⟨ρ⟩ d⟨ρ⟩ x) .: ρ >> tRel] GT[x .: ρ >> tRel])].
Proof using All.
  intros hΔ hs hd hx.
  pose proof (gobs_wft_prf (ty_eqty hFT hFS)) as hP.
  pose proof (wft_wk ρ hΔ hP) as hPρ.
  assert (hΔP : [|- Δ,, (tPrf (tEqTy FT FS))⟨ρ⟩]) by (apply wfc_cons; tea).
  assert (hinner : [Δ,, (tPrf (tEqTy FT FS))⟨ρ⟩ |- eqTyPiInner⟨upRen_term_term ρ⟩ : tProp]).
  { pose proof (ty_wk (wk_up (tPrf (tEqTy FT FS)) ρ) hΔP ty_eqTyPiInner) as h.
    now rewrite wk_up_ren_on in h. }
  assert (hs' : [Δ |- s⟨ρ⟩ : tPrf (tPall (tPrf (tEqTy FT FS))⟨ρ⟩ eqTyPiInner⟨upRen_term_term ρ⟩)]).
  { pose proof (ty_wk ρ hΔ hs) as h; rewrite eqTyPiRest_unfold in h; exact h. }
  pose proof (ty_wk ρ hΔ hd) as hd'.
  pose proof (ty_papp hPρ hinner hs' hd') as h1.
  rewrite eqTyPiInner_inst in h1.
  pose proof (wft_wk ρ hΔ hFT) as hFTρ.
  assert (hΔFT : [|- Δ,, FT⟨ρ⟩]) by (apply wfc_cons; tea).
  assert (hq : [Δ,, FT⟨ρ⟩ |- d⟨ρ⟩⟨↑⟩ : tPrf (tEqTy FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩)])
    by exact (gobs_wk1 hFTρ hd').
  assert (hGTρ : [Δ,, FT⟨ρ⟩ |- GT⟨upRen_term_term ρ⟩]).
  { pose proof (wft_wk (wk_up FT ρ) hΔFT hGT) as h; now rewrite wk_up_ren_on in h. }
  pose proof (ty_papp hFTρ (ty_eqty (hG Δ ρ _ hΔ hq) hGTρ) h1 hx) as h2.
  exact (eq_rect _ (fun T => [Δ |- tPapp (tPapp s⟨ρ⟩ d⟨ρ⟩) x : tPrf T]) h2 _
    (eqTyPiInner_inst2 ρ d⟨ρ⟩ x)).
Qed.

End EqTyPiTyping.

(** ** Reducibility *)
Section CastPiLR.
Context `{GenericTypingProperties}.

(** Two PER consequences: from the "cross" relation between the two sides of a cast, the
  relation between two instances of the same side. *)
Lemma perCrossL {Γ l Ta Tb T'} (Ra : [Γ ||-<l> Ta ≅ T']) (Rb : [Γ ||-<l> Tb ≅ T']) {xa xb y} :
  [Ra | Γ ||- xa ≅ y : Ta] -> [Rb | Γ ||- xb ≅ y : Tb] -> [Ra | Γ ||- xa ≅ xb : Ta].
Proof.
  intros ha hb.
  pose proof (irrLRConv (transLR Rb (symLR Ra).(symRed)).(transRed) Rb Ra hb) as hb'.
  etransitivity; [exact ha|symmetry; exact hb'].
Qed.

Lemma perCrossR {Γ l T Ta' Tb'} (Ra : [Γ ||-<l> T ≅ Ta']) (Rb : [Γ ||-<l> T ≅ Tb']) {x ya yb} :
  [Ra | Γ ||- x ≅ ya : T] -> [Rb | Γ ||- x ≅ yb : T] -> [Ra | Γ ||- ya ≅ yb : T].
Proof.
  intros ha hb.
  pose proof (fst (irrLR Rb Ra _ _) hb) as hb'.
  etransitivity; [symmetry; exact ha|exact hb'].
Qed.

Lemma wk_step_ren_on {Γ Δ} (ρ : Δ ≤ Γ) A t : t⟨wk_step A ρ⟩ = t⟨ρ⟩⟨↑⟩.
Proof. now bsimpl. Qed.

Lemma upRen_subst1 (X a : term) (ξ : nat -> nat) : X⟨upRen_term_term ξ⟩[a..] = X[a .: ξ >> tRel].
Proof. rsimpl. Qed.

Lemma ty_eqTyPi_red {Γ e A B FA GA FB GB g} :
  [Γ |- A :⤳*: tProd g FA GA] -> [Γ |- B :⤳*: tProd g FB GB] ->
  [Γ |- e : tPrf (tEqTy A B)] -> [Γ |- e : tPrf (eqTyPi FA GA FB GB)].
Proof.
  intros hA hB he.
  pose proof (ty_eqTy_red_head hA hB HeadProd HeadProd he) as h.
  change (eqTyRed (tProd g FA GA) (tProd g FB GB))
    with (if Nat.eqb g g then eqTyPi FA GA FB GB else pFalse) in h.
  now rewrite Nat.eqb_refl in h.
Qed.

Section Pi.
Context {Γ : context} {l : TypeLevel} {S S' T T' : term}
  (ΠS : [Γ ||-Π<l> S ≅ S']) (ΠT : [Γ ||-Π<l> T ≅ T']).

Notation FS := (ParamRedTy.domL ΠS).
Notation GS := (ParamRedTy.codL ΠS).
Notation FS' := (ParamRedTy.domR ΠS).
Notation GS' := (ParamRedTy.codR ΠS).
Notation FT := (ParamRedTy.domL ΠT).
Notation GT := (ParamRedTy.codL ΠT).
Notation FT' := (ParamRedTy.domR ΠT).
Notation GT' := (ParamRedTy.codR ΠT).

Context (eqg : ParamRedTy.grd ΠS = ParamRedTy.grd ΠT).
Context (hdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> FS⟨ρ⟩ ≅ Z] -> [Δ ||-<l> FT⟨ρ⟩ ≅ Y] -> castRedStmt RY RZ).
Context (hcod : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b a' b'
    (hab : [PolyRed.shpRed ΠS ρ h | Δ ||- a ≅ b : _])
    (hab' : [PolyRed.shpRed ΠT ρ h | Δ ||- a' ≅ b' : _]) Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> GS[a .: ρ >> tRel] ≅ Z] -> [Δ ||-<l> GT[a' .: ρ >> tRel] ≅ Y] -> castRedStmt RZ RY).

Lemma hFS : [Γ |- FS]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΠS)). Qed.
Lemma hGS : [Γ,, FS |- GS]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΠS)). Qed.
Lemma hFS' : [Γ |- FS']. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΠS)). Qed.
Lemma hGS' : [Γ,, FS' |- GS']. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΠS)). Qed.
Lemma hFT : [Γ |- FT]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΠT)). Qed.
Lemma hGT : [Γ,, FT |- GT]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΠT)). Qed.
Lemma hFT' : [Γ |- FT']. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΠT)). Qed.
Lemma hGT' : [Γ,, FT' |- GT']. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΠT)). Qed.
Lemma wfΓ : [|- Γ]. Proof. exact (wfc_wft hFS). Qed.

(** *** Casts of the domain, back from the target to the source *)
Lemma domCastLL {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {q x y} :
  [Δ |- q : tPrf (tEqTy FT⟨ρ⟩ FS⟨ρ⟩)] ->
  [PolyRed.shpRed ΠT ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΠS ρ h | Δ ||- tCast FT⟨ρ⟩ FS⟨ρ⟩ q x ≅ tCast FT⟨ρ⟩ FS⟨ρ⟩ q y : _].
Proof.
  intros hq hxy.
  pose (RZ := lrefl (PolyRed.shpRed ΠS ρ h)).
  pose (RY := lrefl (PolyRed.shpRed ΠT ρ h)).
  pose proof (hdom Δ ρ h _ _ _ _ RZ RY RZ RY q q x y hq hq (fst (irrLR _ RY _ _) hxy)) as hc.
  exact (fst (irrLR RZ _ _ _) hc).
Qed.

Lemma domCastRR {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {q x y} :
  [Δ |- q : tPrf (tEqTy FT'⟨ρ⟩ FS'⟨ρ⟩)] ->
  [PolyRed.shpRed ΠT ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΠS ρ h | Δ ||- tCast FT'⟨ρ⟩ FS'⟨ρ⟩ q x ≅ tCast FT'⟨ρ⟩ FS'⟨ρ⟩ q y : _].
Proof.
  intros hq hxy.
  pose (RZ := urefl (PolyRed.shpRed ΠS ρ h)).
  pose (RY := urefl (PolyRed.shpRed ΠT ρ h)).
  pose proof (hdom Δ ρ h _ _ _ _ RZ RY (PolyRed.shpRed ΠS ρ h) (PolyRed.shpRed ΠT ρ h) q q x y hq hq
    (irrLRConv (PolyRed.shpRed ΠT ρ h) _ RY hxy)) as hc.
  exact (irrLRConv (symmetry (PolyRed.shpRed ΠS ρ h)) RZ _ hc).
Qed.

Lemma domCastLR {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {qL qR x y} :
  [Δ |- qL : tPrf (tEqTy FT⟨ρ⟩ FS⟨ρ⟩)] -> [Δ |- qR : tPrf (tEqTy FT'⟨ρ⟩ FS'⟨ρ⟩)] ->
  [PolyRed.shpRed ΠT ρ h | Δ ||- x ≅ y : _] ->
  [PolyRed.shpRed ΠS ρ h | Δ ||- tCast FT⟨ρ⟩ FS⟨ρ⟩ qL x ≅ tCast FT'⟨ρ⟩ FS'⟨ρ⟩ qR y : _].
Proof.
  intros hqL hqR hxy.
  exact (hdom Δ ρ h _ _ _ _ (PolyRed.shpRed ΠS ρ h) (PolyRed.shpRed ΠT ρ h)
    (lrefl (PolyRed.shpRed ΠS ρ h)) (lrefl (PolyRed.shpRed ΠT ρ h)) qL qR x y hqL hqR hxy).
Qed.

(** *** The codomains at a cast of the variable are types *)
Lemma hGL : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
  [Δ,, FT⟨ρ⟩ |- q : tPrf (tEqTy FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩)] ->
  [Δ,, FT⟨ρ⟩ |- GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]].
Proof.
  intros Δ ρ q h hq.
  pose proof (wft_wk ρ h hFT) as hFTρ.
  assert (hΔ' : [|- Δ,, FT⟨ρ⟩]) by (apply wfc_cons; tea).
  pose (ρ' := wk_step FT⟨ρ⟩ ρ).
  assert (hvar : [PolyRed.shpRed ΠT ρ' hΔ' | Δ,, FT⟨ρ⟩ ||- tRel 0 ≅ tRel 0 : _]).
  { eapply var0; [unfold ρ'; now rewrite wk_step_ren_on|exact hFTρ]. }
  assert (hq' : [Δ,, FT⟨ρ⟩ |- q : tPrf (tEqTy FT⟨ρ'⟩ FS⟨ρ'⟩)]) by (unfold ρ'; now rewrite !wk_step_ren_on).
  pose proof (escape (PolyRed.posRed ΠS ρ' hΔ' (domCastLL ρ' hΔ' hq' hvar))) as hw.
  unfold ρ' in hw; rewrite !wk_step_ren_on in hw.
  replace (GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))])
    with (GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (wk_step FT⟨ρ⟩ ρ >> tRel)]); [exact hw|].
  now bsimpl.
Qed.

Lemma hGR : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ] ->
  [Δ,, FT'⟨ρ⟩ |- q : tPrf (tEqTy FT'⟨ρ⟩⟨↑⟩ FS'⟨ρ⟩⟨↑⟩)] ->
  [Δ,, FT'⟨ρ⟩ |- GS'[(tCast FT'⟨ρ⟩⟨↑⟩ FS'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]].
Proof.
  intros Δ ρ q h hq.
  pose proof (wft_wk ρ h hFT') as hFTρ.
  assert (hΔ' : [|- Δ,, FT'⟨ρ⟩]) by (apply wfc_cons; tea).
  pose (ρ' := wk_step FT'⟨ρ⟩ ρ).
  assert (hvar : [PolyRed.shpRed ΠT ρ' hΔ' | Δ,, FT'⟨ρ⟩ ||- tRel 0 ≅ tRel 0 : _]).
  { eapply var0conv; [|exact hFTρ].
    pose proof (escapeEq (PolyRed.shpRed ΠT ρ' hΔ')) as c.
    unfold ρ' in c |- *; symmetry.
    rewrite <- (wk_step_ren_on ρ FT'⟨ρ⟩ FT'); exact c. }
  assert (hq' : [Δ,, FT'⟨ρ⟩ |- q : tPrf (tEqTy FT'⟨ρ'⟩ FS'⟨ρ'⟩)]) by (unfold ρ'; now rewrite !wk_step_ren_on).
  pose proof (escape (symmetry (PolyRed.posRed ΠS ρ' hΔ' (domCastRR ρ' hΔ' hq' hvar)))) as hw.
  unfold ρ' in hw; rewrite !wk_step_ren_on in hw.
  replace (GS'[(tCast FT'⟨ρ⟩⟨↑⟩ FS'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))])
    with (GS'[(tCast FT'⟨ρ⟩⟨↑⟩ FS'⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (wk_step FT'⟨ρ⟩ ρ >> tRel)]); [exact hw|].
  now bsimpl.
Qed.

Notation gS := (ParamRedTy.grd ΠS).

Lemma redS : [Γ |- S :⤳*: tProd gS FS GS].
Proof. exact (ParamRedTyPack.red (ParamRedTy.redL ΠS)). Qed.
Lemma redS' : [Γ |- S' :⤳*: tProd gS FS' GS'].
Proof. exact (ParamRedTyPack.red (ParamRedTy.redR ΠS)). Qed.
Lemma redT : [Γ |- T :⤳*: tProd gS FT GT].
Proof. rewrite eqg; exact (ParamRedTyPack.red (ParamRedTy.redL ΠT)). Qed.
Lemma redT' : [Γ |- T' :⤳*: tProd gS FT' GT'].
Proof. rewrite eqg; exact (ParamRedTyPack.red (ParamRedTy.redR ΠT)). Qed.

Lemma convS : [Γ |- S ≅ tProd gS FS GS].
Proof. pose proof (whredL_conv (LRPi' ΠS)) as h; cbn in h; exact h. Qed.
Lemma convT : [Γ |- T ≅ tProd gS FT GT].
Proof. pose proof (whredL_conv (LRPi' ΠT)) as h; cbn in h; now rewrite eqg. Qed.
Lemma convPiS : [Γ |- tProd gS FS GS ≅ tProd gS FS' GS'].
Proof. exact (ParamRedTy.eq ΠS). Qed.
Lemma convPiT : [Γ |- tProd gS FT GT ≅ tProd gS FT' GT'].
Proof. rewrite eqg; exact (ParamRedTy.eq ΠT). Qed.
Lemma convS' : [Γ |- S' ≅ tProd gS FS' GS'].
Proof.
  etransitivity; [symmetry; exact (escapeEq (LRPi' ΠS))|].
  etransitivity; [exact convS|exact convPiS].
Qed.
Lemma convT' : [Γ |- T' ≅ tProd gS FT GT].
Proof. etransitivity; [symmetry; exact (escapeEq (LRPi' ΠT))|exact convT]. Qed.

Section Terms.
Context {e e' t t' : term}
  (he : [Γ |- e : tPrf (tEqTy S T)]) (he' : [Γ |- e' : tPrf (tEqTy S' T')])
  (Rt : [LRPi' ΠS | Γ ||- t ≅ t' : S]).

Lemma heL : [Γ |- e : tPrf (eqTyPi FS GS FT GT)].
Proof. exact (ty_eqTyPi_red redS redT he). Qed.
Lemma heR : [Γ |- e' : tPrf (eqTyPi FS' GS' FT' GT')].
Proof. exact (ty_eqTyPi_red redS' redT' he'). Qed.
Lemma hdL : [Γ |- castPiDom FS GS FT GT e : tPrf (tEqTy FT FS)].
Proof. exact (ty_castPiDom hFS hFT hGT hGL heL). Qed.
Lemma hdR : [Γ |- castPiDom FS' GS' FT' GT' e' : tPrf (tEqTy FT' FS')].
Proof. exact (ty_castPiDom hFS' hFT' hGT' hGR heR). Qed.
Lemma hsL : [Γ |- castPiRestPf FS GS FT GT e : tPrf (eqTyPiRest FS GS FT GT)].
Proof. exact (ty_castPiRestPf hFS hFT hGT hGL heL). Qed.
Lemma hsR : [Γ |- castPiRestPf FS' GS' FT' GT' e' : tPrf (eqTyPiRest FS' GS' FT' GT')].
Proof. exact (ty_castPiRestPf hFS' hFT' hGT' hGR heR). Qed.

(** The two λ bodies, at related arguments, are related. *)
Lemma castPi_cross {Δ} (ρ : Δ ≤ Γ) (h : [|- Δ]) {a b}
  (hab : [PolyRed.shpRed ΠT ρ h | Δ ||- a ≅ b : _]) :
  [PolyRed.posRed ΠT ρ h hab | Δ ||- (castPiBody gS FS GS FT GT e t)[a .: ρ >> tRel]
     ≅ (castPiBody gS FS' GS' FT' GT' e' t')[b .: ρ >> tRel] : _].
Proof.
  rewrite !castPiBody_subst.
  pose proof (escapeTm _ hab) as (ha & hb & _).
  assert (hb' : [Δ |- b : FT'⟨ρ⟩]) by (eapply ty_conv; [exact hb|exact (escapeEq (PolyRed.shpRed ΠT ρ h))]).
  pose proof (ty_wk ρ h hdL) as hdLρ; pose proof (ty_wk ρ h hdR) as hdRρ.
  pose proof (domCastLR ρ h hdLρ hdRρ hab) as hS.
  pose proof (escapeTm _ hS) as (haS & hbS & _).
  assert (happ : [PolyRed.posRed ΠS ρ h hS | Δ ||-
      tApp gS t⟨ρ⟩ (tCast FT⟨ρ⟩ FS⟨ρ⟩ (castPiDom FS GS FT GT e)⟨ρ⟩ a)
    ≅ tApp gS t'⟨ρ⟩ (tCast FT'⟨ρ⟩ FS'⟨ρ⟩ (castPiDom FS' GS' FT' GT' e')⟨ρ⟩ b) : _]).
  { pose proof (PiRedTmEq.eqApp Rt ρ h hS) as happ0.
    eapply redSubstTmEq; [exact happ0| |].
    - eapply redtm_meta_conv; [eapply redtm_app; [|exact haS]| |reflexivity].
      + exact (redtm_wk ρ h (tmr_wf_red (PiRedTmEq.red (PiRedTmEq.redL Rt)))).
      + symmetry; apply upRen_subst1.
    - eapply redtm_conv; [eapply redtm_meta_conv; [eapply redtm_app; [|exact hbS]| |reflexivity]|].
      + exact (redtm_wk ρ h (tmr_wf_red (PiRedTmEq.red (PiRedTmEq.redR Rt)))).
      + symmetry; apply upRen_subst1.
      + exact (escapeEq (PolyRed.posRed ΠS ρ h (urefl hS))). }
  pose proof (ty_castPiE2 hFS hFT hGT hGL ρ h hsL hdL ha) as he2L.
  pose proof (ty_castPiE2 hFS' hFT' hGT' hGR ρ h hsR hdR hb') as he2R.
  exact (hcod Δ ρ h _ _ a b hS hab _ _ _ _ (PolyRed.posRed ΠS ρ h hS) (PolyRed.posRed ΠT ρ h hab)
    (lrefl (PolyRed.posRed ΠS ρ h hS)) (lrefl (PolyRed.posRed ΠT ρ h hab)) _ _ _ _ he2L he2R happ).
Qed.

Lemma castPi_bodies :
  [Γ,, FT |- castPiBody gS FS GS FT GT e t : GT] ×
  [Γ,, FT |- castPiBody gS FS' GS' FT' GT' e' t' : GT] ×
  [Γ,, FT |- castPiBody gS FS GS FT GT e t ≅ castPiBody gS FS' GS' FT' GT' e' t' : GT] ×
  [Γ,, FT |- GT ≅ GT'].
Proof.
  pose proof (instKripkeFamTm (hA := fun Δ ρ h => PolyRed.shpRed ΠT ρ h)
    (hB := fun Δ a b ρ h hab => PolyRed.posRed ΠT ρ h hab) wfΓ
    (fun Δ a b ρ h hab => castPi_cross ρ h hab)) as hk.
  pose proof (escapeTm _ hk) as (h1 & h2 & h3).
  split; [exact h1|split; [exact h2|split; [exact h3|]]].
  exact (escapeEq (instKripkeFam wfΓ (fun Δ a b ρ h hab => PolyRed.posRed ΠT ρ h hab))).
Qed.

Lemma castPi_bodyR :
  [Γ,, FT' |- castPiBody gS FS' GS' FT' GT' e' t' : GT'] × [Γ,, FT' |- GT ≅ GT'].
Proof.
  pose proof (instKripkeFamConvTm (hA := fun Δ ρ h => PolyRed.shpRed ΠT ρ h)
    (hB := fun Δ a b ρ h hab => PolyRed.posRed ΠT ρ h hab) wfΓ
    (fun Δ a b ρ h hab => castPi_cross ρ h hab)) as hk.
  pose proof (escapeTm _ hk) as (h1 & h2 & h3).
  pose proof (escapeEq (instKripkeFamConv wfΓ (fun Δ a b ρ h hab => PolyRed.posRed ΠT ρ h hab))) as hc.
  split; [eapply ty_conv; [exact h2|exact hc]|exact hc].
Qed.

Lemma castPiRedTm : [LRPi' ΠT | Γ ||- tCast S T e t ≅ tCast S' T' e' t' : T].
Proof.
  pose proof (escapeTm _ Rt) as (ht & ht0 & _).
  assert (ht' : [Γ |- t' : S']) by (eapply ty_conv; [exact ht0|exact (escapeEq (LRPi' ΠS))]).
  destruct castPi_bodies as (hbL & hbR & hbLR & hGG).
  destruct castPi_bodyR as (hbR' & hGG').
  assert (hnL : [Γ |- castPi gS FS GS FT GT e t : tProd gS FT GT])
    by (rewrite castPi_lam; eapply ty_lam; [exact hFT|exact hbL]).
  assert (hnR : [Γ |- castPi gS FS' GS' FT' GT' e' t' : tProd gS FT GT]).
  { rewrite castPi_lam; eapply ty_conv; [eapply ty_lam; [exact hFT'|exact hbR']|symmetry; exact convPiT]. }
  assert (rL : [Γ |- tCast S T e t ⤳* castPi gS FS GS FT GT e t : tProd gS FT GT]).
  { eapply redtm_conv; [|exact convT].
    etransitivity; [eapply redtm_cast_whnf; [exact redS|exact convS|exact redT|constructor|exact he|exact ht]|].
    eapply (redtm_conv (A := tProd gS FT GT)); [|symmetry; exact convT].
    eapply redtm_castPi; [exact hFS|exact hGS|exact hFT|exact hGT| |eapply ty_conv; [exact ht|exact convS]].
    eapply ty_eqTy_whnf_head; [exact redS|exact redT|constructor|exact he]. }
  assert (rR : [Γ |- tCast S' T' e' t' ⤳* castPi gS FS' GS' FT' GT' e' t' : tProd gS FT GT]).
  { eapply redtm_conv; [|exact convT'].
    etransitivity; [eapply redtm_cast_whnf; [exact redS'|exact convS'|exact redT'|constructor|exact he'|exact ht']|].
    eapply (redtm_conv (A := tProd gS FT' GT')); [|symmetry; etransitivity; [exact convT'|exact convPiT]].
    eapply redtm_castPi; [exact hFS'|exact hGS'|exact hFT'|exact hGT'| |eapply ty_conv; [exact ht'|exact convS']].
    eapply ty_eqTy_whnf_head; [exact redS'|exact redT'|constructor|exact he']. }
  assert (isfunL : isLRFun (ParamRedTy.toPack ΠT) (castPi gS FS GS FT GT e t)).
  { rewrite castPi_lam; eapply LamLRFun'.
    - exact eqg.
    - exact hFT.
    - etransitivity; [exact (ParamRedTy.eqdom ΠT)|symmetry; exact (ParamRedTy.eqdom ΠT)].
    - intros Δ a b ρ h ha; exact (perCrossL _ _ (castPi_cross ρ h ha) (castPi_cross ρ h (urefl ha))). }
  assert (isfunR : isLRFun (ParamRedTy.toPack ΠT) (castPi gS FS' GS' FT' GT' e' t')).
  { rewrite castPi_lam; eapply LamLRFun'.
    - exact eqg.
    - exact hFT'.
    - exact (ParamRedTy.eqdom ΠT).
    - intros Δ a b ρ h ha; symmetry.
      exact (perCrossR _ _ (castPi_cross ρ h ha) (castPi_cross ρ h (lrefl ha))). }
  assert (redL : [Γ |- tCast S T e t :⤳*: castPi gS FS GS FT GT e t : outTy (ParamRedTy.toPack ΠT)])
    by (cbn; rewrite <- eqg; split; [exact hnL|exact rL]).
  assert (redR : [Γ |- tCast S' T' e' t' :⤳*: castPi gS FS' GS' FT' GT' e' t' : outTy (ParamRedTy.toPack ΠT)])
    by (cbn; rewrite <- eqg; split; [exact hnR|exact rR]).
  exists {| PiRedTmEq.nf := castPi gS FS GS FT GT e t; PiRedTmEq.red := redL; PiRedTmEq.isfun := isfunL |}
    {| PiRedTmEq.nf := castPi gS FS' GS' FT' GT' e' t'; PiRedTmEq.red := redR; PiRedTmEq.isfun := isfunR |}; cbn.
  - rewrite <- eqg, !castPi_lam.
    eapply lambda_cong; [exact hFT|exact hFT'|exact hGT|exact hbL|exact hbR|exact hbR'
      |exact (ParamRedTy.eqdom ΠT)|exact hGG|exact hGG'|exact hbLR].
  - intros Δ a b ρ h hab.
    pose proof (escapeTm _ hab) as (ha & hb & _).
    assert (hb' : [Δ |- b : FT'⟨ρ⟩]) by (eapply ty_conv; [exact hb|exact (escapeEq (PolyRed.shpRed ΠT ρ h))]).
    pose proof (wft_wk ρ h hFT) as hFTρ; pose proof (wft_wk ρ h hFT') as hFTρ'.
    assert (hΔ1 : [|- Δ,, FT⟨ρ⟩]) by (apply wfc_cons; tea).
    assert (hΔ1' : [|- Δ,, FT'⟨ρ⟩]) by (apply wfc_cons; tea).
    pose proof (ty_wk (wk_up FT ρ) hΔ1 hbL) as hbLρ; rewrite !wk_up_ren_on in hbLρ.
    pose proof (ty_wk (wk_up FT' ρ) hΔ1' hbR') as hbRρ; rewrite !wk_up_ren_on in hbRρ.
    rewrite <- eqg.
    eapply redSubstTmEq; [exact (castPi_cross ρ h hab)| |].
    + eapply redtm_meta_conv; [exact (redtm_beta hFTρ hbLρ ha)|symmetry; apply upRen_subst1|symmetry; apply upRen_subst1].
    + eapply redtm_meta_conv; [exact (redtm_beta hFTρ' hbRρ hb')|symmetry; apply upRen_subst1|symmetry; apply upRen_subst1].
Qed.

End Terms.

Lemma castPi : castRedStmt (LRPi' ΠS) (LRPi' ΠT).
Proof. intros e e' t t' he he' Rt; exact (castPiRedTm he he' Rt). Qed.

End Pi.
End CastPiLR.
