(** * LogRel.LogicalRelation.Introductions.CastPi: reducibility of casts between Π types (stage OB).

  A cast between Π types is an η-expansion ([castPi]): its domain casts the argument back, and
  its codomain casts the result.  The typing of the pieces of [castPi] needs substitution, which
  the generic typing interface does not have; it comes from reducibility instead (the induction
  hypotheses on the domains and codomains). *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Cast.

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
  (hG : forall Δ (ρ : Δ ≤ Γ) q, [|- Δ,, FT⟨ρ⟩] ->
     [Δ,, FT⟨ρ⟩ |- q : tPrf (tEqTy FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩)] ->
     [Δ,, FT⟨ρ⟩ |- GS[(tCast FT⟨ρ⟩⟨↑⟩ FS⟨ρ⟩⟨↑⟩ q (tRel 0)) .: (ρ >> (↑ >> tRel))]]).

Definition eqTyPiInner : term :=
  tPall FT⟨↑⟩ (tEqTy GS[(tCast FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))]
    GT⟨upRen_term_term ↑⟩).

Lemma eqTyPiRest_unfold : eqTyPiRest FS GS FT GT = tPall (tPrf (tEqTy FT FS)) eqTyPiInner.
Proof. reflexivity. Qed.

Lemma ty_eqTyPiInner : [Γ,, tPrf (tEqTy FT FS) |- eqTyPiInner : tProp].
Proof.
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
  specialize (h hΞ h1).
  replace (GS[(tCast FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (↑ >> (↑ >> tRel))])
    with (GS[(tCast FT⟨↑⟩⟨↑⟩ FS⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) .: (@wk1 Γ (tPrf (tEqTy FT FS)) >> (↑ >> tRel))]);
    [exact h|].
  now bsimpl.
Qed.

Lemma ty_eqTyPiRest : [Γ |- eqTyPiRest FS GS FT GT : tProp].
Proof.
  rewrite eqTyPiRest_unfold.
  exact (ty_pall (gobs_wft_prf (ty_eqty hFT hFS)) ty_eqTyPiInner).
Qed.

Lemma ty_castPiDom {e} : [Γ |- e : tPrf (eqTyPi FS GS FT GT)] ->
  [Γ |- castPiDom FS GS FT GT e : tPrf (tEqTy FT FS)].
Proof. intros he; exact (gobs_pFst (ty_eqty hFT hFS) ty_eqTyPiRest he). Qed.

Lemma ty_castPiRestPf {e} : [Γ |- e : tPrf (eqTyPi FS GS FT GT)] ->
  [Γ |- castPiRestPf FS GS FT GT e : tPrf (eqTyPiRest FS GS FT GT)].
Proof. intros he; exact (gobs_pSnd (ty_eqty hFT hFS) ty_eqTyPiRest he). Qed.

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
Proof.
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
  pose proof (ty_papp hFTρ (ty_eqty (hG Δ ρ _ hΔFT hq) hGTρ) h1 hx) as h2.
  exact (eq_rect _ (fun T => [Δ |- tPapp (tPapp s⟨ρ⟩ d⟨ρ⟩) x : tPrf T]) h2 _
    (eqTyPiInner_inst2 ρ d⟨ρ⟩ x)).
Qed.

End EqTyPiTyping.
