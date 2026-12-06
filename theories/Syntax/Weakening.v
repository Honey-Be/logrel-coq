(** * LogRel.Syntax.Weakening: definition of well-formed weakenings, and some properties. *)
From Stdlib Require Import Lia ssrbool.
From Equations Require Import Equations.
From LogRel Require Import Utils AutoSubst.Extra Notations.
From LogRel.Syntax Require Import BasicAst Context NormalForms.

(** ** Raw weakenings *)

(** Weakenings are an intentional representation of a subclass of renamings
(order-preserving ones), to allow easy proofs by induction. There is a unique
representation for extensionally equal renamings. *)

Inductive weakening : Set :=
  | _wk_empty : weakening
  | _wk_step (w : weakening) : weakening
  | _wk_up (w : weakening) : weakening.

Equations Derive NoConfusion EqDec for weakening.

Fixpoint _wk_id (Γ : context) : weakening :=
  match Γ with
    | nil => _wk_empty
    | cons _ Γ' => _wk_up (_wk_id Γ')
  end.

(** Transforms an (intentional) weakening into a renaming. *)
Fixpoint wk_to_ren (ρ : weakening) : nat -> nat :=
  match ρ with
    | _wk_empty => id
    | _wk_step ρ' => (wk_to_ren ρ') >> S
    | _wk_up ρ' => up_ren (wk_to_ren ρ')
  end.

Lemma wk_to_ren_id Γ : (wk_to_ren (_wk_id Γ)) =1 id.
Proof.
  induction Γ.
  1: reflexivity.
  intros [] ; cbn.
  2: rewrite IHΓ.
  all: reflexivity.
Qed.

Coercion wk_to_ren : weakening >-> Funclass.


(** ** Instance: how to rename by a well-formed weakening. *)

#[global] Instance Ren1_wk {Y Z : Type} `(ren : Ren1 (nat -> nat) Y Z) :
(Ren1 weakening Y Z) := fun ρ t => t⟨wk_to_ren ρ⟩.

Arguments Ren1_wk {_ _ _} _ _/.

Fixpoint wk_compose (ρ ρ' : weakening) : weakening :=
  match ρ, ρ' with
    | _wk_empty , _ => ρ'
    | _wk_step ν , _ => _wk_step (wk_compose ν ρ')
    | _wk_up ν, _wk_empty => ρ
    | _wk_up ν, _wk_step ν' => _wk_step (wk_compose ν ν')
    | _wk_up ν, _wk_up ν' => _wk_up (wk_compose ν ν')
  end.

Lemma wk_compose_compose (ρ ρ' : weakening) : wk_to_ren (wk_compose ρ ρ') =1 ρ' >> ρ.
Proof.
  induction ρ in ρ' |- *.
  - reflexivity.
  - cbn.
    rewrite IHρ.
    now fsimpl.
  - destruct ρ'.
    + reflexivity.
    + cbn.
      rewrite IHρ.
      now asimpl.
    + cbn.
      asimpl.
      rewrite IHρ.
      now asimpl.
Qed.

(** ** Well-formed weakenings between two contexts *)

(** To avoid dependency issues, we define well-formed weakenings as
a predicate on raw weakenings defined above, rather than directly
using indexed weakenings. *)

Inductive well_weakening : weakening -> context -> context -> Type :=
  | well_empty : well_weakening _wk_empty ε ε
  | well_step {Γ Δ : context} (A : term) (ρ : weakening) :
    well_weakening ρ Γ Δ -> well_weakening (_wk_step ρ) (Γ,, A) Δ
  | well_up {Γ Δ : context} (A : term) (ρ : weakening) :
    well_weakening ρ Γ Δ -> well_weakening (_wk_up ρ) (Γ,, A⟨ρ⟩) (Δ,, A).

Derive Signature for well_weakening.

Lemma well_wk_irr : forall ρ Γ Δ (w1 w2 : well_weakening ρ Γ Δ), w1 = w2.
Proof.
induction w1.
+ now depelim w2.
+ now depelim w2; now f_equal.
+ depelim w2.
  replace e' with (@eq_refl _ (A⟨ρ⟩)) in H by apply eqdec_uip, term_EqDec.
  cbn in H; rewrite H; now f_equal.
Qed.

Lemma well_wk_id (Γ : context) : well_weakening (_wk_id Γ) Γ Γ.
Proof.
  induction Γ as [|d].
  1: econstructor.
  replace d with (d⟨wk_to_ren (_wk_id Γ)⟩) at 2.
  1: now econstructor.
  cbn.
  f_equal.
  rewrite wk_to_ren_id.
  now asimpl.
Qed.

Lemma well_wk_compose {ρ ρ' : weakening} {Δ Δ' Δ'' : context} :
  well_weakening ρ Δ Δ' -> well_weakening ρ' Δ' Δ'' -> well_weakening (wk_compose ρ ρ') Δ Δ''.
Proof.
  intros H H'.
  induction H as [| | ? ? ? ν] in ρ', Δ'', H' |- *.
  all: cbn.
  - eassumption.
  - econstructor. auto.
  - inversion H' as [| | ? ? A' ν']; subst ; clear H'.
    1: now econstructor ; auto.
    asimpl ; refold.
    erewrite extRen_term ; refold.
    2: symmetry ; now apply wk_compose_compose.
    econstructor ; auto.
Qed.

#[projections(primitive)]Record wk_well_wk {Γ Δ : context} :=
  { wk :> weakening ; well_wk :> well_weakening wk Γ Δ}.
Arguments wk_well_wk : clear implicits.
Arguments Build_wk_well_wk : clear implicits.
Notation "Γ ≤ Δ" := (wk_well_wk Γ Δ).

Lemma wk_well_wk_wk_eq : forall Γ Δ (ρ1 ρ2 : Γ ≤ Δ),
  ρ1.(wk) = ρ2.(wk) -> ρ1 = ρ2.
Proof.
intros Γ Δ [ρ1 w1] [ρ2 w2]; cbn; intros <-.
assert (e : w1 = w2) by apply well_wk_irr; now destruct e.
Qed.

#[global] Hint Resolve well_wk : core.

(** ** Instance: how to rename by a well-formed weakening. *)

#[global] Instance Ren1_well_wk {Y Z : Type} `{Ren1 (nat -> nat) Y Z} {Γ Δ : context} :
  (Ren1 (Γ ≤ Δ) Y Z) :=
  fun ρ t => t⟨wk_to_ren ρ.(wk)⟩.

Arguments Ren1_well_wk {_ _ _ _ _} _ _/.

Ltac fold_wk_ren :=
  change (@ren1 _ _ _ Ren_term (wk_to_ren (@wk _ _ ?ρ)))
    with (@ren1 _ _ _ (@Ren1_well_wk _ _ _ _ _) ρ);
  change (@ren1 _ _ _ (@Ren1_wk _ _ _) (@wk _ _ ?ρ))
    with (@ren1 _ _ _ (@Ren1_well_wk _ _ _ _ _) ρ).

Smpl Add 20 fold_wk_ren : refold.

Ltac change_well_wk :=
    change ren_term with (@ren1 _ _ _ Ren1_well_wk) in *.

Smpl Add 10 change_well_wk : refold.

(** Constructors of well-typed weakenings *)

Definition wk_empty : (ε ≤ ε) := {| wk := _wk_empty ; well_wk := well_empty |}.

Definition wk_step {Γ Δ} A (ρ : Γ ≤ Δ) : (Γ,,A) ≤ Δ :=
  {| wk := _wk_step ρ ; well_wk := well_step A ρ ρ |}.

Definition wk_up {Γ Δ} A (ρ : Γ ≤ Δ) : (Γ,,  A⟨ρ⟩) ≤ (Δ ,, A) :=
  {| wk := _wk_up ρ ; well_wk := well_up A ρ ρ |}.

Definition wk_id {Γ} : Γ ≤ Γ :=
  {| wk := _wk_id Γ ; well_wk := well_wk_id Γ |}.

Definition wk_well_wk_compose {Γ Γ' Γ'' : context} (ρ : Γ ≤ Γ') (ρ' : Γ' ≤ Γ'') : Γ ≤ Γ'' :=
  {| wk := wk_compose ρ.(wk) ρ'.(wk) ; well_wk := well_wk_compose ρ.(well_wk) ρ'.(well_wk) |}.
Notation "ρ ∘w ρ'" := (wk_well_wk_compose ρ ρ').

(** ** The ubiquitous operation of adding one variable at the end of a context *)

Definition wk1 {Γ} A : Γ,, A ≤ Γ := wk_step A (wk_id (Γ := Γ)).

Lemma well_length {Γ Δ : context} (ρ : Γ ≤ Δ) : #|Δ| <= #|Γ|.
Proof.
  destruct ρ as [ρ wellρ].
  induction wellρ.
  all: cbn ; lia.
Qed.

Lemma id_ren (Γ : context) (ρ : Γ ≤ Γ) : ρ.(wk) = (_wk_id Γ).
Proof.
  destruct ρ as [ρ wellρ] ; cbn.
  pose proof (@eq_refl _ #|Γ|) as eΓ.
  revert eΓ wellρ.
  generalize Γ at 2 4.
  intros Δ e wellρ.
  induction wellρ in e |- *.
  all: cbn.
  - reflexivity.
  - pose proof (well_length {| wk := ρ ; well_wk := wellρ |}).
    now cbn in * ; lia.
  - rewrite IHwellρ.
    2: now cbn in * ; lia.
    reflexivity.
Qed.

Lemma wk1_ren {Γ A} : @wk1 Γ A =1 ↑.
Proof.
  intros ? ; cbv -[wk_to_ren _wk_id]. cbn.
  now rewrite wk_to_ren_id.
Qed.

Lemma wk_up_ren {Γ Δ A} (ρ : Δ ≤ Γ) :
  wk_up A ρ =1 upRen_term_term ρ.
Proof.
  intros; cbn; now asimpl.
Qed.

Section RenWlWhnf.

  Context {Γ Δ} (ρ : Δ ≤ Γ).

  Lemma whne_ren_wl t : whne t -> whne (t⟨ρ⟩).
  Proof.
    apply whne_ren.
  Qed.

  Lemma whnf_ren_wl t : whnf t -> whnf (t⟨ρ⟩).
  Proof.
    apply whnf_ren.
  Qed.

  Lemma isType_ren_wl A : isType A -> isType (A⟨ρ⟩).
  Proof.
    apply isType_ren.
  Qed.

  Lemma isPosType_ren_wl A : isPosType A -> isPosType (A⟨ρ⟩).
  Proof.
    apply isPosType_ren.
  Qed.

  Lemma isFun_ren_wl f : isFun f -> isFun (f⟨ρ⟩).
  Proof.
    apply isFun_ren.
  Qed.

  Lemma isPair_ren_wl f : isPair f -> isPair (f⟨ρ⟩).
  Proof.
    apply isPair_ren.
  Qed.

  Lemma isCanonical_ren_wl t : isCanonical t <~> isCanonical (t⟨ρ⟩).
  Proof.
    symmetry.
    apply isCanonical_ren.
  Qed.

End RenWlWhnf.

#[global] Hint Resolve whne_ren_wl whnf_ren_wl isType_ren_wl isPosType_ren_wl isFun_ren_wl isCanonical_ren_wl : gen_typing.

(** ** Adaptation of AutoSubst's asimpl to well typed weakenings *)

Ltac bsimpl' :=
  repeat (first
    [ progress setoid_rewrite substSubst_term_pointwise
    | progress setoid_rewrite substSubst_term
    | progress setoid_rewrite substRen_term_pointwise
    | progress setoid_rewrite substRen_term
    | progress setoid_rewrite renSubst_term_pointwise
    | progress setoid_rewrite renSubst_term
    | progress setoid_rewrite renRen'_term_pointwise
    | progress setoid_rewrite renRen_term
    | progress setoid_rewrite varLRen'_term_pointwise
    | progress setoid_rewrite varLRen'_term
    | progress setoid_rewrite varL'_term_pointwise
    | progress setoid_rewrite varL'_term
    | progress setoid_rewrite rinstId'_term_pointwise
    | progress setoid_rewrite rinstId'_term
    | progress setoid_rewrite instId'_term_pointwise
    | progress setoid_rewrite instId'_term
    | progress setoid_rewrite wk_to_ren_id
    | progress setoid_rewrite wk_compose_compose
    | progress setoid_rewrite id_ren
    | progress setoid_rewrite wk1_ren
    | progress setoid_rewrite scons_eta' (** missing from AutoSubst's database? *)
    | progress unfold
        up_term_term, upRen_term_term, up_ren, wk_well_wk_compose,
        wk_id, wk_step, wk_up, wk_empty (**, _wk_up, _wk_step *)
    | progress cbn[subst_term ren_term wk wk_to_ren]
    | progress fsimpl ]).

Ltac bsimpl := check_no_evars;
                repeat
                 unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                  Up_term_term, Up_term, up_term, Subst_term, Subst1, subst1,
                  Ren1_subst, Ren1_wk, Ren1_well_wk
                  in *; bsimpl'; minimize.

(** ** Weakenings play well with context access *)

Lemma in_ctx_wk (Γ Δ : context) n decl (ρ : Δ ≤ Γ) :
in_ctx Γ n decl ->
in_ctx Δ (ρ n) (decl⟨ρ⟩).
Proof.
intros Hdecl.
destruct ρ as [ρ wfρ] ; cbn in *.
induction wfρ in n, decl, Hdecl |- *.
- inversion Hdecl.
- cbn.
  replace (decl⟨_⟩) with (decl⟨ρ⟩⟨↑⟩) by now asimpl.
  now econstructor.
- destruct n ; cbn.
  + inversion Hdecl ; subst ; clear Hdecl.
    replace (A⟨↑⟩⟨_⟩) with (A⟨ρ⟩⟨↑⟩) by now asimpl.
    now constructor.
  + inversion Hdecl ; subst ; cbn in * ; refold.
    replace (d⟨_⟩⟨_⟩) with (d⟨ρ⟩⟨↑⟩) by now asimpl.
    now econstructor.
Qed.

Lemma in_ctx_str (Γ Δ : context) n decl (ρ : Δ ≤ Γ) :
in_ctx Δ (ρ n) decl ->
∑ decl', decl = decl'⟨ρ⟩ × in_ctx Γ n decl'.
Proof.
intros Hdecl.
destruct ρ as [ρ wfρ] ; cbn in *.
induction wfρ in n, decl, Hdecl |- *.
- inversion Hdecl.
- cbn in *.
inversion Hdecl ; subst.
edestruct IHwfρ as [? []]; tea ; subst.
eexists ; split ; tea.
now bsimpl.
- destruct n ; cbn in *.
+ inversion Hdecl ; subst ; clear Hdecl.
  eexists ; split.
  2: now constructor.
  now bsimpl.
+ inversion Hdecl ; subst ; clear Hdecl ; cbn in *.
  edestruct IHwfρ as [? []]; tea ; subst.
  eexists ; split.
  2: now econstructor.
  now bsimpl.
Qed.

(** Lemmas for easier rewriting *)

(** Note: should be unnecessary since scons_eta' is in bsimpl now… *)
Lemma upren_subst_rel0 t : t[(tRel 0)]⇑ = t.
Proof. now bsimpl. Qed.

Lemma subst_ren_wk_up {Γ Δ P A n} (ρ : Γ ≤ Δ): P[n..]⟨ρ⟩ = P⟨wk_up A ρ⟩[n⟨ρ⟩..].
Proof. now bsimpl. Qed.

Lemma subst1_ren_wk_up {Γ Δ P A n} (ρ : Γ ≤ Δ) : P[n .: ρ >> tRel] = P⟨wk_up A ρ⟩[n..].
Proof. now bsimpl. Qed.

Lemma subst_ren_wk_up2 {Γ Δ P A B a b} (ρ : Γ ≤ Δ):
  P[a .: b..]⟨ρ⟩ = P⟨wk_up A (wk_up B ρ)⟩[a⟨ρ⟩ .: b⟨ρ⟩..].
Proof. now bsimpl. Qed.

Lemma subst_ren_subst_mixed {Γ Δ P n} (ρ : Γ ≤ Δ): P[n..]⟨ρ⟩ = P[n⟨ρ⟩ .: ρ >> tRel].
Proof. now bsimpl. Qed.

Lemma subst_ren_subst_mixed2 {Γ Δ P a b} (ρ : Γ ≤ Δ): P[a .: b..]⟨ρ⟩ = P[a⟨ρ⟩ .: (b⟨ρ⟩ .: ρ >> tRel)].
Proof. now bsimpl. Qed.


Lemma wk_up_ren_subst {Γ Δ Ξ P A n}  (ρ : Γ ≤ Δ) (ρ' : Δ ≤ Ξ) :
  P[n .: ρ ∘w ρ' >> tRel] = P⟨wk_up A ρ'⟩[n .: ρ >> tRel].
Proof. now bsimpl. Qed.

Lemma shift_subst_scons {B a Γ Δ} (ρ : Δ ≤ Γ) : B⟨↑⟩[a .: ρ >> tRel] = B⟨ρ⟩.
Proof. bsimpl; now rewrite rinstInst'_term. Qed.

Lemma shift_subst1 {B a} : B⟨↑⟩[a..] = B.
Proof. now bsimpl. Qed.

Lemma shift_upRen ρ t : t⟨ρ⟩⟨↑⟩ = t⟨↑⟩⟨upRen_term_term ρ⟩.
Proof. now asimpl. Qed.

Lemma wk_comp_ren_on {Γ Δ Ξ} (H : term) (ρ1 : Γ ≤ Δ) (ρ2 : Δ ≤ Ξ) :
  H⟨ρ2⟩⟨ρ1⟩ = H⟨ρ1 ∘w ρ2⟩.
Proof. now bsimpl. Qed.

Lemma wk_id_ren_on Γ (H : term) : H⟨@wk_id Γ⟩ = H.
Proof. now bsimpl. Qed.

Lemma wk1_ren_on Γ F (H : term) : H⟨@wk1 Γ F⟩ = H⟨↑⟩.
Proof. now bsimpl. Qed.

Lemma wk_up_ren_on Γ Δ (ρ : Γ ≤ Δ) F (H : term) : H⟨wk_up F ρ⟩ = H⟨upRen_term_term ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_up_wk1_ren_on Γ F G (H : term) : H⟨wk_up F (@wk1 Γ G)⟩ = H⟨upRen_term_term ↑⟩.
Proof. now bsimpl. Qed.

Lemma wk_arr {gr A B Γ Δ} (ρ : Δ ≤ Γ) : arr gr A⟨ρ⟩ B⟨ρ⟩ = (arr gr A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_elimSuccHypTy {gp gq P Γ Δ} A (ρ : Δ ≤ Γ) :
  elimSuccHypTy gp gq P⟨wk_up A ρ⟩ = (elimSuccHypTy gp gq P)⟨ρ⟩.
Proof.
  unfold elimSuccHypTy; cbn; f_equal; now bsimpl.
Qed.

Lemma wk_prod {gr A B Γ Δ} (ρ : Δ ≤ Γ) : tProd gr A⟨ρ⟩ B⟨wk_up A ρ⟩ = (tProd gr A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_lam {gr A t Γ Δ} (ρ : Δ ≤ Γ) : tLambda gr A⟨ρ⟩ t⟨wk_up A ρ⟩ = (tLambda gr A t)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_sig {gr A B Γ Δ} (ρ : Δ ≤ Γ) : tSig gr A⟨ρ⟩ B⟨wk_up A ρ⟩ = (tSig gr A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_pair {gr A B a b Γ Δ} (ρ : Δ ≤ Γ) : tPair gr A⟨ρ⟩ B⟨wk_up A ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (tPair gr A B a b)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_fst {gr p Γ Δ} (ρ : Δ ≤ Γ) : tFst gr p⟨ρ⟩ = (tFst gr p)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_snd {gr p Γ Δ} (ρ : Δ ≤ Γ) : tSnd gr p⟨ρ⟩ = (tSnd gr p)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_comp {Γ Δ p q A f g} (ρ : Δ ≤ Γ) : (comp p q A f g)⟨ρ⟩ = comp p q A⟨ρ⟩ f⟨ρ⟩ g⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_Id {A x y Γ Δ} (ρ : Δ ≤ Γ) : tId A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ = (tId A x y)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_refl {A x y p Γ Δ} (ρ : Δ ≤ Γ) : tRefl A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ p⟨ρ⟩ = (tRefl A x y p)⟨ρ⟩.
Proof. now cbn. Qed.


Lemma wk_step_wk1 {A t Γ Δ} (ρ : Δ ≤ Γ) :  t⟨ρ⟩⟨@wk1 Δ A⟩ = t⟨wk_step A ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_up_wk1 {A t Γ Δ} (ρ : Δ ≤ Γ) :  t⟨ρ⟩⟨@wk1 Δ A⟨ρ⟩⟩ = t⟨@wk1 Γ A⟩⟨wk_up A ρ⟩.
Proof. now bsimpl. Qed.


Lemma wk_idElim {A x P hr y e Δ Γ} (ρ : Δ ≤ Γ) :
  tIdElim A⟨ρ⟩ x⟨ρ⟩ P⟨wk_up (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) (wk_up A ρ)⟩ hr⟨ρ⟩ y⟨ρ⟩ e⟨ρ⟩ = (tIdElim A x P hr y e)⟨ρ⟩.
Proof.  now cbn. Qed.

Lemma wk_sigW {gr A B Γ Δ} (ρ : Δ ≤ Γ) : tSigW gr A⟨ρ⟩ B⟨wk_up A ρ⟩ = (tSigW gr A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_pairW {gr A B a b Γ Δ} (ρ : Δ ≤ Γ) : tPairW gr A⟨ρ⟩ B⟨wk_up A ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (tPairW gr A B a b)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma prodRecMotive_subst gr A B C σ :
  (prodRecMotive gr A B C)[up_term_term (up_term_term σ)] =
  prodRecMotive gr A[σ] B[up_term_term σ] C[up_term_term σ].
Proof.
  unfold prodRecMotive, pairWVars. bsimpl. apply ext_term. intros [|n]; cbn.
  all: try (f_equal; apply ext_term; intros [|m]; reflexivity).
  all: unfold funcomp; now rewrite rinstInst'_term.
Qed.

Lemma prodRecMotive_ren gr A B C (ρ : nat -> nat) :
  (prodRecMotive gr A B C)⟨upRen_term_term (upRen_term_term ρ)⟩ =
  prodRecMotive gr A⟨ρ⟩ B⟨upRen_term_term ρ⟩ C⟨upRen_term_term ρ⟩.
Proof. unfold prodRecMotive, pairWVars. bsimpl. reflexivity. Qed.

Lemma prodRecMotive_beta gr A B C a b :
  (prodRecMotive gr A B C)[b .: a..] = C[(tPairW gr A B a b)..].
Proof. unfold prodRecMotive, pairWVars. now bsimpl. Qed.

Lemma wk_prodRecMotive {gr A B C Γ Δ} (ρ : Δ ≤ Γ) :
  (prodRecMotive gr A B C)⟨wk_up B (wk_up A ρ)⟩ =
  prodRecMotive gr A⟨ρ⟩ B⟨wk_up A ρ⟩ C⟨wk_up (tSigW gr A B) ρ⟩.
Proof. unfold prodRecMotive, pairWVars. now bsimpl. Qed.

Lemma wk_list {A Γ Δ} (ρ : Δ ≤ Γ) : tList A⟨ρ⟩ = (tList A)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_nil {A Γ Δ} (ρ : Δ ≤ Γ) : tNil A⟨ρ⟩ = (tNil A)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_cons {A hd tl Γ Δ} (ρ : Δ ≤ Γ) : tCons A⟨ρ⟩ hd⟨ρ⟩ tl⟨ρ⟩ = (tCons A hd tl)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma elimConsHypTy_subst gp gq gr A P σ :
  (elimConsHypTy gp gq gr A P)[σ] = elimConsHypTy gp gq gr A[σ] P[up_term_term σ].
Proof.
  unfold elimConsHypTy, consVars. cbn.
  f_equal. f_equal; [now asimpl|]. f_equal.
  all: asimpl; apply ext_term; intros [|n]; cbn; unfold funcomp.
  all: try reflexivity.
  2: f_equal; rewrite substRen_term; apply ext_term; intros m; unfold funcomp; rewrite renRen_term; reflexivity.
  all: now rewrite rinstInst'_term.
Qed.

Lemma elimConsHypTy_ren gp gq gr A P (ρ : nat -> nat) :
  (elimConsHypTy gp gq gr A P)⟨ρ⟩ = elimConsHypTy gp gq gr A⟨ρ⟩ P⟨upRen_term_term ρ⟩.
Proof.
  rewrite rinstInst'_term, elimConsHypTy_subst, <- !rinstInst'_term.
  f_equal. rewrite rinstInst'_term. apply ext_term; intros [|n]; reflexivity.
Qed.

Lemma wk_elimConsHypTy {gp gq gr A P Γ Δ} (ρ : Δ ≤ Γ) :
  (elimConsHypTy gp gq gr A P)⟨ρ⟩ = elimConsHypTy gp gq gr A⟨ρ⟩ P⟨wk_up (tList A) ρ⟩.
Proof. apply elimConsHypTy_ren. Qed.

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

Lemma wk_listElim {gp gq gr A P hn hc l Γ Δ} (ρ : Δ ≤ Γ) :
  tListElim gp gq gr A⟨ρ⟩ P⟨wk_up (tList A) ρ⟩ hn⟨ρ⟩ hc⟨ρ⟩ l⟨ρ⟩ = (tListElim gp gq gr A P hn hc l)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_prop {Γ Δ} (ρ : Δ ≤ Γ) : tProp = tProp⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_prf {P Γ Δ} (ρ : Δ ≤ Γ) : tPrf P⟨ρ⟩ = (tPrf P)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_pall {A B Γ Δ} (ρ : Δ ≤ Γ) : tPall A⟨ρ⟩ B⟨wk_up A ρ⟩ = (tPall A B)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_plam {A t Γ Δ} (ρ : Δ ≤ Γ) : tPlam A⟨ρ⟩ t⟨wk_up A ρ⟩ = (tPlam A t)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_papp {t a Γ Δ} (ρ : Δ ≤ Γ) : tPapp t⟨ρ⟩ a⟨ρ⟩ = (tPapp t a)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_pabsurd {A e Γ Δ} (ρ : Δ ≤ Γ) : tPAbsurd A⟨ρ⟩ e⟨ρ⟩ = (tPAbsurd A e)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_pFalse {Γ Δ} (ρ : Δ ≤ Γ) : pFalse⟨ρ⟩ = pFalse.
Proof. reflexivity. Qed.

Lemma pFalse_subst σ : pFalse[σ] = pFalse.
Proof. reflexivity. Qed.

(** Stage OB: observational equality. *)

Lemma wk_eq {A a b Γ Δ} (ρ : Δ ≤ Γ) : tEq A⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (tEq A a b)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_eqty {A B Γ Δ} (ρ : Δ ≤ Γ) : tEqTy A⟨ρ⟩ B⟨ρ⟩ = (tEqTy A B)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_eqrefl {A a Γ Δ} (ρ : Δ ≤ Γ) : tEqRefl A⟨ρ⟩ a⟨ρ⟩ = (tEqRefl A a)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_eqtyrefl {A Γ Δ} (ρ : Δ ≤ Γ) : tEqTyRefl A⟨ρ⟩ = (tEqTyRefl A)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_eqtransp {A a P b e d Γ Δ} (ρ : Δ ≤ Γ) :
  tEqTransp A⟨ρ⟩ a⟨ρ⟩ P⟨wk_up A ρ⟩ b⟨ρ⟩ e⟨ρ⟩ d⟨ρ⟩ = (tEqTransp A a P b e d)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_cast {A B e t Γ Δ} (ρ : Δ ≤ Γ) : tCast A⟨ρ⟩ B⟨ρ⟩ e⟨ρ⟩ t⟨ρ⟩ = (tCast A B e t)⟨ρ⟩.
Proof. reflexivity. Qed.

Lemma wk_pTrue {Γ Δ} (ρ : Δ ≤ Γ) : pTrue⟨ρ⟩ = pTrue.
Proof. reflexivity. Qed.

Lemma pTrue_subst σ : pTrue[σ] = pTrue.
Proof. reflexivity. Qed.

Lemma pImp_ren P Q ρ : (pImp P Q)⟨ρ⟩ = pImp P⟨ρ⟩ Q⟨ρ⟩.
Proof. unfold pImp; now asimpl. Qed.

Lemma pImp_subst P Q σ : (pImp P Q)[σ] = pImp P[σ] Q[σ].
Proof. unfold pImp; now asimpl. Qed.

Lemma pAnd_ren P Q ρ : (pAnd P Q)⟨ρ⟩ = pAnd P⟨ρ⟩ Q⟨ρ⟩.
Proof. unfold pAnd, pImp; now asimpl. Qed.

Lemma pAnd_subst P Q σ : (pAnd P Q)[σ] = pAnd P[σ] Q[σ].
Proof. unfold pAnd, pImp; now asimpl. Qed.

Lemma pIff_ren P Q ρ : (pIff P Q)⟨ρ⟩ = pIff P⟨ρ⟩ Q⟨ρ⟩.
Proof. unfold pIff; now rewrite pAnd_ren, !pImp_ren. Qed.

Lemma pIff_subst P Q σ : (pIff P Q)[σ] = pIff P[σ] Q[σ].
Proof. unfold pIff; now rewrite pAnd_subst, !pImp_subst. Qed.

Lemma pFst_ren P Q e ρ : (pFst P Q e)⟨ρ⟩ = pFst P⟨ρ⟩ Q⟨ρ⟩ e⟨ρ⟩.
Proof. unfold pFst; now asimpl. Qed.

Lemma pFst_subst P Q e σ : (pFst P Q e)[σ] = pFst P[σ] Q[σ] e[σ].
Proof. unfold pFst; now asimpl. Qed.

Lemma pSnd_ren P Q e ρ : (pSnd P Q e)⟨ρ⟩ = pSnd P⟨ρ⟩ Q⟨ρ⟩ e⟨ρ⟩.
Proof. unfold pSnd; now asimpl. Qed.

Lemma pSnd_subst P Q e σ : (pSnd P Q e)[σ] = pSnd P[σ] Q[σ] e[σ].
Proof. unfold pSnd; now asimpl. Qed.

Lemma wk_to_ren_inj : forall Γ Δ (ρ1 ρ2 : Γ ≤ Δ), wk_to_ren ρ1 =1 wk_to_ren ρ2 -> ρ1 = ρ2.
Proof.
intros * Heq; apply wk_well_wk_wk_eq.
destruct ρ1 as [ρ1 wρ1], ρ2 as [ρ2 wρ2]; cbn in *.
revert Γ Δ wρ1 ρ2 wρ2 Heq.
induction ρ1; intros Γ Δ wρ1 ρ2 wρ2 Heq; cbn in *.
+ destruct ρ2; cbn in *; first [reflexivity|exfalso].
  - specialize (Heq 0); discriminate Heq.
  - depelim wρ1; depelim wρ2.
+ destruct ρ2; cbn in *; first [apply f_equal|exfalso].
  - specialize (Heq 0); discriminate Heq.
  - depelim wρ1; depelim wρ2.
    eapply IHρ1; tea.
    intros n; specialize (Heq n).
    now injection Heq.
  - specialize (Heq 0); discriminate Heq.
+ destruct ρ2; cbn in *; first [apply f_equal|exfalso].
  - depelim wρ1; depelim wρ2.
  - specialize (Heq 0); discriminate Heq.
  - depelim wρ1; depelim wρ2.
    eapply IHρ1; tea.
    intros n; specialize (Heq (S n)); cbn in Heq.
    now injection Heq.
Qed.

Lemma wk_comp_lunit {Γ Δ} (ρ : Δ ≤ Γ) : wk_id ∘w ρ = ρ.
Proof.
apply wk_to_ren_inj; now bsimpl.
Qed.

Lemma wk_comp_runit {Γ Δ} (ρ : Δ ≤ Γ) : ρ ∘w wk_id = ρ.
Proof.
apply wk_to_ren_inj; now bsimpl.
Qed.

Lemma wk_comp_assoc {Γ Δ Ξ ζ} (ρ : Δ ≤ Γ) (ρ' : Ξ ≤ Δ) (ρ'' : ζ ≤ Ξ) :
  (ρ'' ∘w ρ') ∘w ρ = ρ'' ∘w (ρ' ∘w ρ).
Proof.
apply wk_to_ren_inj; now bsimpl.
Qed.

Lemma wk1_irr {Γ Γ' A A' t} : t⟨@wk1 Γ A⟩ = t⟨@wk1 Γ' A'⟩.
Proof. intros; now rewrite 2!wk1_ren_on. Qed.

Lemma var0_wk1_id {Γ A t} : t[tRel 0 .: @wk1 Γ A >> tRel] = t.
Proof. now bsimpl. Qed.

Lemma eq_subst_scons {Γ} a B : B[a..] = B[a⟨@wk_id Γ⟩ .: @wk_id Γ >> tRel].
Proof. now bsimpl. Qed.

Lemma wk1_subst A Γ F σ : (A ⟨@wk1 Γ F⟩)[σ] = A[↑ >> σ].
Proof. asimpl; now rewrite wk1_ren. Qed.

Lemma ren_subst  {Γ Δ} A (ρ : Γ ≤ Δ) σ : A⟨ρ⟩[σ] = A[ ρ >> σ].
Proof. now asimpl. Qed.

Lemma liftSubstComm Γ F G t σ : G[t]⇑[σ] = G[t[σ] .: @wk1 Γ F >> σ].
Proof. now bsimpl. Qed.