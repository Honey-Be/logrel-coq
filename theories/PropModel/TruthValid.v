(** * Stage J7: the truth model, part 4: validity

    Semantic judgments over pairs of related environments.  The validity of a type is
    deep along [Π] and [Σ]: it includes the validity of the domain and of the family, since
    the application and projection rules do not have them as premises. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping.
From LogRel.PropModel Require Import TruthModel TruthPER TruthSk.
Import DeclarativeTypingData.

Definition RT (k : sk) (A : term) (σ : nat -> term) (ξ : nat -> D) : Sem (kT k) := as_ (kT k) (ev A σ ξ).

Definition RD (k : sk) (A : term) σ ξ (t : term) (d : D) (u : term) (e : D) : Prop :=
  RT k A σ ξ t (as_ k d) u (as_ k e).

Fixpoint EnvR (Γ : context) (σ : nat -> term) (ξ : nat -> D) (σ' : nat -> term) (ξ' : nat -> D) : Prop :=
  match Γ with
  | nil => True
  | cons A Γ => EnvR Γ (↑ >> σ) (↑ >> ξ) (↑ >> σ') (↑ >> ξ') /\
      projT1 (ξ 0) = esk A /\ projT1 (ξ' 0) = esk A /\
      RD (esk A) A (↑ >> σ) (↑ >> ξ) (σ 0) (ξ 0) (σ' 0) (ξ' 0)
  end.

Definition ER Γ σ ξ σ' ξ' : Prop := GoodEnv ξ /\ GoodEnv ξ' /\ EnvR Γ σ ξ σ' ξ'.

Definition TyRR {k} (R R' : Sem (kT k)) : Prop := PERok R /\ PERok R' /\ SE (kT k) R R'.

Definition TyR k A σ ξ σ' ξ' : Prop := TyRR (RT k A σ ξ) (RT k A σ' ξ').

Definition TyV Γ A : Prop := forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> TyR (esk A) A σ ξ σ' ξ'.

Fixpoint DTy (Γ : context) (X : term) : Prop :=
  TyV Γ X /\ match X with
  | tProd _ A B | tSig _ A B => DTy Γ A /\ DTy (Γ,,A) B
  | _ => True
  end.

Definition DeepPart (Γ : context) (X : term) : Prop :=
  match X with
  | tProd _ A B | tSig _ A B => DTy Γ A /\ DTy (Γ,,A) B
  | _ => True
  end.

Lemma DTy_unfold Γ X : DTy Γ X <-> TyV Γ X /\ DeepPart Γ X.
Proof. destruct X; reflexivity. Qed.

Fixpoint VCtx (Γ : context) : Prop :=
  match Γ with
  | nil => True
  | cons A Γ => VCtx Γ /\ DTy Γ A
  end.

Definition VTy Γ A : Prop := VCtx Γ /\ DTy Γ A.

Definition VTyEq Γ A B : Prop := VTy Γ A /\ VTy Γ B /\ esk A = esk B /\
  forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> SE (kT (esk A)) (RT (esk A) A σ ξ) (RT (esk A) B σ' ξ').

Definition TmR Γ A t u : Prop :=
  forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> RD (esk A) A σ ξ t[σ] (ev t σ ξ) u[σ'] (ev u σ' ξ').

Definition VTmEq Γ A t u : Prop := VTy Γ A /\ DeepPart Γ t /\ DeepPart Γ u /\ TmR Γ A t u.

(** ** Environments *)

Lemma ER_tail Γ A σ ξ σ' ξ' : ER (Γ,,A) σ ξ σ' ξ' -> ER Γ (↑ >> σ) (↑ >> ξ) (↑ >> σ') (↑ >> ξ').
Proof. intros (hg&hg'&H&_); split; [now apply good_shift|split; [now apply good_shift|exact H]]. Qed.

Lemma ER_head Γ A σ ξ σ' ξ' : ER (Γ,,A) σ ξ σ' ξ' ->
  projT1 (ξ 0) = esk A /\ projT1 (ξ' 0) = esk A /\
  RD (esk A) A (↑ >> σ) (↑ >> ξ) (σ 0) (ξ 0) (σ' 0) (ξ' 0).
Proof. intros (_&_&_&H); exact H. Qed.

Lemma ER_cons Γ A σ ξ σ' ξ' a d a' d' : ER Γ σ ξ σ' ξ' -> DE d d -> DE d' d' ->
  projT1 d = esk A -> projT1 d' = esk A -> RD (esk A) A σ ξ a d a' d' ->
  ER (Γ,,A) (a .: σ) (d .: ξ) (a' .: σ') (d' .: ξ').
Proof.
  intros (hg&hg'&H) hd hd' e e' r; split; [now apply good_scons|split; [now apply good_scons|]].
  split; [exact H|split; [exact e|split; [exact e'|exact r]]].
Qed.

Lemma ER_good Γ σ ξ σ' ξ' : ER Γ σ ξ σ' ξ' -> GoodEnv ξ /\ GoodEnv ξ'.
Proof. intros (h&h'&_); now split. Qed.

Lemma EnvR_sk Γ σ ξ σ' ξ' : EnvR Γ σ ξ σ' ξ' -> SkEnv Γ ξ /\ SkEnv Γ ξ'.
Proof.
  induction Γ as [|A Γ IH] in σ, ξ, σ', ξ' |- *; cbn.
  - intros _; split; apply sk_nil.
  - intros (H&e&e'&_); destruct (IH _ _ _ _ H) as [h h']; split; intros n T i; inversion i; subst.
    + now rewrite esk_ren.
    + rewrite esk_ren; match goal with hi : in_ctx Γ _ _ |- _ => exact (h _ _ hi) end.
    + now rewrite esk_ren.
    + rewrite esk_ren; match goal with hi : in_ctx Γ _ _ |- _ => exact (h' _ _ hi) end.
Qed.

Lemma ER_sk Γ σ ξ σ' ξ' : ER Γ σ ξ σ' ξ' -> SkEnv Γ ξ /\ SkEnv Γ ξ'.
Proof. intros (_&_&H); now apply EnvR_sk in H. Qed.

Lemma RT_ext k A σ ξ σ2 ξ2 : GoodEnv ξ -> (forall x, σ x = σ2 x) -> (forall x, DE (ξ x) (ξ2 x)) ->
  SE (kT k) (RT k A σ ξ) (RT k A σ2 ξ2).
Proof. intros hg h h'; apply DE_as, ev_ext; assumption. Qed.

Lemma good_ext ξ ξ2 : GoodEnv ξ -> (forall x, DE (ξ x) (ξ2 x)) -> GoodEnv ξ2.
Proof. intros hg h x; eapply DE_trans; [apply DE_sym, h|apply h]. Qed.

Lemma EnvR_ext Γ σ ξ σ' ξ' σ2 ξ2 σ2' ξ2' : GoodEnv ξ -> GoodEnv ξ' ->
  (forall x, σ x = σ2 x) -> (forall x, DE (ξ x) (ξ2 x)) ->
  (forall x, σ' x = σ2' x) -> (forall x, DE (ξ' x) (ξ2' x)) ->
  EnvR Γ σ ξ σ' ξ' -> EnvR Γ σ2 ξ2 σ2' ξ2'.
Proof.
  induction Γ as [|A Γ IH] in σ, ξ, σ', ξ', σ2, ξ2, σ2', ξ2' |- *; cbn; [easy|].
  intros hg hg' hs hx hs' hx' (H&e&e'&r).
  split; [eapply IH; [..|exact H]; try (intros x; apply hs); try (intros x; apply hx);
    try (intros x; apply hs'); try (intros x; apply hx'); now apply good_shift|].
  split; [rewrite <- e; symmetry; apply (hx 0)|split; [rewrite <- e'; symmetry; apply (hx' 0)|]].
  unfold RD in *; rewrite <- (hs 0), <- (hs' 0).
  eapply (SE_rel _ _ _ _ _ _ _ _ (RT_ext _ A _ _ _ _ (good_shift _ hg) (fun x => hs (S x)) (fun x => hx (S x))));
    [apply DE_as, hx|apply DE_as, hx'|exact r].
Qed.

Lemma ER_ext Γ σ ξ σ' ξ' σ2 ξ2 σ2' ξ2' :
  (forall x, σ x = σ2 x) -> (forall x, DE (ξ x) (ξ2 x)) ->
  (forall x, σ' x = σ2' x) -> (forall x, DE (ξ' x) (ξ2' x)) ->
  ER Γ σ ξ σ' ξ' -> ER Γ σ2 ξ2 σ2' ξ2'.
Proof.
  intros hs hx hs' hx' (hg&hg'&H); split; [exact (good_ext _ _ hg hx)|split; [exact (good_ext _ _ hg' hx')|]].
  exact (EnvR_ext _ _ _ _ _ _ _ _ _ hg hg' hs hx hs' hx' H).
Qed.

(** ** Relations of a type *)

Lemma TyR_l k A σ ξ σ' ξ' : TyR k A σ ξ σ' ξ' -> PERok (RT k A σ ξ).
Proof. intros (h&_&_); exact h. Qed.
Lemma TyR_r k A σ ξ σ' ξ' : TyR k A σ ξ σ' ξ' -> PERok (RT k A σ' ξ').
Proof. intros (_&h&_); exact h. Qed.
Lemma TyR_se k A σ ξ σ' ξ' : TyR k A σ ξ σ' ξ' -> SE (kT k) (RT k A σ ξ) (RT k A σ' ξ').
Proof. intros (_&_&h); exact h. Qed.

Lemma RD_rel k A σ ξ B σ' ξ' t d u e : SE (kT k) (RT k A σ ξ) (RT k B σ' ξ') -> DE d d -> DE e e ->
  RD k A σ ξ t d u e -> RD k B σ' ξ' t d u e.
Proof. intros H hd he r; unfold RD in *; eapply (SE_rel _ _ _ _ _ _ _ _ H); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.

Lemma RD_rel_inv k A σ ξ B σ' ξ' t d u e : SE (kT k) (RT k A σ ξ) (RT k B σ' ξ') -> DE d d -> DE e e ->
  RD k B σ' ξ' t d u e -> RD k A σ ξ t d u e.
Proof. intros H hd he r; unfold RD in *; eapply (SE_rel_inv _ _ _ _ _ _ _ _ H); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.

Lemma RD_DE k A σ ξ t d d' u e e' : PERok (RT k A σ ξ) -> DE d d' -> DE e e' ->
  RD k A σ ξ t d u e -> RD k A σ ξ t d' u e'.
Proof.
  intros HP hd he r; unfold RD in *; eapply (SE_rel _ _ _ _ _ _ _ _ (per_se _ HP)); [apply DE_as, hd|apply DE_as, he|exact r].
Qed.

Section RDper.
  Context {k A σ ξ} (HP : PERok (RT k A σ ξ)).

  Lemma RD_sym t d u e : DE d d -> DE e e -> RD k A σ ξ t d u e -> RD k A σ ξ u e t d.
  Proof. intros hd he r; apply (per_sym _ HP); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.

  Lemma RD_trans t d u e v f : DE d d -> DE e e -> DE f f ->
    RD k A σ ξ t d u e -> RD k A σ ξ u e v f -> RD k A σ ξ t d v f.
  Proof. intros hd he hf r r'; eapply (per_trans _ HP); [apply DE_as, hd|apply DE_as, he|apply DE_as, hf|exact r|exact r']. Qed.

  Lemma RD_rd_l t t' d u e : DE d d -> DE e e -> rd t' t -> RD k A σ ξ t d u e -> RD k A σ ξ t' d u e.
  Proof. intros hd he h r; eapply (per_rd_l _ HP); [apply DE_as, hd|apply DE_as, he|exact h|exact r]. Qed.

  Lemma RD_rd_r t d u u' e : DE d d -> DE e e -> rd u' u -> RD k A σ ξ t d u e -> RD k A σ ξ t d u' e.
  Proof. intros hd he h r; eapply (per_rd_r _ HP); [apply DE_as, hd|apply DE_as, he|exact h|exact r]. Qed.

  Lemma RD_l t d u e : DE d d -> DE e e -> RD k A σ ξ t d u e -> RD k A σ ξ t d t d.
  Proof. intros hd he r; eapply (per_l _ HP); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.

  Lemma RD_r t d u e : DE d d -> DE e e -> RD k A σ ξ t d u e -> RD k A σ ξ u e u e.
  Proof. intros hd he r; eapply (per_r _ HP); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.
End RDper.

(** ** Symmetry and transitivity of related environments *)

Lemma DTy_TyV Γ X : DTy Γ X -> TyV Γ X.
Proof. intros H; apply DTy_unfold in H; apply H. Qed.

Lemma DTy_deep Γ X : DTy Γ X -> DeepPart Γ X.
Proof. intros H; apply DTy_unfold in H; apply H. Qed.

Lemma ER_sym_trans Γ : VCtx Γ ->
  (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> ER Γ σ' ξ' σ ξ) /\
  (forall σ ξ σ' ξ' σ'' ξ'', ER Γ σ ξ σ' ξ' -> ER Γ σ' ξ' σ'' ξ'' -> ER Γ σ ξ σ'' ξ'').
Proof.
  induction Γ as [|A Γ IH]; cbn.
  - intros _; split; [intros ???? (h&h'&_); exact (conj h' (conj h I))|intros ?????? (h&_&_) (_&h'&_); exact (conj h (conj h' I))].
  - intros [VΓ VA]; destruct (IH VΓ) as [Hs Ht]; apply DTy_TyV in VA; split.
    + intros σ ξ σ' ξ' HE.
      pose proof (ER_tail _ _ _ _ _ _ HE) as HT; destruct (ER_head _ _ _ _ _ _ HE) as (e&e'&r).
      destruct HE as (hg&hg'&_).
      destruct (VA _ _ _ _ HT) as (P1&P2&S).
      split; [exact hg'|split; [exact hg|]].
      split; [apply Hs, HT|split; [exact e'|split; [exact e|]]].
      eapply RD_rel; [exact S|apply hg'|apply hg|].
      apply (RD_sym P1); [apply hg|apply hg'|exact r].
    + intros σ ξ σ' ξ' σ'' ξ'' HE HE'.
      pose proof (ER_tail _ _ _ _ _ _ HE) as HT; destruct (ER_head _ _ _ _ _ _ HE) as (e&e'&r).
      pose proof (ER_tail _ _ _ _ _ _ HE') as HT'; destruct (ER_head _ _ _ _ _ _ HE') as (_&e''&r').
      destruct HE as (hg&hg'&_); destruct HE' as (_&hg''&_).
      destruct (VA _ _ _ _ HT) as (P1&P2&S).
      split; [exact hg|split; [exact hg''|]].
      split; [eapply Ht; [exact HT|exact HT']|split; [exact e|split; [exact e''|]]].
      eapply (RD_trans P1); [apply hg|apply hg'|apply hg''|exact r|].
      eapply RD_rel_inv; [exact S|apply hg'|apply hg''|exact r'].
Qed.

Lemma ER_sym Γ σ ξ σ' ξ' : VCtx Γ -> ER Γ σ ξ σ' ξ' -> ER Γ σ' ξ' σ ξ.
Proof. intros V; apply (ER_sym_trans Γ V). Qed.

Lemma ER_trans Γ σ ξ σ' ξ' σ'' ξ'' : VCtx Γ -> ER Γ σ ξ σ' ξ' -> ER Γ σ' ξ' σ'' ξ'' -> ER Γ σ ξ σ'' ξ''.
Proof. intros V; apply (ER_sym_trans Γ V). Qed.

Lemma ER_refl_l Γ σ ξ σ' ξ' : VCtx Γ -> ER Γ σ ξ σ' ξ' -> ER Γ σ ξ σ ξ.
Proof. intros V H; eapply ER_trans; [exact V|exact H|now apply ER_sym]. Qed.

Lemma ER_refl_r Γ σ ξ σ' ξ' : VCtx Γ -> ER Γ σ ξ σ' ξ' -> ER Γ σ' ξ' σ' ξ'.
Proof. intros V H; eapply ER_trans; [exact V|now apply ER_sym|exact H]. Qed.

(** ** Substitutions *)

Lemma TyRR_SE {k} (R1 R1' R2 R2' : Sem (kT k)) :
  SE (kT k) R1 R2 -> SE (kT k) R1' R2' -> TyRR R1 R1' -> TyRR R2 R2'.
Proof.
  intros h h' (p&p'&e); split; [exact (PERok_SE _ _ _ h p)|split; [exact (PERok_SE _ _ _ h' p')|]].
  eapply SE_trans; [apply SE_sym, h|]; eapply SE_trans; [exact e|exact h'].
Qed.

Lemma RT_subst k X τ σ ξ : sk_free τ -> GoodEnv ξ ->
  SE (kT k) (RT k (subst_term τ X) σ ξ) (RT k X (fun x => (τ x)[σ]) (fun x => ev (τ x) σ ξ)).
Proof. intros h hg; apply DE_as, ev_subst; assumption. Qed.

Lemma RT_ren k X (ρ : nat -> nat) σ ξ : GoodEnv ξ ->
  SE (kT k) (RT k (ren_term ρ X) σ ξ) (RT k X (ρ >> σ) (ρ >> ξ)).
Proof. intros hg; apply DE_as, ev_ren, hg. Qed.

Lemma RT_DE k X σ ξ σ2 ξ2 : (forall x, σ x = σ2 x) -> (forall x, DE (ξ x) (ξ2 x)) ->
  SE (kT k) (RT k X σ ξ) (RT k X σ2 ξ2).
Proof. intros h h'; apply DE_as, ev_ext; assumption. Qed.

(** ** Renamings *)

Definition RenV Γ (ρ : nat -> nat) Δ : Prop :=
  forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> ER Δ (ρ >> σ) (ρ >> ξ) (ρ >> σ') (ρ >> ξ').

Lemma TyV_ren Γ Δ ρ X : RenV Γ ρ Δ -> TyV Δ X -> TyV Γ (ren_term ρ X).
Proof.
  intros H V σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  unfold TyR; rewrite esk_ren.
  eapply TyRR_SE; [apply SE_sym, RT_ren; assumption|apply SE_sym, RT_ren; assumption|].
  exact (V _ _ _ _ (H _ _ _ _ HE)).
Qed.

Lemma RenV_up Γ Δ ρ A : RenV Γ ρ Δ -> RenV (Γ,, ren_term ρ A) (upRen_term_term ρ) (Δ,, A).
Proof.
  intros H σ ξ σ' ξ' HE.
  pose proof (ER_tail _ _ _ _ _ _ HE) as HT; destruct (ER_head _ _ _ _ _ _ HE) as (e&e'&r).
  destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  destruct (H _ _ _ _ HT) as (g&g'&HT2).
  rewrite esk_ren in e, e', r.
  split; [intros [|x]; [exact (hg 0)|exact (g x)]|split; [intros [|x]; [exact (hg' 0)|exact (g' x)]|]].
  split; [exact HT2|split; [exact e|split; [exact e'|]]].
  exact (RD_rel _ _ _ _ _ _ _ _ _ _ _ (RT_ren _ A ρ (↑ >> σ) (↑ >> ξ) (good_shift _ hg)) (hg 0) (hg' 0) r).
Qed.

Lemma RenV_wk Γ A : RenV (Γ,, A) ↑ Γ.
Proof. intros σ ξ σ' ξ' H; exact (ER_tail _ _ _ _ _ _ H). Qed.

Lemma DTy_ren X : forall Γ Δ ρ, RenV Γ ρ Δ -> DTy Δ X -> DTy Γ (ren_term ρ X).
Proof.
  induction X; intros Γ Δ ρ hρ H; apply DTy_unfold; apply DTy_unfold in H; destruct H as [HV HD];
    (split; [exact (TyV_ren _ _ _ _ hρ HV)|]); cbn [ren_term DeepPart] in *; try exact I.
  - destruct HD as [h1 h2]; split; [exact (IHX1 _ _ _ hρ h1)|exact (IHX2 _ _ _ (RenV_up _ _ _ _ hρ) h2)].
  - destruct HD as [h1 h2]; split; [exact (IHX1 _ _ _ hρ h1)|exact (IHX2 _ _ _ (RenV_up _ _ _ _ hρ) h2)].
Qed.

Lemma DeepPart_ren Γ Δ ρ X : RenV Γ ρ Δ -> DeepPart Δ X -> DeepPart Γ (ren_term ρ X).
Proof.
  intros hρ H; destruct X; cbn [ren_term DeepPart] in *; try exact I.
  - destruct H as [h1 h2]; split; [exact (DTy_ren _ _ _ _ hρ h1)|exact (DTy_ren _ _ _ _ (RenV_up _ _ _ _ hρ) h2)].
  - destruct H as [h1 h2]; split; [exact (DTy_ren _ _ _ _ hρ h1)|exact (DTy_ren _ _ _ _ (RenV_up _ _ _ _ hρ) h2)].
Qed.

Lemma DTy_wk Γ A X : DTy Γ X -> DTy (Γ,, A) X⟨↑⟩.
Proof. intros H; exact (DTy_ren _ _ _ _ (RenV_wk Γ A) H). Qed.

Lemma DeepPart_wk Γ A X : DeepPart Γ X -> DeepPart (Γ,, A) X⟨↑⟩.
Proof. intros H; exact (DeepPart_ren _ _ _ _ (RenV_wk Γ A) H). Qed.

(** A substitution [τ] from [Δ] to [Γ], in the model. *)
Definition SubV Γ (τ : nat -> term) Δ : Prop := sk_free τ /\ (forall x, DeepPart Γ (τ x)) /\
  forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' ->
    ER Δ (fun x => (τ x)[σ]) (fun x => ev (τ x) σ ξ) (fun x => (τ x)[σ']) (fun x => ev (τ x) σ' ξ').

Lemma TyV_subst Γ Δ τ X : SubV Γ τ Δ -> TyV Δ X -> TyV Γ (subst_term τ X).
Proof.
  intros (hk&_&H) V σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  unfold TyR; rewrite esk_subst by exact hk.
  eapply TyRR_SE; [apply SE_sym, RT_subst; assumption|apply SE_sym, RT_subst; assumption|].
  exact (V _ _ _ _ (H _ _ _ _ HE)).
Qed.

Lemma SubV_up Γ Δ τ A : SubV Γ τ Δ -> SubV (Γ,, subst_term τ A) (up_term_term τ) (Δ,, A).
Proof.
  intros (hk&hD&H); split; [now apply sk_free_up|split].
  { intros [|x]; [exact I|cbn; apply DeepPart_wk, hD]. }
  intros σ ξ σ' ξ' HE.
  pose proof (ER_tail _ _ _ _ _ _ HE) as HT; destruct (ER_head _ _ _ _ _ _ HE) as (e&e'&r).
  destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  pose proof (H _ _ _ _ HT) as HT2.
  rewrite esk_subst in e, e', r by exact hk.
  assert (hs : forall (σ0 : nat -> term) x, (τ x)[↑ >> σ0] = (up_term_term τ (S x))[σ0]).
  { intros σ0 x; cbn; symmetry; now apply ren_subst_ext. }
  assert (hx : forall σ0 ξ0, GoodEnv ξ0 -> forall x,
    DE (ev (τ x) (↑ >> σ0) (↑ >> ξ0)) (ev (up_term_term τ (S x)) σ0 ξ0)).
  { intros σ0 ξ0 g x; cbn; apply DE_sym, ev_ren, g. }
  assert (HT3 : ER Δ (↑ >> (fun x => (up_term_term τ x)[σ])) (↑ >> (fun x => ev (up_term_term τ x) σ ξ))
    (↑ >> (fun x => (up_term_term τ x)[σ'])) (↑ >> (fun x => ev (up_term_term τ x) σ' ξ'))).
  { refine (ER_ext _ _ _ _ _ _ _ _ _ _ _ _ _ HT2); intros x; [apply hs|apply hx, hg|apply hs|apply hx, hg']. }
  destruct HT3 as (g3&g3'&HT3).
  split; [intros [|x]; [apply hg|apply g3]|split; [intros [|x]; [apply hg'|apply g3']|]].
  split; [exact HT3|split; [exact e|split; [exact e'|]]].
  eapply RD_rel; [|apply hg|apply hg'|exact r].
  eapply SE_trans; [apply RT_subst; [exact hk|now apply good_shift]|].
  apply RT_DE; intros x; [apply hs|apply hx, hg].
Qed.

Lemma SubV_id Γ : SubV Γ tRel Γ.
Proof. split; [exact sk_free_ids|split; [intros x; exact I|intros σ ξ σ' ξ' H; exact H]]. Qed.

Lemma SubV_cons Γ Δ τ B b : SubV Γ τ Δ -> esk b = kN -> DeepPart Γ b ->
  (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' ->
     projT1 (ev b σ ξ) = esk B /\ projT1 (ev b σ' ξ') = esk B /\
     RD (esk B) (subst_term τ B) σ ξ b[σ] (ev b σ ξ) b[σ'] (ev b σ' ξ')) ->
  SubV Γ (b .: τ) (Δ,, B).
Proof.
  intros (hk&hD&H) eb hb Hb; split; [now apply sk_free_scons|split; [intros [|x]; [exact hb|apply hD]|]].
  intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  destruct (Hb _ _ _ _ HE) as (e&e'&r).
  destruct (H _ _ _ _ HE) as (g&g'&HT).
  split; [intros [|x]; [now apply ev_proper|apply g]|split; [intros [|x]; [now apply ev_proper|apply g']|]].
  split; [exact HT|split; [exact e|split; [exact e'|]]].
  eapply RD_rel; [apply RT_subst; assumption|now apply ev_proper|now apply ev_proper|exact r].
Qed.

Lemma SubV_single Γ B b : esk b = kN -> DeepPart Γ b ->
  (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' ->
     projT1 (ev b σ ξ) = esk B /\ projT1 (ev b σ' ξ') = esk B /\
     RD (esk B) B σ ξ b[σ] (ev b σ ξ) b[σ'] (ev b σ' ξ')) ->
  SubV Γ (b..) (Γ,, B).
Proof.
  intros eb hb Hb; apply SubV_cons; [apply SubV_id|exact eb|exact hb|].
  intros σ ξ σ' ξ' HE; rewrite instId'_term; now apply Hb.
Qed.

(** ** Deep validity under substitution *)

Lemma DTy_subst X : forall Γ Δ τ, SubV Γ τ Δ -> DTy Δ X -> DTy Γ (subst_term τ X).
Proof.
  induction X; intros Γ Δ τ hτ H; apply DTy_unfold; apply DTy_unfold in H; destruct H as [HV HD];
    (split; [exact (TyV_subst _ _ _ _ hτ HV)|]); cbn [subst_term DeepPart] in *; try exact I.
  - apply hτ.
  - destruct HD as [h1 h2]; split; [exact (IHX1 _ _ _ hτ h1)|exact (IHX2 _ _ _ (SubV_up _ _ _ _ hτ) h2)].
  - destruct HD as [h1 h2]; split; [exact (IHX1 _ _ _ hτ h1)|exact (IHX2 _ _ _ (SubV_up _ _ _ _ hτ) h2)].
Qed.

Lemma DeepPart_subst Γ Δ τ X : SubV Γ τ Δ -> DeepPart Δ X -> DeepPart Γ (subst_term τ X).
Proof.
  intros hτ H; destruct X; cbn [subst_term DeepPart] in *; try exact I.
  - apply hτ.
  - destruct H as [h1 h2]; split; [exact (DTy_subst _ _ _ _ hτ h1)|exact (DTy_subst _ _ _ _ (SubV_up _ _ _ _ hτ) h2)].
  - destruct H as [h1 h2]; split; [exact (DTy_subst _ _ _ _ hτ h1)|exact (DTy_subst _ _ _ _ (SubV_up _ _ _ _ hτ) h2)].
Qed.

Lemma DTy_mono Γ Δ X : (forall σ ξ σ' ξ', ER Δ σ ξ σ' ξ' -> ER Γ σ ξ σ' ξ') -> DTy Γ X -> DTy Δ X.
Proof.
  intros H h; rewrite <- (instId'_term X); refine (DTy_subst _ _ _ _ _ h).
  split; [exact sk_free_ids|split; [intros x; exact I|exact H]].
Qed.

Lemma VCtx_lookup Γ n d : VCtx Γ -> in_ctx Γ n d -> DTy Γ d.
Proof.
  intros V i; induction i; cbn in V.
  - apply DTy_wk, V.
  - change (DTy (Γ,, d') d⟨↑⟩); apply DTy_wk, IHi, V.
Qed.

Lemma ER_var Γ n d : in_ctx Γ n d -> forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' ->
  RD (esk d) d σ ξ (σ n) (ξ n) (σ' n) (ξ' n).
Proof.
  intros i; induction i; intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  - destruct (ER_head _ _ _ _ _ _ HE) as (_&_&r).
    change (RD (esk (ren_term ↑ d)) (ren_term ↑ d) σ ξ (σ 0) (ξ 0) (σ' 0) (ξ' 0)); rewrite esk_ren.
    eapply RD_rel_inv; [apply RT_ren, hg|apply hg|apply hg'|exact r].
  - rewrite esk_ren; eapply RD_rel_inv; [apply RT_ren, hg|apply hg|apply hg'|].
    exact (IHi _ _ _ _ (ER_tail _ _ _ _ _ _ HE)).
Qed.

(** Context conversion. *)
Lemma ER_conv Γ A A' : VCtx Γ -> esk A = esk A' ->
  (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> SE (kT (esk A)) (RT (esk A) A σ ξ) (RT (esk A) A' σ' ξ')) ->
  forall σ ξ σ' ξ', ER (Γ,, A') σ ξ σ' ξ' -> ER (Γ,, A) σ ξ σ' ξ'.
Proof.
  intros V e H σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  pose proof (ER_tail _ _ _ _ _ _ HE) as HT; destruct (ER_head _ _ _ _ _ _ HE) as (e1&e2&r).
  split; [exact hg|split; [exact hg'|]].
  split; [exact (proj2 (proj2 HT))|split; [congruence|split; [congruence|]]].
  rewrite <- e in r; eapply RD_rel_inv; [|apply hg|apply hg'|exact r].
  apply H, (ER_refl_l _ _ _ _ _ V HT).
Qed.

(** ** Transport of related terms *)

Lemma DE_r d d' : DE d d' -> DE d' d'.
Proof. intros h; exact (DE_l _ _ (DE_sym _ _ h)). Qed.

Lemma RD_tr k A σ ξ B σ' ξ' t d d' u e e' : SE (kT k) (RT k A σ ξ) (RT k B σ' ξ') ->
  DE d d' -> DE e e' -> RD k A σ ξ t d u e -> RD k B σ' ξ' t d' u e'.
Proof. intros H hd he r; unfold RD in *; eapply (SE_rel _ _ _ _ _ _ _ _ H); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.

Lemma RD_tr_inv k A σ ξ B σ' ξ' t d d' u e e' : SE (kT k) (RT k A σ ξ) (RT k B σ' ξ') ->
  DE d d' -> DE e e' -> RD k B σ' ξ' t d' u e' -> RD k A σ ξ t d u e.
Proof. intros H hd he r; unfold RD in *; eapply (SE_rel_inv _ _ _ _ _ _ _ _ H); [apply DE_as, hd|apply DE_as, he|exact r]. Qed.

(** Weak-head expansion on the left, with information that is equal. *)
Lemma RD_exp_l k A σ ξ t t' d d' u e : PERok (RT k A σ ξ) -> DE d d -> DE e e -> rd t' t -> DE d d' ->
  RD k A σ ξ t d u e -> RD k A σ ξ t' d' u e.
Proof.
  intros HP hd he h hdd r; eapply (RD_rd_l HP); [exact (DE_r _ _ hdd)|exact he|exact h|].
  eapply RD_tr; [apply (per_se _ HP)|exact hdd|exact he|exact r].
Qed.

Lemma RD_exp_r k A σ ξ t d u u' e e' : PERok (RT k A σ ξ) -> DE d d -> DE e e -> rd u' u -> DE e e' ->
  RD k A σ ξ t d u e -> RD k A σ ξ t d u' e'.
Proof.
  intros HP hd he h hee r; eapply (RD_rd_r HP); [exact hd|exact (DE_r _ _ hee)|exact h|].
  eapply RD_tr; [apply (per_se _ HP)|exact hd|exact hee|exact r].
Qed.

(** ** Interpretations of the type formers *)

Lemma RT_U s σ ξ : RT (esk (tSort s)) (tSort s) σ ξ = URel.
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Nat σ ξ : RT (esk tNat) tNat σ ξ = NatRel.
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Empty σ ξ : RT (esk tEmpty) tEmpty σ ξ = EmptyRel.
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Prop σ ξ : RT (esk tProp) tProp σ ξ = PropRel.
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Prf P σ ξ : RT (esk (tPrf P)) (tPrf P) σ ξ = PrfRel (as_ kP (ev P σ ξ)).
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Prod g A B σ ξ : RT (esk (tProd g A B)) (tProd g A B) σ ξ =
  PiR (esk A) (esk B) g (RT (esk A) A σ ξ) (fun a d => RT (esk B) B (a .: σ) (d .: ξ)).
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Sig g A B σ ξ : RT (esk (tSig g A B)) (tSig g A B) σ ξ =
  SigR (esk A) (esk B) g (RT (esk A) A σ ξ) (fun a d => RT (esk B) B (a .: σ) (d .: ξ)).
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_SigW g A B σ ξ : RT (esk (tSigW g A B)) (tSigW g A B) σ ξ =
  SigWR (esk A) (esk B) (RT (esk A) A σ ξ) (fun a d => RT (esk B) B (a .: σ) (d .: ξ)).
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_List A σ ξ : RT (esk (tList A)) (tList A) σ ξ = ListRel (esk A) (RT (esk A) A σ ξ).
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.
Lemma RT_Id A x y σ ξ : RT (esk (tId A x y)) (tId A x y) σ ξ =
  IdR (esk A) (RT (esk A) A σ ξ) x[σ] (as_ (esk A) (ev x σ ξ)) y[σ] (as_ (esk A) (ev y σ ξ)).
Proof. unfold RT; cbn [ev esk]; apply as_self. Qed.

(** ** Families *)

Lemma fam_ok Γ A B σ ξ σ' ξ' : VCtx Γ -> ER Γ σ ξ σ' ξ' -> TyV (Γ,, A) B ->
  FamOK (esk A) (esk B) (RT (esk A) A σ ξ) (fun a d => RT (esk B) B (a .: σ) (d .: ξ)).
Proof.
  intros V HE VB; pose proof (ER_refl_l _ _ _ _ _ V HE) as HR; destruct (ER_good _ _ _ _ _ HR) as [hg _].
  split.
  - intros a d d' hd; apply RT_DE; [reflexivity|intros [|x]; [exact hd|apply hg]].
  - intros a d a' d' hd hd' e e' r.
    destruct (VB _ _ _ _ (ER_cons _ _ _ _ _ _ _ _ _ _ HR hd hd' e e' r)) as (p&_&q).
    split; [exact p|exact q].
Qed.

Lemma rel_self_r ka (RA : Sem (kT ka)) a d a' y d' : PERok RA -> DE d d' -> SE ka y y ->
  RA a (as_ ka d) a' y -> RA a (as_ ka d) a (as_ ka d').
Proof.
  intros PA hd hy r.
  eapply (SE_rel _ _ _ _ _ _ _ _ (per_se _ PA)); [apply SE_as_self, (DE_l _ _ hd)|apply DE_as, hd|].
  eapply (per_l _ PA); [apply SE_as_self, (DE_l _ _ hd)|exact hy|exact r].
Qed.

Lemma fam_se Γ A A' B B' σ ξ σ' ξ' : VCtx Γ -> ER Γ σ ξ σ' ξ' -> TyV Γ A -> esk A = esk A' ->
  (forall σ ξ σ' ξ', ER (Γ,, A) σ ξ σ' ξ' -> SE (kT (esk B)) (RT (esk B) B σ ξ) (RT (esk B) B' σ' ξ')) ->
  FamSE (esk A) (esk B) (RT (esk A) A σ ξ) (fun a d => RT (esk B) B (a .: σ) (d .: ξ))
    (fun a d => RT (esk B) B' (a .: σ') (d .: ξ')).
Proof.
  intros V HE VA eA HB a d d' a' y e hd hy r.
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HR.
  destruct (VA _ _ _ _ HR) as (PA&_&_).
  assert (e' : projT1 d' = esk A) by (rewrite <- e; symmetry; apply hd).
  apply HB, ER_cons; [exact HE|exact (DE_l _ _ hd)|exact (DE_l _ _ (DE_sym _ _ hd))|exact e|exact e'|].
  exact (rel_self_r _ _ _ _ _ _ _ PA hd hy r).
Qed.

(** ** Validity of the type formers *)

Lemma TyV_U Γ s : TyV Γ (tSort s).
Proof. intros σ ξ σ' ξ' _; unfold TyR; rewrite !RT_U; split; [apply URel_PER|split; [apply URel_PER|apply URel_SE]]. Qed.
Lemma TyV_Nat Γ : TyV Γ tNat.
Proof. intros σ ξ σ' ξ' _; unfold TyR; rewrite !RT_Nat; split; [apply NatRel_PER|split; [apply NatRel_PER|apply NatRel_SE]]. Qed.
Lemma TyV_Empty Γ : TyV Γ tEmpty.
Proof. intros σ ξ σ' ξ' _; unfold TyR; rewrite !RT_Empty; split; [apply EmptyRel_PER|split; [apply EmptyRel_PER|apply EmptyRel_SE]]. Qed.
Lemma TyV_Prop Γ : TyV Γ tProp.
Proof. intros σ ξ σ' ξ' _; unfold TyR; rewrite !RT_Prop; split; [apply PropRel_PER|split; [apply PropRel_PER|apply PropRel_SE]]. Qed.

Lemma TyEq_Prf Γ P P' : (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> (as_ kP (ev P σ ξ) <-> as_ kP (ev P' σ' ξ'))) ->
  forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> TyRR (RT (esk (tPrf P)) (tPrf P) σ ξ) (RT (esk (tPrf P')) (tPrf P') σ' ξ').
Proof.
  intros H σ ξ σ' ξ' HE; rewrite !RT_Prf.
  split; [apply PrfRel_PER|split; [apply PrfRel_PER|apply PrfRel_SE, H, HE]].
Qed.

Lemma TyV_Prf Γ P : (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> (as_ kP (ev P σ ξ) <-> as_ kP (ev P σ' ξ'))) ->
  TyV Γ (tPrf P).
Proof. intros H; exact (TyEq_Prf Γ P P H). Qed.

Lemma TyV_Prod Γ g A B : VCtx Γ -> TyV Γ A -> TyV (Γ,, A) B -> TyV Γ (tProd g A B).
Proof.
  intros V VA VB σ ξ σ' ξ' HE; unfold TyR; rewrite !RT_Prod.
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL; pose proof (ER_refl_r _ _ _ _ _ V HE) as HR.
  split; [|split].
  - apply PiR_PER; [exact (proj1 (VA _ _ _ _ HL))|exact (fam_ok _ _ _ _ _ _ _ V HL VB)].
  - apply PiR_PER; [exact (proj1 (VA _ _ _ _ HR))|exact (fam_ok _ _ _ _ _ _ _ V HR VB)].
  - apply PiR_SE; [exact (proj2 (proj2 (VA _ _ _ _ HE)))|].
    apply (fam_se _ _ _ _ _ _ _ _ _ V HE VA eq_refl); intros; apply VB; assumption.
Qed.

Lemma TyV_Sig Γ g A B : VCtx Γ -> TyV Γ A -> TyV (Γ,, A) B -> TyV Γ (tSig g A B).
Proof.
  intros V VA VB σ ξ σ' ξ' HE; unfold TyR; rewrite !RT_Sig.
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL; pose proof (ER_refl_r _ _ _ _ _ V HE) as HR.
  split; [|split].
  - apply SigR_PER; [exact (proj1 (VA _ _ _ _ HL))|exact (fam_ok _ _ _ _ _ _ _ V HL VB)].
  - apply SigR_PER; [exact (proj1 (VA _ _ _ _ HR))|exact (fam_ok _ _ _ _ _ _ _ V HR VB)].
  - apply SigR_SE; [exact (proj2 (proj2 (VA _ _ _ _ HE)))|].
    apply (fam_se _ _ _ _ _ _ _ _ _ V HE VA eq_refl); intros; apply VB; assumption.
Qed.

Lemma TyV_SigW Γ g A B : VCtx Γ -> TyV Γ A -> TyV (Γ,, A) B -> TyV Γ (tSigW g A B).
Proof.
  intros V VA VB σ ξ σ' ξ' HE; unfold TyR; rewrite !RT_SigW.
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL; pose proof (ER_refl_r _ _ _ _ _ V HE) as HR.
  split; [|split].
  - apply SigWR_PER; [exact (proj1 (VA _ _ _ _ HL))|exact (fam_ok _ _ _ _ _ _ _ V HL VB)].
  - apply SigWR_PER; [exact (proj1 (VA _ _ _ _ HR))|exact (fam_ok _ _ _ _ _ _ _ V HR VB)].
  - apply SigWR_SE; [exact (proj2 (proj2 (VA _ _ _ _ HE)))|].
    apply (fam_se _ _ _ _ _ _ _ _ _ V HE VA eq_refl); intros; apply VB; assumption.
Qed.

Lemma TyV_List Γ A : TyV Γ A -> TyV Γ (tList A).
Proof.
  intros VA σ ξ σ' ξ' HE; unfold TyR; rewrite !RT_List; destruct (VA _ _ _ _ HE) as (p&p'&q).
  split; [apply ListRel_PER, p|split; [apply ListRel_PER, p'|apply ListRel_SE, q]].
Qed.

(** ** Basic facts on the judgments *)

Lemma VTy_ctx Γ A : VTy Γ A -> VCtx Γ.
Proof. intros H; apply H. Qed.

Lemma VTy_TyV Γ A : VTy Γ A -> TyV Γ A.
Proof. intros H; apply DTy_TyV, H. Qed.

Lemma VTy_deep Γ A : VTy Γ A -> DeepPart Γ A.
Proof. intros H; apply DTy_deep, H. Qed.

Lemma VTy_intro Γ A : VCtx Γ -> TyV Γ A -> DeepPart Γ A -> VTy Γ A.
Proof. intros V h h'; split; [exact V|apply DTy_unfold; now split]. Qed.

Lemma VCtx_cons Γ A : VTy Γ A -> VCtx (Γ,, A).
Proof. intros H; exact H. Qed.

Lemma VCtx_tail Γ A : VCtx (Γ,, A) -> VCtx Γ.
Proof. intros H; apply H. Qed.

Lemma VCtx_head Γ A : VCtx (Γ,, A) -> VTy Γ A.
Proof. intros H; exact H. Qed.

Lemma TyV_se Γ A σ ξ σ' ξ' : TyV Γ A -> ER Γ σ ξ σ' ξ' -> SE (kT (esk A)) (RT (esk A) A σ ξ) (RT (esk A) A σ' ξ').
Proof. intros V HE; exact (proj2 (proj2 (V _ _ _ _ HE))). Qed.

Lemma TyV_per Γ A σ ξ σ' ξ' : VCtx Γ -> TyV Γ A -> ER Γ σ ξ σ' ξ' -> PERok (RT (esk A) A σ ξ).
Proof. intros _ V HE; exact (proj1 (V _ _ _ _ HE)). Qed.

Lemma TyV_per_r Γ A σ ξ σ' ξ' : VCtx Γ -> TyV Γ A -> ER Γ σ ξ σ' ξ' -> PERok (RT (esk A) A σ' ξ').
Proof. intros _ V HE; exact (proj1 (proj2 (V _ _ _ _ HE))). Qed.

Lemma VTyEq_se Γ A B σ ξ σ' ξ' : VTyEq Γ A B -> ER Γ σ ξ σ' ξ' ->
  SE (kT (esk A)) (RT (esk A) A σ ξ) (RT (esk A) B σ' ξ').
Proof. intros (_&_&_&H) HE; exact (H _ _ _ _ HE). Qed.

Lemma VTyEq_refl Γ A : VTy Γ A -> VTyEq Γ A A.
Proof.
  intros H; split; [exact H|split; [exact H|split; [reflexivity|]]].
  intros σ ξ σ' ξ' HE; exact (TyV_se _ _ _ _ _ _ (VTy_TyV _ _ H) HE).
Qed.

Lemma VTyEq_sym Γ A B : VTyEq Γ A B -> VTyEq Γ B A.
Proof.
  intros (hA&hB&e&H); split; [exact hB|split; [exact hA|split; [now symmetry|]]].
  intros σ ξ σ' ξ' HE; rewrite <- e; apply SE_sym, H.
  exact (ER_sym _ _ _ _ _ (VTy_ctx _ _ hA) HE).
Qed.

Lemma VTyEq_trans Γ A B C : VTyEq Γ A B -> VTyEq Γ B C -> VTyEq Γ A C.
Proof.
  intros (hA&hB&e&H) (_&hC&e'&H'); split; [exact hA|split; [exact hC|split; [congruence|]]].
  intros σ ξ σ' ξ' HE; eapply SE_trans; [exact (H _ _ _ _ HE)|].
  rewrite e; apply H'; exact (ER_refl_r _ _ _ _ _ (VTy_ctx _ _ hA) HE).
Qed.

Lemma ER_conv' Γ A A' : VTyEq Γ A A' -> forall σ ξ σ' ξ', ER (Γ,, A') σ ξ σ' ξ' -> ER (Γ,, A) σ ξ σ' ξ'.
Proof.
  intros (hA&_&e&H); apply ER_conv; [exact (VTy_ctx _ _ hA)|exact e|exact H].
Qed.

Lemma DTy_conv Γ A A' X : VTyEq Γ A A' -> DTy (Γ,, A) X -> DTy (Γ,, A') X.
Proof. intros H; apply DTy_mono, ER_conv', H. Qed.

Lemma VTy_conv Γ A A' X : VTyEq Γ A A' -> VTy (Γ,, A) X -> VTy (Γ,, A') X.
Proof.
  intros H [_ h]; split; [split; [exact (VTy_ctx _ _ (proj1 H))|exact (proj2 (proj1 (proj2 H)))]|].
  exact (DTy_conv _ _ _ _ H h).
Qed.

(** ** Related terms *)

Lemma TmR_sym Γ A t u : VCtx Γ -> TyV Γ A -> TmR Γ A t u -> TmR Γ A u t.
Proof.
  intros V VA H σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  pose proof (ER_sym _ _ _ _ _ V HE) as HE'.
  pose proof (H _ _ _ _ HE') as r.
  apply (RD_sym (TyV_per _ _ _ _ _ _ V VA HE')) in r; [|now apply ev_proper|now apply ev_proper].
  eapply RD_tr; [exact (TyV_se _ _ _ _ _ _ VA HE')|now apply ev_proper|now apply ev_proper|exact r].
Qed.

Lemma TmR_trans Γ A t u v : VCtx Γ -> TyV Γ A -> TmR Γ A t u -> TmR Γ A u v -> TmR Γ A t v.
Proof.
  intros V VA H H' σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  pose proof (ER_refl_r _ _ _ _ _ V HE) as HR.
  pose proof (H _ _ _ _ HE) as r; pose proof (H' _ _ _ _ HR) as r'.
  eapply (RD_tr_inv _ _ _ _ _ _ _ _ _ _ _ _ _ (TyV_se _ _ _ _ _ _ VA HE)) in r';
    [|now apply ev_proper|now apply ev_proper].
  refine (RD_trans (TyV_per _ _ _ _ _ _ V VA HE) _ _ _ _ _ _ _ _ _ r r'); apply ev_proper; assumption.
Qed.

Lemma TmR_refl_l Γ A t u : VCtx Γ -> TyV Γ A -> TmR Γ A t u -> TmR Γ A t t.
Proof. intros V VA H; eapply TmR_trans; [exact V|exact VA|exact H|now apply TmR_sym]. Qed.

Lemma TmR_refl_r Γ A t u : VCtx Γ -> TyV Γ A -> TmR Γ A t u -> TmR Γ A u u.
Proof. intros V VA H; eapply TmR_trans; [exact V|exact VA|now apply TmR_sym|exact H]. Qed.

Lemma TmR_conv Γ A B t u : VTyEq Γ A B -> TmR Γ A t u -> TmR Γ B t u.
Proof.
  intros HAB H σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  destruct HAB as (hA&hB&e&HS); rewrite <- e.
  eapply RD_tr; [apply HS, (ER_refl_l _ _ _ _ _ (VTy_ctx _ _ hA) HE)|now apply ev_proper|now apply ev_proper|].
  exact (H _ _ _ _ HE).
Qed.

Lemma VTmEq_sym Γ A t u : VTmEq Γ A t u -> VTmEq Γ A u t.
Proof.
  intros (hA&dt&du&H); split; [exact hA|split; [exact du|split; [exact dt|]]].
  exact (TmR_sym _ _ _ _ (VTy_ctx _ _ hA) (VTy_TyV _ _ hA) H).
Qed.

Lemma VTmEq_trans Γ A t u v : VTmEq Γ A t u -> VTmEq Γ A u v -> VTmEq Γ A t v.
Proof.
  intros (hA&dt&_&H) (_&_&dv&H'); split; [exact hA|split; [exact dt|split; [exact dv|]]].
  exact (TmR_trans _ _ _ _ _ (VTy_ctx _ _ hA) (VTy_TyV _ _ hA) H H').
Qed.

Lemma VTmEq_conv Γ A B t u : VTmEq Γ A t u -> VTyEq Γ A B -> VTmEq Γ B t u.
Proof.
  intros (hA&dt&du&H) HAB; split; [exact (proj1 (proj2 HAB))|split; [exact dt|split; [exact du|]]].
  exact (TmR_conv _ _ _ _ _ HAB H).
Qed.

Lemma VTmEq_refl_l Γ A t u : VTmEq Γ A t u -> VTmEq Γ A t t.
Proof. intros H; eapply VTmEq_trans; [exact H|now apply VTmEq_sym]. Qed.

Lemma VTmEq_refl_r Γ A t u : VTmEq Γ A t u -> VTmEq Γ A u u.
Proof. intros H; eapply VTmEq_trans; [now apply VTmEq_sym|exact H]. Qed.

(** ** Codes *)

Lemma TmR_U Γ A B σ ξ σ' ξ' : TmR Γ U A B -> ER Γ σ ξ σ' ξ' -> TyRR (RT kN A σ ξ) (RT kN B σ' ξ').
Proof. intros H HE; pose proof (H _ _ _ _ HE) as r; unfold RD in r; rewrite RT_U in r; exact r. Qed.

Lemma U_TmR Γ A B : (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> TyRR (RT kN A σ ξ) (RT kN B σ' ξ')) -> TmR Γ U A B.
Proof. intros H σ ξ σ' ξ' HE; unfold RD; rewrite RT_U; exact (H _ _ _ _ HE). Qed.

Lemma univ_ty Γ A B : VTmEq Γ U A B -> esk A = kN -> esk B = kN -> VTyEq Γ A B.
Proof.
  intros (hU&dA&dB&H) eA eB; pose proof (VTy_ctx _ _ hU) as V.
  assert (VA : TyV Γ A).
  { intros σ ξ σ' ξ' HE; unfold TyR; rewrite eA.
    destruct (TmR_U _ _ _ _ _ _ _ H HE) as (p&_&s).
    destruct (TmR_U _ _ _ _ _ _ _ H (ER_refl_r _ _ _ _ _ V HE)) as (p'&_&s').
    split; [exact p|split; [exact p'|]]; eapply SE_trans; [exact s|apply SE_sym, s']. }
  assert (VB : TyV Γ B).
  { intros σ ξ σ' ξ' HE; unfold TyR; rewrite eB.
    destruct (TmR_U _ _ _ _ _ _ _ H (ER_refl_l _ _ _ _ _ V HE)) as (_&p&s).
    destruct (TmR_U _ _ _ _ _ _ _ H HE) as (_&p'&s').
    split; [exact p|split; [exact p'|]]; eapply SE_trans; [apply SE_sym, s|exact s']. }
  split; [now apply VTy_intro|split; [now apply VTy_intro|split; [congruence|]]].
  intros σ ξ σ' ξ' HE; rewrite eA; exact (proj2 (proj2 (TmR_U _ _ _ _ _ _ _ H HE))).
Qed.

Lemma ty_univ Γ A B : VTyEq Γ A B -> esk A = kN -> esk B = kN -> VTmEq Γ U A B.
Proof.
  intros (hA&hB&e&H) eA eB; pose proof (VTy_ctx _ _ hA) as V.
  split; [apply VTy_intro; [exact V|apply TyV_U|exact I]|split; [exact (VTy_deep _ _ hA)|split; [exact (VTy_deep _ _ hB)|]]].
  apply U_TmR; intros σ ξ σ' ξ' HE.
  pose proof (VTy_TyV _ _ hA _ _ _ _ HE) as (p&_&_); pose proof (VTy_TyV _ _ hB _ _ _ _ HE) as (_&p'&_).
  unfold TyR in *; rewrite eA in p, H; rewrite eB in p'.
  split; [exact p|split; [exact p'|exact (H _ _ _ _ HE)]].
Qed.
