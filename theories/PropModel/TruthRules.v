(** * Stage J7: the truth model, part 5: the rules are valid

    One lemma per group of typing rules, stated on the semantic judgments of
    [TruthValid].  Congruence rules are proved once; the typing rules are their
    reflexive instances. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping.
From LogRel.PropModel Require Import TruthModel TruthPER TruthSk TruthValid.
Import DeclarativeTypingData.

(** ** Elements of the type formers *)

Lemma RD_Nat σ ξ n d n' d' : RD kN tNat σ ξ n d n' d' <-> NatR n n'.
Proof. unfold RD; change kN with (esk tNat) at 1; rewrite RT_Nat; reflexivity. Qed.

Lemma RD_Empty σ ξ n d n' d' : RD kN tEmpty σ ξ n d n' d' -> False.
Proof. unfold RD; change kN with (esk tEmpty) at 1; rewrite RT_Empty; intros []. Qed.

Lemma RD_Prf P σ ξ t d t' d' : RD kN (tPrf P) σ ξ t d t' d' <-> as_ kP (ev P σ ξ).
Proof. unfold RD; change kN with (esk (tPrf P)) at 1; rewrite RT_Prf; reflexivity. Qed.

Lemma RD_Prop σ ξ P d P' d' : RD kP tProp σ ξ P d P' d' <->
  Stable (as_ kP d) /\ Stable (as_ kP d') /\ (as_ kP d <-> as_ kP d').
Proof. unfold RD; change kP with (esk tProp) at 1; rewrite RT_Prop; reflexivity. Qed.

Lemma RD_Id A x y σ ξ e d e' d' : RD kN (tId A x y) σ ξ e d e' d' <->
  (exists A1 z, rd e (tRefl A1 z)) /\ (exists A1 z, rd e' (tRefl A1 z)) /\
  RD (esk A) A σ ξ x[σ] (ev x σ ξ) y[σ] (ev y σ ξ).
Proof. unfold RD; change kN with (esk (tId A x y)) at 1; rewrite RT_Id; reflexivity. Qed.

Lemma RD_Pi g A B σ ξ f d f' d' : projT1 d = mkA (esk A) (esk B) -> projT1 d' = mkA (esk A) (esk B) ->
  RD (esk (tProd g A B)) (tProd g A B) σ ξ f d f' d' <->
  (forall a da a' da', DE da da -> DE da' da' -> projT1 da = esk A -> projT1 da' = esk A ->
    RD (esk A) A σ ξ a da a' da' ->
    RD (esk B) B (a .: σ) (da .: ξ) (tApp g f a) (dapp d a da) (tApp g f' a') (dapp d' a' da')).
Proof.
  intros e e'; unfold RD; rewrite RT_Prod; cbn [esk]; unfold PiR.
  rewrite <- (D_eta _ d e), <- (D_eta _ d' e'); split.
  - intros H a da a' da' hd hd' ea ea' r.
    pose proof (H a (as_ (esk A) da) a' (as_ (esk A) da') (SE_as_self _ _ hd) (SE_as_self _ _ hd') r) as h.
    rewrite <- (D_eta _ da ea), <- (D_eta _ da' ea') in h; exact h.
  - intros H a va a' va' hv hv' r.
    refine (H a (existT Sem (esk A) va) a' (existT Sem (esk A) va') _ _ eq_refl eq_refl _);
      [now apply DE_existT|now apply DE_existT|now rewrite !as_self].
Qed.

Lemma RD_Sig g A B σ ξ p d p' d' : projT1 d = mkS (esk A) (esk B) -> projT1 d' = mkS (esk A) (esk B) ->
  RD (esk (tSig g A B)) (tSig g A B) σ ξ p d p' d' <->
  RD (esk A) A σ ξ (tFst g p) (dfst d) (tFst g p') (dfst d') /\
  RD (esk B) B (tFst g p .: σ) (dfst d .: ξ) (tSnd g p) (dsnd d) (tSnd g p') (dsnd d').
Proof.
  intros e e'; unfold RD; rewrite RT_Sig; cbn [esk]; unfold SigR.
  rewrite <- (D_eta _ d e), <- (D_eta _ d' e'); reflexivity.
Qed.

Lemma RD_SigW g A B σ ξ p d p' d' : projT1 d = mkS (esk A) (esk B) -> projT1 d' = mkS (esk A) (esk B) ->
  RD (esk (tSigW g A B)) (tSigW g A B) σ ξ p d p' d' <->
  exists g1 A1 B1 a b g1' A1' B1' a' b',
    rd p (tPairW g1 A1 B1 a b) /\ rd p' (tPairW g1' A1' B1' a' b') /\
    RD (esk A) A σ ξ a (dfst d) a' (dfst d') /\
    RD (esk B) B (a .: σ) (dfst d .: ξ) b (dsnd d) b' (dsnd d').
Proof.
  intros e e'; unfold RD; rewrite RT_SigW; cbn [esk]; unfold SigWR.
  rewrite <- (D_eta _ d e), <- (D_eta _ d' e'); reflexivity.
Qed.

Lemma RD_List A σ ξ l d l' d' : projT1 d = mkL (esk A) -> projT1 d' = mkL (esk A) ->
  RD (esk (tList A)) (tList A) σ ξ l d l' d' <-> ListR (RT (esk A) A σ ξ) l d l' d'.
Proof.
  intros e e'; unfold RD; rewrite RT_List; cbn [esk]; unfold ListRel.
  rewrite <- (D_eta _ d e), <- (D_eta _ d' e'); reflexivity.
Qed.

(** ** Types *)

Lemma VTy_U Γ s : VCtx Γ -> VTy Γ (tSort s).
Proof. intros V; apply VTy_intro; [exact V|apply TyV_U|exact I]. Qed.
Lemma VTy_Nat Γ : VCtx Γ -> VTy Γ tNat.
Proof. intros V; apply VTy_intro; [exact V|apply TyV_Nat|exact I]. Qed.
Lemma VTy_Empty Γ : VCtx Γ -> VTy Γ tEmpty.
Proof. intros V; apply VTy_intro; [exact V|apply TyV_Empty|exact I]. Qed.
Lemma VTy_Prop Γ : VCtx Γ -> VTy Γ tProp.
Proof. intros V; apply VTy_intro; [exact V|apply TyV_Prop|exact I]. Qed.

Lemma VTy_Prod Γ g A B : VTy Γ A -> VTy (Γ,, A) B -> VTy Γ (tProd g A B).
Proof.
  intros hA hB; pose proof (VTy_ctx _ _ hA) as V.
  apply VTy_intro; [exact V|exact (TyV_Prod _ _ _ _ V (VTy_TyV _ _ hA) (VTy_TyV _ _ hB))|].
  split; [exact (proj2 hA)|exact (proj2 hB)].
Qed.

Lemma VTy_Sig Γ g A B : VTy Γ A -> VTy (Γ,, A) B -> VTy Γ (tSig g A B).
Proof.
  intros hA hB; pose proof (VTy_ctx _ _ hA) as V.
  apply VTy_intro; [exact V|exact (TyV_Sig _ _ _ _ V (VTy_TyV _ _ hA) (VTy_TyV _ _ hB))|].
  split; [exact (proj2 hA)|exact (proj2 hB)].
Qed.

Lemma VTy_SigW Γ g A B : VTy Γ A -> VTy (Γ,, A) B -> VTy Γ (tSigW g A B).
Proof.
  intros hA hB; pose proof (VTy_ctx _ _ hA) as V.
  apply VTy_intro; [exact V|exact (TyV_SigW _ _ _ _ V (VTy_TyV _ _ hA) (VTy_TyV _ _ hB))|exact I].
Qed.

Lemma VTy_List Γ A : VTy Γ A -> VTy Γ (tList A).
Proof. intros hA; apply VTy_intro; [exact (VTy_ctx _ _ hA)|exact (TyV_List _ _ (VTy_TyV _ _ hA))|exact I]. Qed.

Lemma VTyEq_Prod Γ g A B C D : VTyEq Γ A B -> VTyEq (Γ,, A) C D -> VTyEq Γ (tProd g A C) (tProd g B D).
Proof.
  intros hAB hCD; pose proof hAB as (hA&hB&eAB&_); pose proof hCD as (hC&hD&eCD&_).
  pose proof (VTy_ctx _ _ hA) as V.
  split; [exact (VTy_Prod _ _ _ _ hA hC)|split; [exact (VTy_Prod _ _ _ _ hB (VTy_conv _ _ _ _ hAB hD))|split]].
  - cbn [esk]; now rewrite eAB, eCD.
  - intros σ ξ σ' ξ' HE; unfold RT; cbn [ev esk]; unfold dty.
    rewrite <- eAB, <- eCD, !as_self.
    apply PiR_SE; [exact (VTyEq_se _ _ _ _ _ _ _ hAB HE)|].
    apply (fam_se _ _ _ _ _ _ _ _ _ V HE (VTy_TyV _ _ hA) eAB); intros; now apply (VTyEq_se _ _ _ _ _ _ _ hCD).
Qed.

Lemma VTyEq_Sig Γ g A B C D : VTyEq Γ A B -> VTyEq (Γ,, A) C D -> VTyEq Γ (tSig g A C) (tSig g B D).
Proof.
  intros hAB hCD; pose proof hAB as (hA&hB&eAB&_); pose proof hCD as (hC&hD&eCD&_).
  pose proof (VTy_ctx _ _ hA) as V.
  split; [exact (VTy_Sig _ _ _ _ hA hC)|split; [exact (VTy_Sig _ _ _ _ hB (VTy_conv _ _ _ _ hAB hD))|split]].
  - cbn [esk]; now rewrite eAB, eCD.
  - intros σ ξ σ' ξ' HE; unfold RT; cbn [ev esk]; unfold dty.
    rewrite <- eAB, <- eCD, !as_self.
    apply SigR_SE; [exact (VTyEq_se _ _ _ _ _ _ _ hAB HE)|].
    apply (fam_se _ _ _ _ _ _ _ _ _ V HE (VTy_TyV _ _ hA) eAB); intros; now apply (VTyEq_se _ _ _ _ _ _ _ hCD).
Qed.

Lemma VTyEq_SigW Γ g A B C D : VTyEq Γ A B -> VTyEq (Γ,, A) C D -> VTyEq Γ (tSigW g A C) (tSigW g B D).
Proof.
  intros hAB hCD; pose proof hAB as (hA&hB&eAB&_); pose proof hCD as (hC&hD&eCD&_).
  pose proof (VTy_ctx _ _ hA) as V.
  split; [exact (VTy_SigW _ _ _ _ hA hC)|split; [exact (VTy_SigW _ _ _ _ hB (VTy_conv _ _ _ _ hAB hD))|split]].
  - cbn [esk]; now rewrite eAB, eCD.
  - intros σ ξ σ' ξ' HE; unfold RT; cbn [ev esk]; unfold dty.
    rewrite <- eAB, <- eCD, !as_self.
    apply SigWR_SE; [exact (VTyEq_se _ _ _ _ _ _ _ hAB HE)|].
    apply (fam_se _ _ _ _ _ _ _ _ _ V HE (VTy_TyV _ _ hA) eAB); intros; now apply (VTyEq_se _ _ _ _ _ _ _ hCD).
Qed.

Lemma VTyEq_List Γ A B : VTyEq Γ A B -> VTyEq Γ (tList A) (tList B).
Proof.
  intros hAB; pose proof hAB as (hA&hB&e&_).
  split; [now apply VTy_List|split; [now apply VTy_List|split; [cbn [esk]; now rewrite e|]]].
  intros σ ξ σ' ξ' HE; unfold RT; cbn [ev esk]; unfold dty; rewrite <- e, !as_self.
  apply ListRel_SE; exact (VTyEq_se _ _ _ _ _ _ _ hAB HE).
Qed.

Lemma TyV_Id Γ A x y : VCtx Γ -> TyV Γ A -> TmR Γ A x x -> TmR Γ A y y -> TyV Γ (tId A x y).
Proof.
  intros V VA hx hy σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  unfold TyR; rewrite !RT_Id.
  pose proof (TyV_per _ _ _ _ _ _ V VA HE) as P; pose proof (TyV_per_r _ _ _ _ _ _ V VA HE) as P'.
  split; [apply IdR_PER; [exact P|apply SE_as_self, ev_proper, hg|apply SE_as_self, ev_proper, hg]|].
  split; [apply IdR_PER; [exact P'|apply SE_as_self, ev_proper, hg'|apply SE_as_self, ev_proper, hg']|].
  apply IdR_SE2; [exact P|exact (TyV_se _ _ _ _ _ _ VA HE)|..|exact (hx _ _ _ _ HE)|exact (hy _ _ _ _ HE)];
    apply SE_as_self, ev_proper; assumption.
Qed.

Lemma VTy_Id Γ A x y : VTy Γ A -> TmR Γ A x x -> TmR Γ A y y -> VTy Γ (tId A x y).
Proof.
  intros hA hx hy; apply VTy_intro; [exact (VTy_ctx _ _ hA)| |exact I].
  apply TyV_Id; [exact (VTy_ctx _ _ hA)|exact (VTy_TyV _ _ hA)|exact hx|exact hy].
Qed.

Lemma VTyEq_Id Γ A A' x x' y y' : VTyEq Γ A A' -> TmR Γ A x x' -> TmR Γ A y y' ->
  VTyEq Γ (tId A x y) (tId A' x' y').
Proof.
  intros hAA hx hy; pose proof hAA as (hA&hA'&e&_).
  pose proof (VTy_ctx _ _ hA) as V; pose proof (VTy_TyV _ _ hA) as VA.
  split; [apply VTy_Id; [exact hA|exact (TmR_refl_l _ _ _ _ V VA hx)|exact (TmR_refl_l _ _ _ _ V VA hy)]|].
  split; [apply VTy_Id; [exact hA'|exact (TmR_conv _ _ _ _ _ hAA (TmR_refl_r _ _ _ _ V VA hx))|
    exact (TmR_conv _ _ _ _ _ hAA (TmR_refl_r _ _ _ _ V VA hy))]|].
  split; [reflexivity|].
  intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  unfold RT; cbn [ev esk]; unfold dty; rewrite <- e, !as_self.
  apply IdR_SE2; [exact (TyV_per _ _ _ _ _ _ V VA HE)|exact (VTyEq_se _ _ _ _ _ _ _ hAA HE)|..
    |exact (hx _ _ _ _ HE)|exact (hy _ _ _ _ HE)]; apply SE_as_self, ev_proper; assumption.
Qed.

Lemma TmR_Prop Γ P P' σ ξ σ' ξ' : TmR Γ tProp P P' -> ER Γ σ ξ σ' ξ' ->
  Stable (as_ kP (ev P σ ξ)) /\ Stable (as_ kP (ev P' σ' ξ')) /\ (as_ kP (ev P σ ξ) <-> as_ kP (ev P' σ' ξ')).
Proof. intros H HE; exact (proj1 (RD_Prop _ _ _ _ _ _) (H _ _ _ _ HE)). Qed.

Lemma VTyEq_Prf Γ P P' : VCtx Γ -> TmR Γ tProp P P' -> VTyEq Γ (tPrf P) (tPrf P').
Proof.
  intros V H; pose proof (TmR_refl_l _ _ _ _ V (TyV_Prop Γ) H) as Hl.
  pose proof (TmR_refl_r _ _ _ _ V (TyV_Prop Γ) H) as Hr.
  split; [apply VTy_intro; [exact V| |exact I]|split; [apply VTy_intro; [exact V| |exact I]|split; [reflexivity|]]].
  - apply TyV_Prf; intros σ ξ σ' ξ' HE; exact (proj2 (proj2 (TmR_Prop _ _ _ _ _ _ _ Hl HE))).
  - apply TyV_Prf; intros σ ξ σ' ξ' HE; exact (proj2 (proj2 (TmR_Prop _ _ _ _ _ _ _ Hr HE))).
  - intros σ ξ σ' ξ' HE; refine (proj2 (proj2 (TyEq_Prf Γ P P' _ _ _ _ _ HE))).
    intros σ0 ξ0 σ0' ξ0' HE0; exact (proj2 (proj2 (TmR_Prop _ _ _ _ _ _ _ H HE0))).
Qed.

(** ** Substitution of related terms *)

Lemma TmR_subst Γ Δ τ X t u : SubV Γ τ Δ -> TmR Δ X t u ->
  TmR Γ (subst_term τ X) (subst_term τ t) (subst_term τ u).
Proof.
  intros hτ H σ ξ σ' ξ' HE; destruct hτ as (hk&_&Hτ); destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  pose proof (H _ _ _ _ (Hτ _ _ _ _ HE)) as r.
  rewrite esk_subst by exact hk.
  rewrite (subst_subst_ext t τ σ (fun x => (τ x)[σ])) by (intros; reflexivity).
  rewrite (subst_subst_ext u τ σ' (fun x => (τ x)[σ'])) by (intros; reflexivity).
  eapply RD_tr_inv; [apply RT_subst; assumption|apply ev_subst; assumption|apply ev_subst; assumption|exact r].
Qed.

Lemma ev_inst1 t a σ ξ : esk a = kN -> GoodEnv ξ -> DE (ev t[a..] σ ξ) (ev t (a[σ] .: σ) (ev a σ ξ .: ξ)).
Proof.
  intros ea hg; eapply DE_trans; [apply (ev_subst t (a..)); [now apply sk_free_scons, sk_free_ids|exact hg]|].
  apply ev_ext; intros [|x]; cbn; [reflexivity|reflexivity|now apply ev_proper|apply hg].
Qed.

Lemma RT_inst1 k B a σ ξ : esk a = kN -> GoodEnv ξ -> SE (kT k) (RT k B[a..] σ ξ) (RT k B (a[σ] .: σ) (ev a σ ξ .: ξ)).
Proof. intros ea hg; apply DE_as, ev_inst1; assumption. Qed.

Lemma ev_inst2 t a b σ ξ : esk a = kN -> esk b = kN -> GoodEnv ξ ->
  DE (ev t[b .: a..] σ ξ) (ev t (b[σ] .: (a[σ] .: σ)) (ev b σ ξ .: (ev a σ ξ .: ξ))).
Proof.
  intros ea eb hg; eapply DE_trans;
    [apply (ev_subst t (b .: a..)); [now apply sk_free_scons, sk_free_scons, sk_free_ids|exact hg]|].
  apply ev_ext; intros [|[|x]]; cbn; try reflexivity; try (now apply ev_proper); apply hg.
Qed.

Lemma RT_inst2 k B a b σ ξ : esk a = kN -> esk b = kN -> GoodEnv ξ ->
  SE (kT k) (RT k B[b .: a..] σ ξ) (RT k B (b[σ] .: (a[σ] .: σ)) (ev b σ ξ .: (ev a σ ξ .: ξ))).
Proof. intros ea eb hg; apply DE_as, ev_inst2; assumption. Qed.

Lemma inst1_subst t a σ : t[a..][σ] = t[a[σ] .: σ].
Proof. now asimpl. Qed.

Lemma up_inst t a σ : t[up_term_term σ][a..] = t[a .: σ].
Proof. now asimpl. Qed.

(** ** Variables *)

Lemma TmR_var Γ n d : in_ctx Γ n d -> TmR Γ d (tRel n) (tRel n).
Proof. intros i σ ξ σ' ξ' HE; exact (ER_var _ _ _ i _ _ _ _ HE). Qed.

(** ** Dependent functions *)

Lemma dapp_dlam ka kb F t x : (forall t y y', SE ka y y' -> SE kb (F t y) (F t y')) -> DE x x ->
  DE (dapp (dlam ka kb F) t x) (existT Sem kb (F t (as_ ka x))).
Proof.
  intros HF hx; unfold dlam; destruct (isN kb) eqn:e.
  - apply isN_true in e; subst kb; cbn; apply DE_existT; exact I.
  - cbn [dapp]; apply DE_existT, HF, SE_as_self, hx.
Qed.

Lemma lam_sk g A t σ ξ kb : projT1 (ev t (tRel 0 .: σ) (existT Sem (esk A) (dflt (esk A)) .: ξ)) = kb ->
  projT1 (ev (tLambda g A t) σ ξ) = mkA (esk A) kb.
Proof. intros e; cbn [ev]; cbv zeta; rewrite e; apply dlam_sk. Qed.

Lemma lam_info g A t σ ξ a da kb : GoodEnv ξ -> DE da da -> projT1 da = esk A ->
  projT1 (ev t (tRel 0 .: σ) (existT Sem (esk A) (dflt (esk A)) .: ξ)) = kb ->
  projT1 (ev t (a .: σ) (da .: ξ)) = kb ->
  DE (dapp (ev (tLambda g A t) σ ξ) a da) (ev t (a .: σ) (da .: ξ)).
Proof.
  intros hg hd e e0 e1; cbn [ev]; cbv zeta; rewrite e0.
  eapply DE_trans; [apply dapp_dlam; [|exact hd]|].
  - intros t0 y y' hy; apply DE_as, ev_ext; [reflexivity|intros [|x]; [now apply DE_existT|apply hg]].
  - cbv beta; rewrite <- (D_eta _ da e); apply DE_sym, DE_eta; [exact e1|apply ev_proper, good_scons; assumption].
Qed.

Lemma rd_beta g g' A t a σ : rd (tApp g (tLambda g' A t)[σ] a) t[a .: σ].
Proof. eapply rd_step; [exact (@BRed g g' A[σ] a t[up_term_term σ])|rewrite up_inst; apply rd_refl]. Qed.

Lemma sk_at Γ A t σ ξ : SkTm Γ A t -> GoodEnv ξ -> SkEnv Γ ξ -> projT1 (ev t σ ξ) = esk A.
Proof. intros [_ h] hg hs; now apply h. Qed.

Lemma TmR_lam Γ g A A' A'' B t u :
  VCtx Γ -> TyV (Γ,, A) B -> esk A' = esk A -> esk A'' = esk A ->
  SkTm (Γ,, A) B t -> SkTm (Γ,, A) B u ->
  TmR (Γ,, A) B t u -> TmR Γ (tProd g A B) (tLambda g A' t) (tLambda g A'' u).
Proof.
  intros V VB eA' eA'' ht hu H σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (k0 : forall σ0 ξ0 (A0 w : term), esk A0 = esk A -> GoodEnv ξ0 -> SkEnv Γ ξ0 -> SkTm (Γ,, A) B w ->
    projT1 (ev w (tRel 0 .: σ0) (existT Sem (esk A0) (dflt (esk A0)) .: ξ0)) = esk B).
  { intros σ0 ξ0 A0 w e0 g0 s0 hw; apply (sk_at _ _ _ _ _ hw); [apply good_dflt, g0|apply sk_scons; [exact s0|exact e0]]. }
  apply RD_Pi.
  { rewrite (lam_sk _ _ _ _ _ (esk B)); [now rewrite eA'|exact (k0 _ _ _ _ eA' hg sk ht)]. }
  { rewrite (lam_sk _ _ _ _ _ (esk B)); [now rewrite eA''|exact (k0 _ _ _ _ eA'' hg' sk' hu)]. }
  intros a da a' da' hd hd' ea ea' r.
  pose proof (ER_cons _ _ _ _ _ _ _ _ _ _ HE hd hd' ea ea' r) as HE'.
  destruct (ER_good _ _ _ _ _ HE') as [hg2 hg2']; destruct (ER_sk _ _ _ _ _ HE') as [sk2 sk2'].
  pose proof (proj1 (VB _ _ _ _ HE')) as PB.
  assert (it : DE (dapp (ev (tLambda g A' t) σ ξ) a da) (ev t (a .: σ) (da .: ξ))).
  { apply lam_info with (kb := esk B); [exact hg|exact hd|congruence|exact (k0 _ _ _ _ eA' hg sk ht)|].
    exact (sk_at _ _ _ _ _ ht hg2 sk2). }
  assert (iu : DE (dapp (ev (tLambda g A'' u) σ' ξ') a' da') (ev u (a' .: σ') (da' .: ξ'))).
  { apply lam_info with (kb := esk B); [exact hg'|exact hd'|congruence|exact (k0 _ _ _ _ eA'' hg' sk' hu)|].
    exact (sk_at _ _ _ _ _ hu hg2' sk2'). }
  pose proof (H _ _ _ _ HE') as r0.
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PB _ _ (rd_beta _ _ _ _ _ _) (DE_sym _ _ it) _);
    [apply ev_proper, hg2|exact (DE_trans _ _ _ iu (DE_sym _ _ iu))|].
  refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PB _ _ (rd_beta _ _ _ _ _ _) (DE_sym _ _ iu) r0);
    apply ev_proper; assumption.
Qed.

Lemma TmR_app Γ g A B f f' a a' : SkTm Γ (tProd g A B) f -> SkTm Γ (tProd g A B) f' ->
  SkTm Γ A a -> SkTm Γ A a' ->
  TmR Γ (tProd g A B) f f' -> TmR Γ A a a' -> TmR Γ B[a..] (tApp g f a) (tApp g f' a').
Proof.
  intros hf hf' ha ha' Hf Ha σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (proj1 (RD_Pi _ _ _ _ _ _ _ _ _ (sk_at _ _ _ _ _ hf hg sk) (sk_at _ _ _ _ _ hf' hg' sk'))
    (Hf _ _ _ _ HE)) as h.
  specialize (h _ _ _ _ (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') (sk_at _ _ _ _ _ ha hg sk)
    (sk_at _ _ _ _ _ ha' hg' sk') (Ha _ _ _ _ HE)).
  rewrite (esk_subst' B (a..)) by (apply sk_free_scons; [exact (proj1 ha)|exact sk_free_ids]).
  eapply RD_tr_inv; [apply RT_inst1; [exact (proj1 ha)|exact hg]|exact (ev_proper _ _ _ hg)|
    exact (ev_proper _ _ _ hg')|exact h].
Qed.

Lemma TmR_beta Γ g g' A B t a : VCtx Γ -> TyV Γ B[a..] -> SkTm (Γ,, A) B t -> SkTm Γ A a ->
  SubV Γ (a..) (Γ,, A) -> TmR (Γ,, A) B t t ->
  TmR Γ B[a..] (tApp g (tLambda g' A t) a) t[a..].
Proof.
  intros V VB ht ha hτ H.
  pose proof (TmR_subst _ _ _ _ _ _ hτ H) as H'; change (TmR Γ B[a..] t[a..] t[a..]) in H'.
  intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (H' _ _ _ _ HE) as r.
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ (TyV_per _ _ _ _ _ _ V VB HE) _ _ _ _ r);
    [apply ev_proper, hg|apply ev_proper, hg'| |].
  - rewrite inst1_subst; apply rd_beta.
  - eapply DE_trans; [apply ev_inst1; [exact (proj1 ha)|exact hg]|].
    apply DE_sym; change (ev (tApp g (tLambda g' A t) a) σ ξ) with (dapp (ev (tLambda g' A t) σ ξ) a[σ] (ev a σ ξ)).
    apply lam_info with (kb := esk B); [exact hg|exact (ev_proper _ _ _ hg)|exact (sk_at _ _ _ _ _ ha hg sk)| |].
    + apply (sk_at _ _ _ _ _ ht); [apply good_dflt, hg|apply sk_scons; [exact sk|reflexivity]].
    + apply (sk_at _ _ _ _ _ ht); [apply good_scons; [exact hg|exact (ev_proper _ _ _ hg)]|].
      apply sk_scons; [exact sk|exact (sk_at _ _ _ _ _ ha hg sk)].
Qed.

Lemma TmR_eta Γ g A B f : TyV (Γ,, A) B -> SkTm Γ (tProd g A B) f ->
  TmR Γ (tProd g A B) f f -> TmR Γ (tProd g A B) (tLambda g A (eta_expand g f)) f.
Proof.
  intros VB hf H σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (sb : forall a0 d0, DE d0 d0 -> projT1 (ev (eta_expand g f) (a0 .: σ) (d0 .: ξ)) = esk B).
  { intros a0 d0 h0; cbn [ev]; apply (dapp_sk' _ _ _ (esk A)).
    rewrite (ev_sk_ren1 _ _ _ _ _ hg); exact (sk_at _ _ _ _ _ hf hg sk). }
  assert (eb : forall a0 d0, DE d0 d0 -> DE (ev (eta_expand g f) (a0 .: σ) (d0 .: ξ)) (dapp (ev f σ ξ) a0 d0)).
  { intros a0 d0 h0; cbn [ev]; apply dapp_DE; [|exact h0].
    eapply DE_trans; [apply (ev_ren f ↑ (a0 .: σ) (d0 .: ξ)), good_scons; assumption|].
    apply ev_ext; intros x; [reflexivity|apply hg]. }
  apply RD_Pi; [rewrite (lam_sk _ _ _ _ _ (esk B)); [reflexivity|apply sb; apply DE_existT, dflt_SE]|
    exact (sk_at _ _ _ _ _ hf hg' sk')|].
  intros a da a' da' hd hd' ea ea' r.
  pose proof (ER_cons _ _ _ _ _ _ _ _ _ _ HE hd hd' ea ea' r) as HE'.
  pose proof (proj1 (RD_Pi _ _ _ _ _ _ _ _ _ (sk_at _ _ _ _ _ hf hg sk) (sk_at _ _ _ _ _ hf hg' sk'))
    (H _ _ _ _ HE)) as h.
  specialize (h a da a' da' hd hd' ea ea' r).
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ (proj1 (VB _ _ _ _ HE')) _ _ _ _ h).
  - apply dapp_DE; [apply ev_proper, hg|exact hd].
  - apply dapp_DE; [apply ev_proper, hg'|exact hd'].
  - assert (e : (eta_expand g f)[a .: σ] = tApp g f[σ] a) by (now asimpl).
    pose proof (rd_beta g g A (eta_expand g f) a σ) as hr; rewrite e in hr; exact hr.
  - apply DE_sym; eapply DE_trans; [|apply eb, hd].
    apply lam_info with (kb := esk B); [exact hg|exact hd|exact ea| |apply sb, hd].
    apply sb, DE_existT, dflt_SE.
Qed.

(** ** Dependent pairs *)

Lemma dfst_dpair ka kb x y : projT1 x = ka -> DE x x -> DE (dfst (dpair ka kb x y)) x.
Proof.
  intros e hx; unfold dpair; destruct (andb (isN ka) (isN kb)) eqn:h.
  - apply andb_prop in h as [h1 _]; apply isN_true in h1; rewrite h1 in e.
    rewrite (D_eta _ x e); cbn; apply DE_existT; exact I.
  - cbn [dfst fst]; apply DE_sym, DE_eta; assumption.
Qed.

Lemma dsnd_dpair ka kb x y : projT1 y = kb -> DE y y -> DE (dsnd (dpair ka kb x y)) y.
Proof.
  intros e hy; unfold dpair; destruct (andb (isN ka) (isN kb)) eqn:h.
  - apply andb_prop in h as [_ h2]; apply isN_true in h2; rewrite h2 in e.
    rewrite (D_eta _ y e); cbn; apply DE_existT; exact I.
  - cbn [dsnd snd]; apply DE_sym, DE_eta; assumption.
Qed.

Lemma rd_fst g g' A B a b : rd (tFst g (tPair g' A B a b)) a.
Proof. eapply rd_step; [exact (@fstPair g' g A B a b)|apply rd_refl]. Qed.

Lemma rd_snd g g' A B a b : rd (tSnd g (tPair g' A B a b)) b.
Proof. eapply rd_step; [exact (@sndPair g' g A B a b)|apply rd_refl]. Qed.

Lemma TmR_fst Γ g A B p p' : SkTm Γ (tSig g A B) p -> SkTm Γ (tSig g A B) p' ->
  TmR Γ (tSig g A B) p p' -> TmR Γ A (tFst g p) (tFst g p').
Proof.
  intros hp hp' H σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  exact (proj1 (proj1 (RD_Sig _ _ _ _ _ _ _ _ _ (sk_at _ _ _ _ _ hp hg sk) (sk_at _ _ _ _ _ hp' hg' sk'))
    (H _ _ _ _ HE))).
Qed.

Lemma TmR_snd Γ g A B p p' : SkTm Γ (tSig g A B) p -> SkTm Γ (tSig g A B) p' ->
  TmR Γ (tSig g A B) p p' -> TmR Γ B[(tFst g p)..] (tSnd g p) (tSnd g p').
Proof.
  intros hp hp' H σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (proj2 (proj1 (RD_Sig _ _ _ _ _ _ _ _ _ (sk_at _ _ _ _ _ hp hg sk) (sk_at _ _ _ _ _ hp' hg' sk'))
    (H _ _ _ _ HE))) as h.
  rewrite (esk_subst' B ((tFst g p)..)) by (apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  eapply RD_tr_inv; [apply RT_inst1; [reflexivity|exact hg]|exact (ev_proper _ _ _ hg)|
    exact (ev_proper _ _ _ hg')|exact h].
Qed.

Lemma TmR_pair Γ g A A' A'' B B' B'' a a' b b' : VCtx Γ -> TyV Γ A -> TyV (Γ,, A) B ->
  esk A' = esk A -> esk A'' = esk A -> esk B' = esk B -> esk B'' = esk B ->
  SkTm Γ A a -> SkTm Γ A a' -> SkTm Γ B[a..] b -> SkTm Γ B[a..] b' ->
  TmR Γ A a a' -> TmR Γ B[a..] b b' -> TmR Γ (tSig g A B) (tPair g A' B' a b) (tPair g A'' B'' a' b').
Proof.
  intros V VA VB eA' eA'' eB' eB'' ha ha' hb hb' Ha Hb σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  assert (eb : esk B[a..] = esk B) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 ha)|exact sk_free_ids]).
  assert (sb : forall σ0 ξ0, GoodEnv ξ0 -> SkEnv Γ ξ0 -> forall w, SkTm Γ B[a..] w -> projT1 (ev w σ0 ξ0) = esk B).
  { intros σ0 ξ0 g0 s0 w hw; rewrite <- eb; exact (sk_at _ _ _ _ _ hw g0 s0). }
  apply RD_Sig; [cbn [ev]; rewrite dpair_sk; congruence|cbn [ev]; rewrite dpair_sk; congruence|].
  pose proof (ev_proper a σ ξ hg) as da; pose proof (ev_proper b σ ξ hg) as db.
  pose proof (ev_proper a' σ' ξ' hg') as da'; pose proof (ev_proper b' σ' ξ' hg') as db'.
  assert (fl : DE (dfst (ev (tPair g A' B' a b) σ ξ)) (ev a σ ξ)).
  { cbn [ev]; apply dfst_dpair; [rewrite eA'; exact (sk_at _ _ _ _ _ ha hg sk)|exact da]. }
  assert (fr : DE (dfst (ev (tPair g A'' B'' a' b') σ' ξ')) (ev a' σ' ξ')).
  { cbn [ev]; apply dfst_dpair; [rewrite eA''; exact (sk_at _ _ _ _ _ ha' hg' sk')|exact da']. }
  assert (sl : DE (dsnd (ev (tPair g A' B' a b) σ ξ)) (ev b σ ξ)).
  { cbn [ev]; apply dsnd_dpair; [rewrite eB'; exact (sb _ _ hg sk _ hb)|exact db]. }
  assert (sr : DE (dsnd (ev (tPair g A'' B'' a' b') σ' ξ')) (ev b' σ' ξ')).
  { cbn [ev]; apply dsnd_dpair; [rewrite eB''; exact (sb _ _ hg' sk' _ hb')|exact db']. }
  pose proof (TyV_per _ _ _ _ _ _ V VA HE) as PA.
  assert (r1 : RD (esk A) A σ ξ (tFst g (tPair g A' B' a b)[σ]) (dfst (ev (tPair g A' B' a b) σ ξ))
                 (tFst g (tPair g A'' B'' a' b')[σ']) (dfst (ev (tPair g A'' B'' a' b') σ' ξ'))).
  { refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PA da (DE_l _ _ fr) (rd_fst _ _ _ _ _ _) (DE_sym _ _ fl) _).
    exact (RD_exp_r _ _ _ _ _ _ _ _ _ _ PA da da' (rd_fst _ _ _ _ _ _) (DE_sym _ _ fr) (Ha _ _ _ _ HE)). }
  split; [exact r1|].
  (* the second components, at the first projection *)
  assert (rA : RD (esk A) A σ ξ (tFst g (tPair g A' B' a b)[σ]) (dfst (ev (tPair g A' B' a b) σ ξ)) a[σ] (ev a σ ξ)).
  { refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PA da da (rd_fst _ _ _ _ _ _) (DE_sym _ _ fl) _).
    exact (TmR_refl_l _ _ _ _ V VA Ha _ _ _ _ HL). }
  assert (HB : ER (Γ,, A) (tFst g (tPair g A' B' a b)[σ] .: σ) (dfst (ev (tPair g A' B' a b) σ ξ) .: ξ)
                 (a[σ] .: σ) (ev a σ ξ .: ξ)).
  { apply ER_cons; [exact HL|exact (DE_l _ _ fl)|exact da| |exact (sk_at _ _ _ _ _ ha hg sk)|exact rA].
    rewrite (proj1 fl); exact (sk_at _ _ _ _ _ ha hg sk). }
  destruct (VB _ _ _ _ HB) as (PB&_&SB).
  pose proof (Hb _ _ _ _ HE) as rb; rewrite eb in rb.
  eapply RD_tr_inv in rb; [|eapply SE_trans; [exact SB|apply SE_sym, RT_inst1; [exact (proj1 ha)|exact hg]]|exact db|exact db'].
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PB db (DE_l _ _ sr) (rd_snd _ _ _ _ _ _) (DE_sym _ _ sl) _).
  exact (RD_exp_r _ _ _ _ _ _ _ _ _ _ PB db db' (rd_snd _ _ _ _ _ _) (DE_sym _ _ sr) rb).
Qed.

Lemma TmR_fst_beta Γ g g' A B a b : VCtx Γ -> TyV Γ A -> SkTm Γ A a ->
  TmR Γ A a a -> TmR Γ A (tFst g (tPair g' A B a b)) a.
Proof.
  intros V VA ha Ha σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (fl : DE (dfst (ev (tPair g' A B a b) σ ξ)) (ev a σ ξ)).
  { cbn [ev]; apply dfst_dpair; [exact (sk_at _ _ _ _ _ ha hg sk)|exact (ev_proper _ _ _ hg)]. }
  exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ (TyV_per _ _ _ _ _ _ V VA HE) (ev_proper _ _ _ hg) (ev_proper _ _ _ hg')
    (rd_fst _ _ _ _ _ _) (DE_sym _ _ fl) (Ha _ _ _ _ HE)).
Qed.

Lemma TmR_snd_beta Γ g g' A B a b : VCtx Γ -> TyV Γ A -> TyV (Γ,, A) B -> SkTm Γ A a -> SkTm Γ B[a..] b ->
  TmR Γ A a a -> TmR Γ B[a..] b b ->
  TmR Γ B[(tFst g (tPair g' A B a b))..] (tSnd g (tPair g' A B a b)) b.
Proof.
  intros V VA VB ha hb Ha Hb σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  assert (eb : esk B[a..] = esk B) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 ha)|exact sk_free_ids]).
  assert (ef : esk B[(tFst g (tPair g' A B a b))..] = esk B) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  rewrite ef.
  pose proof (ev_proper a σ ξ hg) as da; pose proof (ev_proper b σ ξ hg) as db; pose proof (ev_proper b σ' ξ' hg') as db'.
  assert (fl : DE (dfst (ev (tPair g' A B a b) σ ξ)) (ev a σ ξ)).
  { cbn [ev]; apply dfst_dpair; [exact (sk_at _ _ _ _ _ ha hg sk)|exact da]. }
  assert (sl : DE (dsnd (ev (tPair g' A B a b) σ ξ)) (ev b σ ξ)).
  { cbn [ev]; apply dsnd_dpair; [rewrite <- eb; exact (sk_at _ _ _ _ _ hb hg sk)|exact db]. }
  pose proof (TyV_per _ _ _ _ _ _ V VA HE) as PA.
  assert (rA : RD (esk A) A σ ξ (tFst g (tPair g' A B a b)[σ]) (dfst (ev (tPair g' A B a b) σ ξ)) a[σ] (ev a σ ξ)).
  { refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PA da da (rd_fst _ _ _ _ _ _) (DE_sym _ _ fl) _).
    exact (Ha _ _ _ _ HL). }
  assert (HB : ER (Γ,, A) (tFst g (tPair g' A B a b)[σ] .: σ) (dfst (ev (tPair g' A B a b) σ ξ) .: ξ)
                 (a[σ] .: σ) (ev a σ ξ .: ξ)).
  { apply ER_cons; [exact HL|exact (DE_l _ _ fl)|exact da| |exact (sk_at _ _ _ _ _ ha hg sk)|exact rA].
    rewrite (proj1 fl); exact (sk_at _ _ _ _ _ ha hg sk). }
  destruct (VB _ _ _ _ HB) as (PB&_&SB).
  pose proof (Hb _ _ _ _ HE) as rb; rewrite eb in rb.
  eapply RD_tr_inv in rb; [|eapply SE_trans; [exact SB|apply SE_sym, RT_inst1; [exact (proj1 ha)|exact hg]]|exact db|exact db'].
  eapply RD_tr_inv; [apply RT_inst1; [reflexivity|exact hg]|exact (ev_proper _ _ _ hg)|exact db'|].
  exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PB db db' (rd_snd _ _ _ _ _ _) (DE_sym _ _ sl) rb).
Qed.

Lemma TmR_pair_eta Γ g A B p : VCtx Γ -> TyV Γ A -> TyV (Γ,, A) B -> SkTm Γ (tSig g A B) p ->
  TmR Γ (tSig g A B) p p -> TmR Γ (tSig g A B) (tPair g A B (tFst g p) (tSnd g p)) p.
Proof.
  intros V VA VB hp H σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (sk_at _ _ _ σ ξ hp hg sk) as kp; pose proof (sk_at _ _ _ σ' ξ' hp hg' sk') as kp'.
  destruct (proj1 (RD_Sig g A B σ ξ _ _ _ _ kp kp') (H _ _ _ _ HE)) as [h1 h2].
  destruct (proj1 (RD_Sig g A B σ ξ _ _ _ _ kp kp) (H _ _ _ _ HL)) as [l1 _].
  pose proof (ev_proper p σ ξ hg) as dp; pose proof (ev_proper p σ' ξ' hg') as dp'.
  assert (fl : DE (dfst (ev (tPair g A B (tFst g p) (tSnd g p)) σ ξ)) (dfst (ev p σ ξ))).
  { cbn [ev]; apply dfst_dpair; [exact (dfst_sk' _ _ _ kp)|exact (dfst_DE _ _ dp)]. }
  assert (sl : DE (dsnd (ev (tPair g A B (tFst g p) (tSnd g p)) σ ξ)) (dsnd (ev p σ ξ))).
  { cbn [ev]; apply dsnd_dpair; [exact (dsnd_sk' _ _ _ kp)|exact (dsnd_DE _ _ dp)]. }
  apply RD_Sig; [cbn [ev]; apply dpair_sk|exact kp'|].
  pose proof (TyV_per _ _ _ _ _ _ V VA HE) as PA.
  split.
  - exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PA (dfst_DE _ _ dp) (dfst_DE _ _ dp') (rd_fst _ _ _ _ _ _) (DE_sym _ _ fl) h1).
  - assert (rA : RD (esk A) A σ ξ (tFst g (tPair g A B (tFst g p) (tSnd g p))[σ])
                   (dfst (ev (tPair g A B (tFst g p) (tSnd g p)) σ ξ)) (tFst g p[σ]) (dfst (ev p σ ξ))).
    { exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PA (dfst_DE _ _ dp) (dfst_DE _ _ dp) (rd_fst _ _ _ _ _ _) (DE_sym _ _ fl) l1). }
    assert (HB : ER (Γ,, A) (tFst g (tPair g A B (tFst g p) (tSnd g p))[σ] .: σ)
                   (dfst (ev (tPair g A B (tFst g p) (tSnd g p)) σ ξ) .: ξ) (tFst g p[σ] .: σ) (dfst (ev p σ ξ) .: ξ)).
    { apply ER_cons; [exact HL|exact (DE_l _ _ fl)|exact (dfst_DE _ _ dp)| |exact (dfst_sk' _ _ _ kp)|exact rA].
      rewrite (proj1 fl); exact (dfst_sk' _ _ _ kp). }
    destruct (VB _ _ _ _ HB) as (PB&_&SB).
    eapply RD_tr_inv in h2; [|exact SB|exact (dsnd_DE _ _ dp)|exact (dsnd_DE _ _ dp')].
    exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PB (dsnd_DE _ _ dp) (dsnd_DE _ _ dp') (rd_snd _ _ _ _ _ _) (DE_sym _ _ sl) h2).
Qed.

(** ** Natural numbers *)

Lemma DE_kN d : projT1 d = kN -> DE d dN.
Proof. intros e; rewrite (D_eta _ d e); apply DE_existT; exact I. Qed.

Lemma TmR_zero Γ : TmR Γ tNat tZero tZero.
Proof. intros σ ξ σ' ξ' _; apply RD_Nat, natR0; apply rd_refl. Qed.

Lemma TmR_succ Γ n n' : TmR Γ tNat n n' -> TmR Γ tNat (tSucc n) (tSucc n').
Proof.
  intros H σ ξ σ' ξ' HE; apply RD_Nat.
  refine (natRS _ _ n[σ] n'[σ'] (rd_refl _) (rd_refl _) _).
  exact (proj1 (RD_Nat _ _ _ _ _ _) (H _ _ _ _ HE)).
Qed.

Lemma NatR_refl_l t u : NatR t u -> NatR t t.
Proof. intros h; exact (NatR_trans _ _ _ h (NatR_sym _ _ h)). Qed.

Lemma NatIter_det {k} (z : Sem k) st t v v' : NatIter z st t v -> NatIter z st t v' -> v = v'.
Proof.
  intros h; induction h as [t r|t t1 w r h IH] in v' |- *; intros h'; inversion h'; subst.
  - reflexivity.
  - exfalso; eapply rd_zero_succ; eassumption.
  - exfalso; eapply rd_zero_succ; eassumption.
  - match goal with r1 : rd t (tSucc ?a), r2 : rd t (tSucc ?b) |- _ =>
      pose proof (rd_succ_inj _ _ _ r1 r2) as ee end; subst.
    f_equal; apply IH; assumption.
Qed.

Lemma rd_natElim gp gq P hz hs m m' : rd m m' -> rd (tNatElim gp gq P hz hs m) (tNatElim gp gq P hz hs m').
Proof. intros [r]; constructor; apply redalg_natElim, r. Qed.

Lemma rd_natElim_zero gp gq P hz hs m : rd m tZero -> rd (tNatElim gp gq P hz hs m) hz.
Proof. intros r; eapply rd_trans; [apply rd_natElim, r|eapply rd_step; [exact (@natElimZero gp gq P hz hs)|apply rd_refl]]. Qed.

Lemma rd_natElim_succ gp gq P hz hs m m1 : rd m (tSucc m1) ->
  rd (tNatElim gp gq P hz hs m) (tApp gq (tApp gp hs m1) (tNatElim gp gq P hz hs m1)).
Proof. intros r; eapply rd_trans; [apply rd_natElim, r|eapply rd_step; [exact (@natElimSucc gp gq P hz hs m1)|apply rd_refl]]. Qed.

Definition NE_z k hz σ ξ : Sem k := as_ k (ev hz σ ξ).
Definition NE_st k gp gq P hz hs σ ξ : term -> Sem k -> Sem k :=
  fun t1 w => as_ k (dapp (dapp (ev hs σ ξ) t1 dN)
    (tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] t1) (existT Sem k w)).

Lemma ev_natElim_DE k gp gq P hz hs n σ ξ w : esk P = k ->
  NatIter (NE_z k hz σ ξ) (NE_st k gp gq P hz hs σ ξ) n[σ] w -> SE k w w ->
  DE (ev (tNatElim gp gq P hz hs n) σ ξ) (existT Sem k w).
Proof.
  intros e i sw; subst k; cbn [ev]; apply DE_existT, selR_single; [|exact sw].
  intros v; split; [intros h; exact (NatIter_det _ _ _ _ _ h i)|intros ->; exact i].
Qed.

(** The step type [P[S x/x]] under the binder of the hypothesis. *)
Lemma RT_succ_step k P a m σ ξ d : GoodEnv ξ -> DE d d ->
  SE (kT k) (RT k (P[tSucc (tRel 0)]⇑)⟨↑⟩ (a .: (m .: σ)) (d .: (dN .: ξ))) (RT k P (tSucc m .: σ) (dN .: ξ)).
Proof.
  intros hg hd.
  assert (hg1 : GoodEnv (dN .: ξ)) by (apply good_scons; [exact hg|exact dN_DE]).
  eapply SE_trans; [apply RT_ren, good_scons; [exact hg1|exact hd]|].
  eapply SE_trans; [apply (RT_DE _ _ _ _ (m .: σ) (dN .: ξ)); intros x; [reflexivity|apply hg1]|].
  eapply SE_trans; [apply RT_subst; [|exact hg1]|].
  - apply sk_free_scons; [reflexivity|intros x; reflexivity].
  - apply RT_DE; intros [|x]; [reflexivity|reflexivity|exact dN_DE|apply hg].
Qed.

Lemma natElim_iter Γ gp gq P P' hz hz' hs hs' σ ξ σ' ξ' :
  VCtx Γ -> TyV (Γ,, tNat) P -> SkTm Γ (elimSuccHypTy gp gq P) hs -> SkTm Γ (elimSuccHypTy gp gq P) hs' ->
  ER Γ σ ξ σ' ξ' -> projT1 (ev hz σ ξ) = esk P -> projT1 (ev hz' σ' ξ') = esk P ->
  RD (esk P) P[tZero..] σ ξ hz[σ] (ev hz σ ξ) hz'[σ'] (ev hz' σ' ξ') ->
  RD (esk (elimSuccHypTy gp gq P)) (elimSuccHypTy gp gq P) σ ξ hs[σ] (ev hs σ ξ) hs'[σ'] (ev hs' σ' ξ') ->
  forall m m', NatR m m' -> exists w w',
    NatIter (NE_z (esk P) hz σ ξ) (NE_st (esk P) gp gq P hz hs σ ξ) m w /\
    NatIter (NE_z (esk P) hz' σ' ξ') (NE_st (esk P) gp gq P' hz' hs' σ' ξ') m' w' /\
    SE (esk P) w w /\ SE (esk P) w' w' /\
    RD (esk P) P (m .: σ) (dN .: ξ) (tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] m) (existT Sem (esk P) w)
      (tNatElim gp gq P'[up_term_term σ'] hz'[σ'] hs'[σ'] m') (existT Sem (esk P) w').
Proof.
  intros V VP ks ks' HE ez ez' Hz Hs.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  assert (EN : forall m1 m2, NatR m1 m2 -> ER (Γ,, tNat) (m1 .: σ) (dN .: ξ) (m2 .: σ) (dN .: ξ)).
  { intros m1 m2 h; apply (ER_cons _ tNat _ _ _ _ _ _ _ _ HL dN_DE dN_DE eq_refl eq_refl), RD_Nat, h. }
  assert (dz : DE (ev hz σ ξ) (existT Sem (esk P) (NE_z (esk P) hz σ ξ))) by
    (unfold NE_z; rewrite <- (D_eta _ _ ez); apply ev_proper, hg).
  assert (dz' : DE (ev hz' σ' ξ') (existT Sem (esk P) (NE_z (esk P) hz' σ' ξ'))) by
    (unfold NE_z; rewrite <- (D_eta _ _ ez'); apply ev_proper, hg').
  assert (ss : projT1 (ev hs σ ξ) = mkA kN (mkA (esk P) (esk (P[tSucc (tRel 0)]⇑)⟨↑⟩))) by
    exact (sk_at _ _ _ σ ξ ks hg sk).
  assert (ss' : projT1 (ev hs' σ' ξ') = mkA kN (mkA (esk P) (esk (P[tSucc (tRel 0)]⇑)⟨↑⟩))) by
    exact (sk_at _ _ _ σ' ξ' ks' hg' sk').
  assert (eQ : esk (P[tSucc (tRel 0)]⇑)⟨↑⟩ = esk P).
  { rewrite esk_ren'; apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]. }
  induction 1 as [m m' r r'|m m' m1 m1' r r' H IH].
  - exists (NE_z (esk P) hz σ ξ), (NE_z (esk P) hz' σ' ξ').
    split; [apply ni_zero, r|split; [apply ni_zero, r'|]].
    split; [apply DE_as, ev_proper, hg|split; [apply DE_as, ev_proper, hg'|]].
    destruct (VP _ _ _ _ (EN _ _ (natR0 _ _ (rd_refl _) r))) as (_&_&S0).
    destruct (VP _ _ _ _ (EN _ _ (NatR_refl_l _ _ (natR0 _ _ r r')))) as (PM&_&_).
    pose proof Hz as h0.
    eapply RD_tr in h0; [|apply RT_inst1; [reflexivity|exact hg]|exact dz|exact dz'].
    eapply RD_tr in h0; [|exact S0|apply DE_existT, DE_as, ev_proper, hg|apply DE_existT, DE_as, ev_proper, hg'].
    refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PM _ _ (rd_natElim_zero _ _ _ _ _ _ r') _ _);
      [apply DE_existT, DE_as, ev_proper, hg|apply DE_existT, DE_as, ev_proper, hg'|apply DE_existT, DE_as, ev_proper, hg'|].
    exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PM (DE_existT _ _ _ (DE_as _ _ _ (ev_proper _ _ _ hg)))
      (DE_existT _ _ _ (DE_as _ _ _ (ev_proper _ _ _ hg'))) (rd_natElim_zero _ _ _ _ _ _ r)
      (DE_existT _ _ _ (DE_as _ _ _ (ev_proper _ _ _ hg))) h0).
  - destruct IH as (w1&w1'&i1&i1'&sw1&sw1'&r1).
    set (E1 := tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] m1) in *.
    set (E1' := tNatElim gp gq P'[up_term_term σ'] hz'[σ'] hs'[σ'] m1') in *.
    set (D1 := dapp (dapp (ev hs σ ξ) m1 dN) E1 (existT Sem (esk P) w1)).
    set (D1' := dapp (dapp (ev hs' σ' ξ') m1' dN) E1' (existT Sem (esk P) w1')).
    assert (dd : DE D1 D1) by (apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact dN_DE]|apply DE_existT, sw1]).
    assert (dd' : DE D1' D1') by (apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg'|exact dN_DE]|apply DE_existT, sw1']).
    assert (k1 : projT1 D1 = esk P) by (rewrite <- eQ; apply (dapp_sk' _ _ _ (esk P)), (dapp_sk' _ _ _ kN), ss).
    assert (k1' : projT1 D1' = esk P) by (rewrite <- eQ; apply (dapp_sk' _ _ _ (esk P)), (dapp_sk' _ _ _ kN), ss').
    exists (as_ (esk P) D1), (as_ (esk P) D1').
    split; [exact (ni_succ _ _ _ _ _ r i1)|split; [exact (ni_succ _ _ _ _ _ r' i1')|]].
    split; [apply DE_as, dd|split; [apply DE_as, dd'|]].
    pose proof (proj1 (RD_Pi gp tNat (arr gq P P[tSucc (tRel 0)]⇑) σ ξ _ _ _ _ ss ss') Hs m1 dN m1' dN dN_DE dN_DE eq_refl eq_refl
      (proj2 (RD_Nat _ _ _ _ _ _) H)) as h1.
    pose proof (proj1 (RD_Pi gq P (P[tSucc (tRel 0)]⇑)⟨↑⟩ (m1 .: σ) (dN .: ξ) _ _ _ _ ((dapp_sk' _ _ _ kN _) ss) ((dapp_sk' _ _ _ kN _) ss')) h1
      E1 (existT Sem (esk P) w1) E1' (existT Sem (esk P) w1') (DE_existT _ _ _ sw1) (DE_existT _ _ _ sw1')
      eq_refl eq_refl r1) as h2.
    rewrite eQ in h2.
    eapply RD_tr in h2; [|apply RT_succ_step; [exact hg|apply DE_existT, sw1]|exact dd|exact dd'].
    destruct (VP _ _ _ _ (EN _ _ (natRS _ _ _ _ (rd_refl _) r (NatR_refl_l _ _ H)))) as (_&_&S1).
    destruct (VP _ _ _ _ (EN _ _ (NatR_refl_l _ _ (natRS _ _ _ _ r r' H)))) as (PM&_&_).
    eapply RD_tr in h2; [|exact S1|exact dd|exact dd'].
    assert (e1 : DE D1 (existT Sem (esk P) (as_ (esk P) D1))) by (rewrite <- (D_eta _ _ k1); exact dd).
    assert (e1' : DE D1' (existT Sem (esk P) (as_ (esk P) D1'))) by (rewrite <- (D_eta _ _ k1'); exact dd').
    refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PM _ _ (rd_natElim_succ _ _ _ _ _ _ _ r') _ _);
      [apply DE_existT, DE_as, dd|apply DE_existT, DE_as, dd'|apply DE_existT, DE_as, dd'|].
    refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PM _ _ (rd_natElim_succ _ _ _ _ _ _ _ r) _ _);
      [apply DE_existT, DE_as, dd|apply DE_existT, DE_as, dd'|apply DE_existT, DE_as, dd|].
    eapply RD_tr; [exact (proj1 PM)|exact e1|exact e1'|exact h2].
Qed.

Lemma TmR_natElim Γ gp gq P P' hz hz' hs hs' n n' :
  VCtx Γ -> TyV (Γ,, tNat) P -> esk P' = esk P ->
  SkTm Γ P[tZero..] hz -> SkTm Γ P[tZero..] hz' ->
  SkTm Γ (elimSuccHypTy gp gq P) hs -> SkTm Γ (elimSuccHypTy gp gq P) hs' -> SkTm Γ tNat n ->
  TmR Γ P[tZero..] hz hz' -> TmR Γ (elimSuccHypTy gp gq P) hs hs' -> TmR Γ tNat n n' ->
  TmR Γ P[n..] (tNatElim gp gq P hz hs n) (tNatElim gp gq P' hz' hs' n').
Proof.
  intros V VP eP khz khz' khs khs' kn Hz Hs Hn σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (e0 : esk P[tZero..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (en : esk P[n..] = esk P) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 kn)|exact sk_free_ids]).
  assert (ez : projT1 (ev hz σ ξ) = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ ξ khz hg sk)).
  assert (ez' : projT1 (ev hz' σ' ξ') = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ' ξ' khz' hg' sk')).
  pose proof (Hz _ _ _ _ HE) as rz; rewrite e0 in rz.
  destruct (natElim_iter Γ gp gq P P' hz hz' hs hs' σ ξ σ' ξ' V VP khs khs' HE ez ez' rz (Hs _ _ _ _ HE) _ _
    (proj1 (RD_Nat _ _ _ _ _ _) (Hn _ _ _ _ HE))) as (w&w'&i&i'&sw&sw'&r).
  rewrite en.
  eapply RD_tr_inv; [|exact (ev_natElim_DE _ _ _ _ _ _ _ _ _ _ eq_refl i sw)|
    exact (ev_natElim_DE _ _ _ _ _ _ _ _ _ _ eP i' sw')|exact r].
  eapply SE_trans; [apply RT_inst1; [exact (proj1 kn)|exact hg]|].
  apply RT_DE; intros [|x]; [reflexivity|reflexivity|apply DE_kN; exact (sk_at _ _ _ σ ξ kn hg sk)|apply hg].
Qed.

Lemma TmR_natElim_zero Γ gp gq P hz hs : VCtx Γ -> TyV Γ P[tZero..] -> SkTm Γ P[tZero..] hz ->
  TmR Γ P[tZero..] hz hz -> TmR Γ P[tZero..] (tNatElim gp gq P hz hs tZero) hz.
Proof.
  intros V VP khz Hz σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (e0 : esk P[tZero..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (ez : projT1 (ev hz σ ξ) = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ ξ khz hg sk)).
  assert (dz : DE (ev (tNatElim gp gq P hz hs tZero) σ ξ) (ev hz σ ξ)).
  { eapply DE_trans; [exact (ev_natElim_DE (esk P) gp gq P hz hs tZero σ ξ (NE_z (esk P) hz σ ξ) eq_refl
      (ni_zero _ _ _ (rd_refl _)) (DE_as _ _ _ (ev_proper _ _ _ hg)))|].
    unfold NE_z; rewrite <- (D_eta _ _ ez); apply ev_proper, hg. }
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ (TyV_per _ _ _ _ _ _ V VP HE) (ev_proper _ _ _ hg) (ev_proper _ _ _ hg')
    _ (DE_sym _ _ dz) (Hz _ _ _ _ HE)).
  exact (rd_natElim_zero _ _ _ _ _ _ (rd_refl _)).
Qed.

Lemma succ_hyp_app gp gq P hs hs' σ ξ σ' ξ' m m' a da a' da' : GoodEnv ξ -> GoodEnv ξ' ->
  projT1 (ev hs σ ξ) = esk (elimSuccHypTy gp gq P) -> projT1 (ev hs' σ' ξ') = esk (elimSuccHypTy gp gq P) ->
  RD (esk (elimSuccHypTy gp gq P)) (elimSuccHypTy gp gq P) σ ξ hs[σ] (ev hs σ ξ) hs'[σ'] (ev hs' σ' ξ') ->
  NatR m m' -> DE da da -> DE da' da' -> projT1 da = esk P -> projT1 da' = esk P ->
  RD (esk P) P (m .: σ) (dN .: ξ) a da a' da' ->
  RD (esk P) P (tSucc m .: σ) (dN .: ξ) (tApp gq (tApp gp hs[σ] m) a) (dapp (dapp (ev hs σ ξ) m dN) a da)
    (tApp gq (tApp gp hs'[σ'] m') a') (dapp (dapp (ev hs' σ' ξ') m' dN) a' da').
Proof.
  intros hg hg' ss ss' Hs H hd hd' ea ea' r.
  assert (eQ : esk (P[tSucc (tRel 0)]⇑)⟨↑⟩ = esk P).
  { rewrite esk_ren'; apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]. }
  pose proof (proj1 (RD_Pi gp tNat (arr gq P P[tSucc (tRel 0)]⇑) σ ξ _ _ _ _ ss ss') Hs m dN m' dN dN_DE dN_DE
    eq_refl eq_refl (proj2 (RD_Nat _ _ _ _ _ _) H)) as h1.
  pose proof (proj1 (RD_Pi gq P (P[tSucc (tRel 0)]⇑)⟨↑⟩ (m .: σ) (dN .: ξ) _ _ _ _
    ((dapp_sk' _ _ _ kN _) ss) ((dapp_sk' _ _ _ kN _) ss')) h1 a da a' da' hd hd' ea ea' r) as h2.
  rewrite eQ in h2.
  eapply RD_tr in h2; [exact h2|apply RT_succ_step; [exact hg|exact hd]| |].
  - apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact dN_DE]|exact hd].
  - apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg'|exact dN_DE]|exact hd'].
Qed.

Lemma TmR_natElim_succ Γ gp gq P hz hs n : VCtx Γ -> TyV (Γ,, tNat) P -> TyV Γ P[(tSucc n)..] ->
  SkTm Γ P[tZero..] hz -> SkTm Γ (elimSuccHypTy gp gq P) hs -> SkTm Γ tNat n ->
  TmR Γ P[tZero..] hz hz -> TmR Γ (elimSuccHypTy gp gq P) hs hs -> TmR Γ tNat n n ->
  TmR Γ P[(tSucc n)..] (tNatElim gp gq P hz hs (tSucc n)) (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n)).
Proof.
  intros V VP VS khz khs kn Hz Hs Hn σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  assert (e0 : esk P[tZero..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (en : esk P[n..] = esk P) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 kn)|exact sk_free_ids]).
  assert (es : esk P[(tSucc n)..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (ez : projT1 (ev hz σ ξ) = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ ξ khz hg sk)).
  pose proof (TmR_natElim Γ gp gq P P hz hz hs hs n n V VP eq_refl khz khz khs khs kn Hz Hs Hn _ _ _ _ HE) as rE.
  rewrite en in rE.
  eapply RD_tr in rE; [|eapply SE_trans; [apply RT_inst1; [exact (proj1 kn)|exact hg]|apply (RT_DE _ _ _ _ (n[σ] .: σ) (dN .: ξ)); intros [|x];
    [reflexivity|reflexivity|apply DE_kN; exact (sk_at _ _ _ σ ξ kn hg sk)|apply hg]]|
    apply ev_proper, hg|apply ev_proper, hg'].
  pose proof (succ_hyp_app gp gq P hs hs σ ξ σ' ξ' n[σ] n[σ'] (tNatElim gp gq P hz hs n)[σ]
    (ev (tNatElim gp gq P hz hs n) σ ξ) (tNatElim gp gq P hz hs n)[σ'] (ev (tNatElim gp gq P hz hs n) σ' ξ') hg hg' (sk_at _ _ _ σ ξ khs hg sk)
    (sk_at _ _ _ σ' ξ' khs hg' sk') (Hs _ _ _ _ HE) (proj1 (RD_Nat _ _ _ _ _ _) (Hn _ _ _ _ HE))
    (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') eq_refl eq_refl rE) as sh.
  pose proof (TyV_per _ _ _ _ _ _ V VS HE) as PS; rewrite es in PS |- *.
  assert (dR : forall σ0 ξ0, GoodEnv ξ0 -> SkEnv Γ ξ0 ->
    DE (ev (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n)) σ0 ξ0)
       (dapp (dapp (ev hs σ0 ξ0) n[σ0] dN) (tNatElim gp gq P hz hs n)[σ0] (ev (tNatElim gp gq P hz hs n) σ0 ξ0))).
  { intros σ0 ξ0 h0 s0; cbn [ev]; apply dapp_DE; [apply dapp_DE; [apply ev_proper, h0|]|exact (ev_proper (tNatElim gp gq P hz hs n) σ0 ξ0 h0)].
    apply DE_kN; exact (sk_at _ _ _ σ0 ξ0 kn h0 s0). }
  assert (rR : RD (esk P) P[(tSucc n)..] σ ξ (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n))[σ]
     (ev (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n)) σ ξ)
     (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n))[σ']
     (ev (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n)) σ' ξ')).
  { eapply RD_tr_inv; [apply RT_inst1; [reflexivity|exact hg]|apply dR; assumption|apply dR; assumption|exact sh]. }
  pose proof (proj1 (RD_Nat _ _ _ _ _ _) (Hn _ _ _ _ HL)) as hnn.
  pose proof (Hz _ _ _ _ HL) as rzL; rewrite e0 in rzL.
  destruct (natElim_iter Γ gp gq P P hz hz hs hs σ ξ σ ξ V VP khs khs HL ez ez rzL (Hs _ _ _ _ HL) _ _ hnn)
    as (w&_&i&_&sw&_&_).
  assert (dL : DE (ev (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n)) σ ξ)
                  (ev (tNatElim gp gq P hz hs (tSucc n)) σ ξ)).
  { eapply DE_trans; [apply dR; assumption|].
    assert (k1 : projT1 (dapp (dapp (ev hs σ ξ) n[σ] dN) (tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] n[σ])
      (existT Sem (esk P) w)) = esk P).
    { assert (eQ : esk (P[tSucc (tRel 0)]⇑)⟨↑⟩ = esk P).
      { rewrite esk_ren'; apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]. }
      etransitivity; [|exact eQ].
      apply (dapp_sk' _ _ _ (esk P)), (dapp_sk' _ _ _ kN); exact (sk_at _ _ _ σ ξ khs hg sk). }
    eapply DE_trans; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact dN_DE]|]|].
    - exact (ev_natElim_DE _ _ _ _ _ _ _ _ _ _ eq_refl i sw).
    - apply DE_sym; eapply DE_trans; [exact (ev_natElim_DE (esk P) gp gq P hz hs (tSucc n) σ ξ _ eq_refl
        (ni_succ _ _ _ _ _ (rd_refl _) i) (DE_as _ _ _ (dapp_DE _ _ _ _ _ (dapp_DE _ _ _ _ _ (ev_proper _ _ _ hg) dN_DE)
          (DE_existT _ _ _ sw))))|].
      unfold NE_st; rewrite <- (D_eta _ _ k1).
      apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact dN_DE]|apply DE_existT, sw]. }
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') _ dL rR).
  exact (rd_natElim_succ _ _ _ _ _ _ _ (rd_refl _)).
Qed.

(** ** The empty type *)

Lemma TmR_emptyElim Γ P P' e e' : TmR Γ tEmpty e e' -> TmR Γ P[e..] (tEmptyElim P e) (tEmptyElim P' e').
Proof. intros H σ ξ σ' ξ' HE; destruct (RD_Empty _ _ _ _ _ _ (H _ _ _ _ HE)). Qed.

(** ** Identity types *)

Lemma ev_wk1 t a σ ξ d : GoodEnv ξ -> DE (ev t⟨↑⟩ (a .: σ) (d .: ξ)) (ev t σ ξ).
Proof. intros hg; apply ev_ren_gen; intros x; [reflexivity|apply hg]. Qed.

Lemma RT_wk1 k A a σ ξ d : GoodEnv ξ -> SE (kT k) (RT k A⟨↑⟩ (a .: σ) (d .: ξ)) (RT k A σ ξ).
Proof. intros hg; apply DE_as, ev_wk1, hg. Qed.

Lemma rd_idElim_refl A x P hr y e A1 z : rd e (tRefl A1 z) -> rd (tIdElim A x P hr y e) hr.
Proof.
  intros [r]; eapply rd_trans; [constructor; exact (redalg_idElim (A := A) (x := x) (P := P) (hr := hr) (y := y) r)|].
  eapply rd_step; [exact (@idElimRefl A x P hr y A1 z)|apply rd_refl].
Qed.

Lemma ER_idctx Γ A x σ ξ a da b db r1 d1 r2 d2 : ER Γ σ ξ σ ξ ->
  DE da da -> DE db db -> projT1 da = esk A -> projT1 db = esk A -> RD (esk A) A σ ξ a da b db ->
  DE d1 d1 -> DE d2 d2 -> projT1 d1 = kN -> projT1 d2 = kN ->
  (exists A1 z, rd r1 (tRefl A1 z)) -> (exists A1 z, rd r2 (tRefl A1 z)) ->
  RD (esk A) A σ ξ x[σ] (ev x σ ξ) a da ->
  ER (Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0)) (r1 .: (a .: σ)) (d1 .: (da .: ξ)) (r2 .: (b .: σ)) (d2 .: (db .: ξ)).
Proof.
  intros HL hd hd' ea eb rab h1 h2 e1 e2 q1 q2 rx.
  destruct (ER_good _ _ _ _ _ HL) as [hg _].
  apply ER_cons; [apply ER_cons; assumption|assumption|assumption|exact e1|exact e2|].
  apply RD_Id; split; [exact q1|split; [exact q2|]].
  assert (ex : x⟨↑⟩[a .: σ] = x[σ]) by (now asimpl).
  rewrite ex, esk_ren'.
  eapply RD_tr_inv; [apply RT_wk1, hg|apply ev_wk1, hg|exact hd|exact rx].
Qed.

Lemma TmR_refl Γ A A' x x' : VCtx Γ -> TmR Γ A x x -> TmR Γ (tId A x x) (tRefl A x) (tRefl A' x').
Proof.
  intros V H σ ξ σ' ξ' HE; apply RD_Id.
  split; [exists A[σ], x[σ]; apply rd_refl|split; [exists A'[σ'], x'[σ']; apply rd_refl|]].
  exact (H _ _ _ _ (ER_refl_l _ _ _ _ _ V HE)).
Qed.

Lemma TmR_idElim Γ A A' x x' P P' hr hr' y y' e e' : VCtx Γ ->
  TyV (Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0)) P -> TyV Γ P[e .: y..] ->
  SkTm Γ A x -> SkTm Γ A y -> SkTm Γ (tId A x y) e ->
  TmR Γ A x x -> TmR Γ P[tRefl A x .: x..] hr hr' -> TmR Γ (tId A x y) e e' ->
  TmR Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
  intros V VP VS kx ky ke Hx Hr He σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  destruct (proj1 (RD_Id _ _ _ _ _ _ _ _ _) (He _ _ _ _ HE)) as (q1&[A2 [z2 q2]]&rxy).
  assert (e2 : esk P[tRefl A x .: x..] = esk P) by
    (apply esk_subst'; apply sk_free_scons; [reflexivity|apply sk_free_scons; [exact (proj1 kx)|exact sk_free_ids]]).
  assert (e3 : esk P[e .: y..] = esk P) by
    (apply esk_subst'; apply sk_free_scons; [exact (proj1 ke)|apply sk_free_scons; [exact (proj1 ky)|exact sk_free_ids]]).
  pose proof (Hr _ _ _ _ HE) as r; rewrite e2 in r.
  eapply RD_tr in r; [|apply RT_inst2; [exact (proj1 kx)|reflexivity|exact hg]|apply ev_proper, hg|apply ev_proper, hg'].
  assert (HI : ER (Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0)) ((tRefl A x)[σ] .: (x[σ] .: σ)) (dN .: (ev x σ ξ .: ξ))
                 (e[σ] .: (y[σ] .: σ)) (ev e σ ξ .: (ev y σ ξ .: ξ))).
  { apply ER_idctx; [exact HL|apply ev_proper, hg|apply ev_proper, hg|exact (sk_at _ _ _ _ _ kx hg sk)|
      exact (sk_at _ _ _ _ _ ky hg sk)|exact rxy|exact dN_DE|apply ev_proper, hg|reflexivity|
      exact (sk_at _ _ _ _ _ ke hg sk)|exists A[σ], x[σ]; apply rd_refl|exact q1|exact (Hx _ _ _ _ HL)]. }
  destruct (VP _ _ _ _ HI) as (_&_&SP).
  eapply RD_tr in r; [|exact SP|apply ev_proper, hg|apply ev_proper, hg'].
  pose proof (TyV_per _ _ _ _ _ _ V VS HE) as PS; rewrite e3 in PS |- *.
  assert (rS : RD (esk P) P[e .: y..] σ ξ hr[σ] (ev hr σ ξ) hr'[σ'] (ev hr' σ' ξ')).
  { eapply RD_tr_inv; [apply RT_inst2; [exact (proj1 ky)|exact (proj1 ke)|exact hg]|apply ev_proper, hg|
      apply ev_proper, hg'|exact r]. }
  destruct q1 as [A1 [z1 q1]].
  refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') (rd_idElim_refl _ _ _ _ _ _ _ _ q2)
    (ev_proper _ _ _ hg') _).
  exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') (rd_idElim_refl _ _ _ _ _ _ _ _ q1)
    (ev_proper _ _ _ hg) rS).
Qed.

Lemma TmR_idElim_refl Γ A x P hr y A' z : VCtx Γ -> TyV Γ A ->
  TyV (Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0)) P -> TyV Γ P[tRefl A' z .: y..] ->
  SkTm Γ A x -> SkTm Γ A y -> TmR Γ A x y -> TmR Γ P[tRefl A x .: x..] hr hr ->
  TmR Γ P[tRefl A' z .: y..] (tIdElim A x P hr y (tRefl A' z)) hr.
Proof.
  intros V VA VP VS kx ky Hxy Hr σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (TmR_refl_l _ _ _ _ V VA Hxy) as Hx.
  assert (e2 : esk P[tRefl A x .: x..] = esk P) by
    (apply esk_subst'; apply sk_free_scons; [reflexivity|apply sk_free_scons; [exact (proj1 kx)|exact sk_free_ids]]).
  assert (e3 : esk P[tRefl A' z .: y..] = esk P) by
    (apply esk_subst'; apply sk_free_scons; [reflexivity|apply sk_free_scons; [exact (proj1 ky)|exact sk_free_ids]]).
  pose proof (Hr _ _ _ _ HE) as r; rewrite e2 in r.
  eapply RD_tr in r; [|apply RT_inst2; [exact (proj1 kx)|reflexivity|exact hg]|apply ev_proper, hg|apply ev_proper, hg'].
  assert (HI : ER (Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0)) ((tRefl A x)[σ] .: (x[σ] .: σ)) (dN .: (ev x σ ξ .: ξ))
                 ((tRefl A' z)[σ] .: (y[σ] .: σ)) (dN .: (ev y σ ξ .: ξ))).
  { apply ER_idctx; [exact HL|apply ev_proper, hg|apply ev_proper, hg|exact (sk_at _ _ _ _ _ kx hg sk)|
      exact (sk_at _ _ _ _ _ ky hg sk)|exact (Hxy _ _ _ _ HL)|exact dN_DE|exact dN_DE|reflexivity|reflexivity|
      exists A[σ], x[σ]; apply rd_refl|exists A'[σ], z[σ]; apply rd_refl|exact (Hx _ _ _ _ HL)]. }
  destruct (VP _ _ _ _ HI) as (_&_&SP).
  eapply RD_tr in r; [|exact SP|apply ev_proper, hg|apply ev_proper, hg'].
  pose proof (TyV_per _ _ _ _ _ _ V VS HE) as PS; rewrite e3 in PS |- *.
  assert (rS : RD (esk P) P[tRefl A' z .: y..] σ ξ hr[σ] (ev hr σ ξ) hr[σ'] (ev hr σ' ξ')).
  { eapply RD_tr_inv; [apply RT_inst2; [exact (proj1 ky)|reflexivity|exact hg]|apply ev_proper, hg|
      apply ev_proper, hg'|exact r]. }
  exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg')
    (rd_idElim_refl _ _ _ _ _ _ _ _ (rd_refl _)) (ev_proper _ _ _ hg) rS).
Qed.

(** ** Weak dependent pairs *)

Lemma TmR_pairW Γ g A A' A'' B B' B'' a a' b b' : VCtx Γ ->
  esk A' = esk A -> esk A'' = esk A -> esk B' = esk B -> esk B'' = esk B ->
  SkTm Γ A a -> SkTm Γ A a' -> SkTm Γ B[a..] b -> SkTm Γ B[a..] b' ->
  TmR Γ A a a' -> TmR Γ B[a..] b b' -> TmR Γ (tSigW g A B) (tPairW g A' B' a b) (tPairW g A'' B'' a' b').
Proof.
  intros V eA' eA'' eB' eB'' ha ha' hb hb' Ha Hb σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (eb : esk B[a..] = esk B) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 ha)|exact sk_free_ids]).
  assert (sb : forall σ0 ξ0, GoodEnv ξ0 -> SkEnv Γ ξ0 -> forall w, SkTm Γ B[a..] w -> projT1 (ev w σ0 ξ0) = esk B).
  { intros σ0 ξ0 g0 s0 w hw; rewrite <- eb; exact (sk_at _ _ _ _ _ hw g0 s0). }
  pose proof (ev_proper a σ ξ hg) as da; pose proof (ev_proper b σ ξ hg) as db.
  pose proof (ev_proper a' σ' ξ' hg') as da'; pose proof (ev_proper b' σ' ξ' hg') as db'.
  assert (fl : DE (dfst (ev (tPairW g A' B' a b) σ ξ)) (ev a σ ξ)).
  { cbn [ev]; apply dfst_dpair; [rewrite eA'; exact (sk_at _ _ _ _ _ ha hg sk)|exact da]. }
  assert (fr : DE (dfst (ev (tPairW g A'' B'' a' b') σ' ξ')) (ev a' σ' ξ')).
  { cbn [ev]; apply dfst_dpair; [rewrite eA''; exact (sk_at _ _ _ _ _ ha' hg' sk')|exact da']. }
  assert (sl : DE (dsnd (ev (tPairW g A' B' a b) σ ξ)) (ev b σ ξ)).
  { cbn [ev]; apply dsnd_dpair; [rewrite eB'; exact (sb _ _ hg sk _ hb)|exact db]. }
  assert (sr : DE (dsnd (ev (tPairW g A'' B'' a' b') σ' ξ')) (ev b' σ' ξ')).
  { cbn [ev]; apply dsnd_dpair; [rewrite eB''; exact (sb _ _ hg' sk' _ hb')|exact db']. }
  apply RD_SigW; [cbn [ev]; rewrite dpair_sk; congruence|cbn [ev]; rewrite dpair_sk; congruence|].
  exists g, A'[σ], B'[up_term_term σ], a[σ], b[σ], g, A''[σ'], B''[up_term_term σ'], a'[σ'], b'[σ'].
  split; [exact (rd_refl _)|split; [exact (rd_refl _)|split]].
  - eapply RD_tr_inv; [exact (RT_DE _ _ _ _ σ ξ (fun _ => eq_refl) hg)|exact fl|exact fr|exact (Ha _ _ _ _ HE)].
  - pose proof (Hb _ _ _ _ HE) as rb; rewrite eb in rb.
    eapply RD_tr_inv; [|exact sl|exact sr|exact rb].
    eapply SE_trans; [apply (RT_DE _ _ _ _ (a[σ] .: σ) (ev a σ ξ .: ξ)); [intros x; reflexivity|intros [|x]; [exact fl|apply hg]]|].
    apply SE_sym, RT_inst1; [exact (proj1 ha)|exact hg].
Qed.

Lemma rd_prodRec r g C t u g1 A1 B1 a b : rd t (tPairW g1 A1 B1 a b) -> rd (tProdRec r g C t u) u[b .: a..].
Proof.
  intros [q]; eapply rd_trans; [constructor; exact (redalg_prodRec (r := r) (gr := g) (C := C) (u := u) q)|].
  eapply rd_step; [exact (@prodRecPairW r g g1 C A1 B1 a b u)|apply rd_refl].
Qed.

Lemma up2_inst u a b σ : u[up_term_term (up_term_term σ)][b .: a..] = u[b .: (a .: σ)].
Proof. now asimpl. Qed.

Lemma good_pair ξ d : GoodEnv ξ -> DE d d -> GoodEnv (dsnd d .: (dfst d .: ξ)).
Proof. intros hg hd; apply good_scons; [apply good_scons; [exact hg|apply dfst_DE, hd]|apply dsnd_DE, hd]. Qed.

Lemma ev_prodRec_DE r g C t u σ ξ g1 A1 B1 a b : GoodEnv ξ -> rd t[σ] (tPairW g1 A1 B1 a b) ->
  projT1 (ev u (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ))) = esk C ->
  DE (ev (tProdRec r g C t u) σ ξ) (ev u (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ))).
Proof.
  intros hg q k.
  pose proof (ev_proper u (b .: (a .: σ)) _ (good_pair _ _ hg (ev_proper t σ ξ hg))) as hu.
  apply (DE_trans _ (existT Sem (esk C) (as_ (esk C) (ev u (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ))))));
    [|rewrite <- (D_eta _ _ k); exact hu].
  cbn [ev]; apply DE_existT, selR_single; [|apply DE_as, hu].
  intros v; split.
  - intros (g2&A2&B2&a2&b2&q2&->); destruct (rd_pairW_inj _ _ _ _ _ _ _ _ _ _ _ q q2) as [<- <-]; reflexivity.
  - intros ->; exists g1, A1, B1, a, b; split; [exact q|reflexivity].
Qed.

Lemma prodRec_core Γ g A B C u u' t t' σ ξ σ' ξ' : VCtx Γ -> TyV Γ (tSigW g A B) -> TyV (Γ,, tSigW g A B) C ->
  SkTm Γ (tSigW g A B) t -> SkTm Γ (tSigW g A B) t' ->
  SkTm (Γ,, A,, B) (prodRecMotive g A B C) u -> SkTm (Γ,, A,, B) (prodRecMotive g A B C) u' ->
  TmR Γ (tSigW g A B) t t' -> TmR (Γ,, A,, B) (prodRecMotive g A B C) u u' -> ER Γ σ ξ σ' ξ' ->
  exists g1 A1 B1 a b g1' A1' B1' a' b',
    rd t[σ] (tPairW g1 A1 B1 a b) /\ rd t'[σ'] (tPairW g1' A1' B1' a' b') /\
    projT1 (ev u (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ))) = esk C /\
    projT1 (ev u' (b' .: (a' .: σ')) (dsnd (ev t' σ' ξ') .: (dfst (ev t' σ' ξ') .: ξ'))) = esk C /\
    RD (esk C) C (t[σ] .: σ) (ev t σ ξ .: ξ)
      u[b .: (a .: σ)] (ev u (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ)))
      u'[b' .: (a' .: σ')] (ev u' (b' .: (a' .: σ')) (dsnd (ev t' σ' ξ') .: (dfst (ev t' σ' ξ') .: ξ'))).
Proof.
  intros V VS VC kt kt' ku ku' Ht Hu HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (TmR_refl_l _ _ _ _ V VS Ht) as Htt.
  assert (st : projT1 (ev t σ ξ) = mkS (esk A) (esk B)) by exact (sk_at _ _ _ σ ξ kt hg sk).
  assert (st' : projT1 (ev t' σ' ξ') = mkS (esk A) (esk B)) by exact (sk_at _ _ _ σ' ξ' kt' hg' sk').
  pose proof (ev_proper t σ ξ hg) as ht; pose proof (ev_proper t' σ' ξ' hg') as ht'.
  destruct (proj1 (RD_SigW g A B σ ξ _ _ _ _ st st') (Ht _ _ _ _ HE))
    as (g1&A1&B1&a&b&g1'&A1'&B1'&a'&b'&q&q'&ra&rb).
  destruct (proj1 (RD_SigW g A B σ ξ _ _ _ _ st st) (Htt _ _ _ _ HL))
    as (g0&A0&B0&a0&b0&g0'&A0'&B0'&a0'&b0'&q0&q0'&ra0&rb0).
  destruct (rd_pairW_inj _ _ _ _ _ _ _ _ _ _ _ q q0) as [<- <-].
  destruct (rd_pairW_inj _ _ _ _ _ _ _ _ _ _ _ q q0') as [<- <-].
  pose proof (good_pair _ _ hg ht) as g2; pose proof (good_pair _ _ hg' ht') as g2'.
  assert (E2 : ER (Γ,, A,, B) (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ))
                 (b' .: (a' .: σ')) (dsnd (ev t' σ' ξ') .: (dfst (ev t' σ' ξ') .: ξ'))).
  { apply ER_cons; [apply ER_cons; [exact HE|apply dfst_DE, ht|apply dfst_DE, ht'|exact (dfst_sk' _ _ _ st)|
      exact (dfst_sk' _ _ _ st')|exact ra]|apply dsnd_DE, ht|apply dsnd_DE, ht'|exact (dsnd_sk' _ _ _ st)|
      exact (dsnd_sk' _ _ _ st')|exact rb]. }
  assert (sk2 : SkEnv (Γ,, A,, B) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ))) by
    (apply sk_scons; [apply sk_scons; [exact sk|exact (dfst_sk' _ _ _ st)]|exact (dsnd_sk' _ _ _ st)]).
  assert (sk2' : SkEnv (Γ,, A,, B) (dsnd (ev t' σ' ξ') .: (dfst (ev t' σ' ξ') .: ξ'))) by
    (apply sk_scons; [apply sk_scons; [exact sk'|exact (dfst_sk' _ _ _ st')]|exact (dsnd_sk' _ _ _ st')]).
  assert (eM : esk (prodRecMotive g A B C) = esk C) by
    (apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]).
  pose proof (Hu _ _ _ _ E2) as ru; rewrite eM in ru.
  set (dt := ev t σ ξ) in *.
  set (dP := ev (pairWVars g A B) (b .: (a .: σ)) (dsnd dt .: (dfst dt .: ξ))).
  assert (S1 : SE (kT (esk C)) (RT (esk C) (prodRecMotive g A B C) (b .: (a .: σ)) (dsnd dt .: (dfst dt .: ξ)))
                 (RT (esk C) C ((pairWVars g A B)[b .: (a .: σ)] .: σ) (dP .: ξ))).
  { unfold prodRecMotive.
    eapply SE_trans; [apply RT_subst; [apply sk_free_scons; [reflexivity|intros x; reflexivity]|exact g2]|].
    apply RT_DE; intros [|x]; [reflexivity|reflexivity|apply ev_proper, g2|apply hg]. }
  assert (kP : projT1 dP = mkS (esk A) (esk B)).
  { unfold dP, pairWVars; cbn [ev]; rewrite dpair_sk, !esk_ren'; reflexivity. }
  assert (f1 : DE (dfst dP) (dfst dt)).
  { unfold dP, pairWVars; cbn [ev]; apply dfst_dpair; [rewrite !esk_ren'; exact (dfst_sk' _ _ _ st)|apply dfst_DE, ht]. }
  assert (f2 : DE (dsnd dP) (dsnd dt)).
  { unfold dP, pairWVars; cbn [ev]; apply dsnd_dpair; [rewrite !esk_ren'; exact (dsnd_sk' _ _ _ st)|apply dsnd_DE, ht]. }
  assert (HC : ER (Γ,, tSigW g A B) ((pairWVars g A B)[b .: (a .: σ)] .: σ) (dP .: ξ) (t[σ] .: σ) (dt .: ξ)).
  { apply ER_cons; [exact HL|apply ev_proper, g2|exact ht|exact kP|exact st|].
    apply RD_SigW; [exact kP|exact st|].
    exists g, (A⟨↑⟩⟨↑⟩[b .: (a .: σ)]), (B⟨upRen_term_term ↑⟩⟨upRen_term_term ↑⟩[up_term_term (b .: (a .: σ))]), a, b,
      g1, A1, B1, a, b.
    split; [exact (rd_refl _)|split; [exact q|split]].
    - eapply RD_tr_inv; [exact (RT_DE _ _ _ _ σ ξ (fun _ => eq_refl) hg)|exact f1|apply dfst_DE, ht|exact ra0].
    - eapply RD_tr_inv; [apply (RT_DE _ _ _ _ (a .: σ) (dfst dt .: ξ)); [intros x; reflexivity|intros [|x]; [exact f1|apply hg]]|exact f2|
        apply dsnd_DE, ht|exact rb0]. }
  destruct (VC _ _ _ _ HC) as (_&_&SC).
  exists g1, A1, B1, a, b, g1', A1', B1', a', b'.
  split; [exact q|split; [exact q'|split; [|split]]].
  - rewrite <- eM; exact (sk_at _ _ _ _ _ ku g2 sk2).
  - rewrite <- eM; exact (sk_at _ _ _ _ _ ku' g2' sk2').
  - eapply RD_tr in ru; [exact ru|eapply SE_trans; [exact S1|exact SC]|apply ev_proper, g2|apply ev_proper, g2'].
Qed.

Lemma TmR_prodRec Γ r g A B C C' t t' u u' : VCtx Γ -> TyV Γ (tSigW g A B) -> TyV (Γ,, tSigW g A B) C -> TyV Γ C[t..] -> esk C' = esk C ->
  SkTm Γ (tSigW g A B) t -> SkTm Γ (tSigW g A B) t' ->
  SkTm (Γ,, A,, B) (prodRecMotive g A B C) u -> SkTm (Γ,, A,, B) (prodRecMotive g A B C) u' ->
  TmR Γ (tSigW g A B) t t' -> TmR (Γ,, A,, B) (prodRecMotive g A B C) u u' ->
  TmR Γ C[t..] (tProdRec r g C t u) (tProdRec r g C' t' u').
Proof.
  intros V VW VC VS eC kt kt' ku ku' Ht Hu σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg'].
  destruct (prodRec_core Γ g A B C u u' t t' σ ξ σ' ξ' V VW VC kt kt' ku ku' Ht Hu HE)
    as (g1&A1&B1&a&b&g1'&A1'&B1'&a'&b'&q&q'&k&k'&rc).
  assert (et : esk C[t..] = esk C) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 kt)|exact sk_free_ids]).
  pose proof (TyV_per _ _ _ _ _ _ V VS HE) as PS; rewrite et in PS |- *.
  assert (rS : RD (esk C) C[t..] σ ξ u[b .: (a .: σ)] (ev (tProdRec r g C t u) σ ξ)
                 u'[b' .: (a' .: σ')] (ev (tProdRec r g C' t' u') σ' ξ')).
  { eapply RD_tr_inv; [apply RT_inst1; [exact (proj1 kt)|exact hg]|eapply ev_prodRec_DE; [exact hg|exact q|exact k]|
      eapply ev_prodRec_DE; [exact hg'|exact q'|rewrite eC; exact k']|exact rc]. }
  refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') _ (ev_proper _ _ _ hg') _).
  - pose proof (rd_prodRec r g C'[up_term_term σ'] t'[σ'] u'[up_term_term (up_term_term σ')] _ _ _ _ _ q') as h.
    rewrite up2_inst in h; exact h.
  - refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') _ (ev_proper _ _ _ hg) rS).
    pose proof (rd_prodRec r g C[up_term_term σ] t[σ] u[up_term_term (up_term_term σ)] _ _ _ _ _ q) as h.
    rewrite up2_inst in h; exact h.
Qed.

Lemma TmR_prodRec_beta Γ r g A B C A' B' a b u : VCtx Γ -> TyV Γ (tSigW g A B) -> TyV (Γ,, tSigW g A B) C ->
  TyV Γ C[(tPairW g A' B' a b)..] -> SkTm Γ (tSigW g A B) (tPairW g A' B' a b) ->
  SkTm Γ A' a -> SkTm Γ B'[a..] b -> SkTm (Γ,, A,, B) (prodRecMotive g A B C) u ->
  TmR Γ (tSigW g A B) (tPairW g A' B' a b) (tPairW g A' B' a b) -> TmR (Γ,, A,, B) (prodRecMotive g A B C) u u ->
  TmR Γ C[(tPairW g A' B' a b)..] (tProdRec r g C (tPairW g A' B' a b) u) u[b .: a..].
Proof.
  intros V VW VC VS kt ka kb ku Ht Hu σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  destruct (prodRec_core Γ g A B C u u _ _ σ ξ σ' ξ' V VW VC kt kt ku ku Ht Hu HE)
    as (g1&A1&B1&a0&b0&g1'&A1'&B1'&a0'&b0'&q&q'&k&k'&rc).
  destruct (rd_pairW_inj _ _ _ _ _ _ _ _ _ _ _ (rd_refl _) q) as [<- <-].
  destruct (rd_pairW_inj _ _ _ _ _ _ _ _ _ _ _ (rd_refl _) q') as [<- <-].
  assert (et : esk C[(tPairW g A' B' a b)..] = esk C) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  pose proof (TyV_per _ _ _ _ _ _ V VS HE) as PS; rewrite et in PS |- *.
  assert (eb : esk B'[a..] = esk B') by (apply esk_subst'; apply sk_free_scons; [exact (proj1 ka)|exact sk_free_ids]).
  assert (dr : DE (ev u[b .: a..] σ' ξ') (ev u (b[σ'] .: (a[σ'] .: σ'))
     (dsnd (ev (tPairW g A' B' a b) σ' ξ') .: (dfst (ev (tPairW g A' B' a b) σ' ξ') .: ξ')))).
  { eapply DE_trans; [apply ev_inst2; [exact (proj1 ka)|exact (proj1 kb)|exact hg']|].
    apply ev_ext; intros [|[|x]]; [reflexivity|reflexivity|reflexivity| | |apply hg'].
    - apply DE_sym; cbn [ev]; apply dsnd_dpair; [rewrite <- eb; exact (sk_at _ _ _ _ _ kb hg' sk')|apply ev_proper, hg'].
    - apply DE_sym; cbn [ev]; apply dfst_dpair; [exact (sk_at _ _ _ _ _ ka hg' sk')|apply ev_proper, hg']. }
  assert (rS : RD (esk C) C[(tPairW g A' B' a b)..] σ ξ u[b[σ] .: (a[σ] .: σ)]
     (ev (tProdRec r g C (tPairW g A' B' a b) u) σ ξ) u[b[σ'] .: (a[σ'] .: σ')] (ev u[b .: a..] σ' ξ')).
  { eapply RD_tr_inv; [apply RT_inst1; [reflexivity|exact hg]|eapply ev_prodRec_DE; [exact hg|exact q|exact k]|
      exact dr|exact rc]. }
  assert (eu : (u[b .: a..])[σ'] = u[b[σ'] .: (a[σ'] .: σ')]) by (now asimpl).
  rewrite eu.
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') _ (ev_proper _ _ _ hg) rS).
  pose proof (rd_prodRec r g C[up_term_term σ] (tPairW g A' B' a b)[σ] u[up_term_term (up_term_term σ)] _ _ _ _ _ q) as h.
  rewrite up2_inst in h; exact h.
Qed.

(** ** Lists *)

Lemma delem_sk d a n : projT1 d = mkL a -> projT1 (delem d n) = a.
Proof.
  intros e; unfold mkL in e; destruct (isN a) eqn:h; destruct d as [k v]; cbn in e; subst k; [|reflexivity].
  apply isN_true in h; subst a; reflexivity.
Qed.

Lemma dtail_sk d a : projT1 d = mkL a -> projT1 (dtail d) = mkL a.
Proof.
  intros e; unfold mkL in e; destruct (isN a) eqn:h; destruct d as [k v]; cbn in e; subst k; [|cbn; unfold mkL; now rewrite h].
  apply isN_true in h; subst a; reflexivity.
Qed.

Lemma delem_dcons a x y : projT1 x = a -> DE x x -> DE (delem (dcons a x y) 0) x.
Proof.
  intros e hx; unfold dcons; destruct (isN a) eqn:h.
  - apply isN_true in h; rewrite h in e; apply DE_sym, DE_kN, e.
  - cbn; rewrite <- (D_eta _ _ e); exact hx.
Qed.

Lemma dtail_dcons a x y : projT1 y = mkL a -> DE y y -> DE (dtail (dcons a x y)) y.
Proof.
  intros e hy; unfold dcons; destruct (isN a) eqn:h.
  - apply isN_true in h; rewrite h in e; apply DE_sym, DE_kN, e.
  - unfold mkL in e; rewrite h in e.
    destruct y as [ky vy]; cbn in e; subst ky; cbn; rewrite as_self.
    apply DE_existT, DE_existT_inv, hy.
Qed.

Lemma ListR_inv_cons {ka} (RA : Sem (kT ka)) l d l' d' A1 h tl A1' h' tl' :
  ListR RA l d l' d' -> rd l (tCons A1 h tl) -> rd l' (tCons A1' h' tl') ->
  RA h (as_ ka (delem d 0)) h' (as_ ka (delem d' 0)) /\ ListR RA tl (dtail d) tl' (dtail d').
Proof.
  intros H r r'; destruct H as [l d l' d' B1 B1' q q'|l d l' d' B1 h2 tl2 B1' h2' tl2' q q' Hh Ht].
  - exfalso; exact (rd_nil_cons _ _ _ _ _ q r).
  - destruct (rd_cons_inj _ _ _ _ _ _ _ r q) as [-> ->]; destruct (rd_cons_inj _ _ _ _ _ _ _ r' q') as [-> ->].
    split; assumption.
Qed.

Lemma ListR_refl_l {ka} (RA : Sem (kT ka)) l d l' d' : PERok RA -> DE d d -> DE d' d' ->
  ListR RA l d l' d' -> ListR RA l d l d.
Proof. intros HA hd hd' H; exact (ListR_trans _ _ HA _ _ _ _ _ _ hd hd' hd H (ListR_sym _ _ HA _ _ _ _ hd hd' H)). Qed.

Lemma TmR_nil Γ A A' A'' : esk A' = esk A -> esk A'' = esk A -> TmR Γ (tList A) (tNil A') (tNil A'').
Proof.
  intros e e' σ ξ σ' ξ' HE; apply RD_List; [cbn [ev]; rewrite dnil_sk, e; reflexivity|cbn [ev]; rewrite dnil_sk, e'; reflexivity|].
  eapply lr_nil; exact (rd_refl _).
Qed.

Lemma TmR_cons Γ A A' A'' hd hd' tl tl' : esk A' = esk A -> esk A'' = esk A ->
  SkTm Γ A hd -> SkTm Γ A hd' -> SkTm Γ (tList A) tl -> SkTm Γ (tList A) tl' ->
  TmR Γ A hd hd' -> TmR Γ (tList A) tl tl' -> TmR Γ (tList A) (tCons A' hd tl) (tCons A'' hd' tl').
Proof.
  intros e e' kh kh' kt kt' Hh Ht σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (s1 : projT1 (ev tl σ ξ) = mkL (esk A)) by exact (sk_at _ _ _ _ _ kt hg sk).
  assert (s1' : projT1 (ev tl' σ' ξ') = mkL (esk A)) by exact (sk_at _ _ _ _ _ kt' hg' sk').
  apply RD_List; [cbn [ev]; rewrite dcons_sk, e; reflexivity|cbn [ev]; rewrite dcons_sk, e'; reflexivity|].
  eapply lr_cons; [exact (rd_refl _)|exact (rd_refl _)| |].
  - change (RD (esk A) A σ ξ hd[σ] (delem (dcons (esk A') (ev hd σ ξ) (ev tl σ ξ)) 0)
      hd'[σ'] (delem (dcons (esk A'') (ev hd' σ' ξ') (ev tl' σ' ξ')) 0)).
    eapply RD_tr_inv; [exact (RT_DE _ _ _ _ σ ξ (fun _ => eq_refl) hg)| | |exact (Hh _ _ _ _ HE)].
    + apply delem_dcons; [rewrite e; exact (sk_at _ _ _ _ _ kh hg sk)|apply ev_proper, hg].
    + apply delem_dcons; [rewrite e'; exact (sk_at _ _ _ _ _ kh' hg' sk')|apply ev_proper, hg'].
  - pose proof (proj1 (RD_List _ _ _ _ _ _ _ s1 s1') (Ht _ _ _ _ HE)) as h.
    refine (ListR_SE _ _ _ _ _ _ _ _ _ (RT_DE _ _ _ _ σ ξ (fun _ => eq_refl) hg) _ _ h).
    + apply DE_sym; apply dtail_dcons; [rewrite e; exact s1|apply ev_proper, hg].
    + apply DE_sym; apply dtail_dcons; [rewrite e'; exact s1'|apply ev_proper, hg'].
Qed.

Definition LE_st k gp gq gr A P hn hc σ ξ : term -> D -> term -> D -> Sem k -> Sem k :=
  fun h dh tl dtl w => as_ k (dapp (dapp (dapp (ev hc σ ξ) h dh) tl dtl)
    (tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] tl) (existT Sem k w)).

Lemma ListIter_det {k} (z : Sem k) st l d v v' : ListIter z st l d v -> ListIter z st l d v' -> v = v'.
Proof.
  intros Hi; induction Hi as [l d A1 r|l d A1 h tl w r Hi IH] in v' |- *; intros Hj.
  - inversion Hj as [? ? B1 q|? ? B1 h2 tl2 w2 q Hj']; subst; [reflexivity|].
    exfalso; exact (rd_nil_cons _ _ _ _ _ r q).
  - inversion Hj as [? ? B1 q|? ? B1 h2 tl2 w2 q Hj']; subst.
    + exfalso; exact (rd_nil_cons _ _ _ _ _ q r).
    + destruct (rd_cons_inj _ _ _ _ _ _ _ r q) as [<- <-]; f_equal; apply IH; exact Hj'.
Qed.

Lemma LE_st_proper k gp gq gr A P hn hc σ ξ : GoodEnv ξ -> forall h e e' tl f f' w w', DE e e' -> DE f f' ->
  SE k w w' -> SE k (LE_st k gp gq gr A P hn hc σ ξ h e tl f w) (LE_st k gp gq gr A P hn hc σ ξ h e' tl f' w').
Proof.
  intros hg h e e' tl f f' w w' he hf hw; unfold LE_st; apply DE_as.
  apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact he]|exact hf]|apply DE_existT, hw].
Qed.

Lemma ev_listElim_DE k gp gq gr A P hn hc l σ ξ d w : GoodEnv ξ -> esk P = k -> DE (ev l σ ξ) d ->
  ListIter (NE_z k hn σ ξ) (LE_st k gp gq gr A P hn hc σ ξ) l[σ] d w -> SE k w w ->
  DE (ev (tListElim gp gq gr A P hn hc l) σ ξ) (existT Sem k w).
Proof.
  intros hg e hd i sw; subst k; cbn [ev]; apply DE_existT.
  eapply SE_trans; [apply selR_corr, ListIter_corr; [apply DE_as, ev_proper, hg|exact hd|apply LE_st_proper, hg]|].
  apply selR_single; [|exact sw].
  intros v; split; [intros h; exact (ListIter_det _ _ _ _ _ _ h i)|intros ->; exact i].
Qed.

Lemma rd_listElim gp gq gr A P hn hc l l' : rd l l' ->
  rd (tListElim gp gq gr A P hn hc l) (tListElim gp gq gr A P hn hc l').
Proof. intros [r]; constructor; apply redalg_listElim, r. Qed.

Lemma rd_listElim_nil gp gq gr A P hn hc l A1 : rd l (tNil A1) -> rd (tListElim gp gq gr A P hn hc l) hn.
Proof.
  intros r; eapply rd_trans; [apply rd_listElim, r|].
  eapply rd_step; [exact (@listElimNil gp gq gr A P hn hc A1)|apply rd_refl].
Qed.

Lemma rd_listElim_cons gp gq gr A P hn hc l A1 h tl : rd l (tCons A1 h tl) ->
  rd (tListElim gp gq gr A P hn hc l) (tApp gr (tApp gq (tApp gp hc h) tl) (tListElim gp gq gr A P hn hc tl)).
Proof.
  intros r; eapply rd_trans; [apply rd_listElim, r|].
  eapply rd_step; [exact (@listElimCons gp gq gr A P hn hc A1 h tl)|apply rd_refl].
Qed.

Lemma RT_cons_ih k P tl h σ ξ dt dh : GoodEnv ξ -> DE dt dt -> DE dh dh ->
  SE (kT k) (RT k P[tRel 0 .: (↑ >> (↑ >> tRel))] (tl .: (h .: σ)) (dt .: (dh .: ξ))) (RT k P (tl .: σ) (dt .: ξ)).
Proof.
  intros hg ht hh; assert (g3 : GoodEnv (dt .: (dh .: ξ))) by (apply good_scons; [apply good_scons|]; assumption).
  eapply SE_trans; [apply RT_subst; [apply sk_free_scons; [reflexivity|intros x; reflexivity]|exact g3]|].
  apply RT_DE; intros [|x]; [reflexivity|reflexivity|exact ht|apply hg].
Qed.

Lemma RT_cons_step k A P a tl h σ ξ d dt dh : GoodEnv ξ -> DE d d -> DE dt dt -> DE dh dh ->
  SE (kT k) (RT k (P[consVars A .: (↑ >> (↑ >> tRel))])⟨↑⟩ (a .: (tl .: (h .: σ))) (d .: (dt .: (dh .: ξ))))
    (RT k P ((consVars A)[tl .: (h .: σ)] .: σ) (ev (consVars A) (tl .: (h .: σ)) (dt .: (dh .: ξ)) .: ξ)).
Proof.
  intros hg hd ht hh; assert (g3 : GoodEnv (dt .: (dh .: ξ))) by (apply good_scons; [apply good_scons|]; assumption).
  eapply SE_trans; [apply RT_wk1, g3|].
  eapply SE_trans; [apply RT_subst; [apply sk_free_scons; [reflexivity|intros x; reflexivity]|exact g3]|].
  apply RT_DE; intros [|x]; [reflexivity|reflexivity|apply ev_proper, g3|apply hg].
Qed.

Lemma cons_hyp_app gp gq gr A P hc hc' σ ξ σ' ξ' h dh h' dh' tl dt tl' dt' a da a' da' : GoodEnv ξ -> GoodEnv ξ' ->
  projT1 (ev hc σ ξ) = esk (elimConsHypTy gp gq gr A P) -> projT1 (ev hc' σ' ξ') = esk (elimConsHypTy gp gq gr A P) ->
  RD (esk (elimConsHypTy gp gq gr A P)) (elimConsHypTy gp gq gr A P) σ ξ hc[σ] (ev hc σ ξ) hc'[σ'] (ev hc' σ' ξ') ->
  DE dh dh -> DE dh' dh' -> projT1 dh = esk A -> projT1 dh' = esk A -> RD (esk A) A σ ξ h dh h' dh' ->
  DE dt dt -> DE dt' dt' -> projT1 dt = mkL (esk A) -> projT1 dt' = mkL (esk A) ->
  RD (esk (tList A)) (tList A) σ ξ tl dt tl' dt' ->
  DE da da -> DE da' da' -> projT1 da = esk P -> projT1 da' = esk P -> RD (esk P) P (tl .: σ) (dt .: ξ) a da a' da' ->
  RD (esk P) P ((consVars A)[tl .: (h .: σ)] .: σ) (ev (consVars A) (tl .: (h .: σ)) (dt .: (dh .: ξ)) .: ξ)
    (tApp gr (tApp gq (tApp gp hc[σ] h) tl) a) (dapp (dapp (dapp (ev hc σ ξ) h dh) tl dt) a da)
    (tApp gr (tApp gq (tApp gp hc'[σ'] h') tl') a') (dapp (dapp (dapp (ev hc' σ' ξ') h' dh') tl' dt') a' da').
Proof.
  intros hg hg' sc sc' Hc hdh hdh' kh kh' rh hdt hdt' kt kt' rt hda hda' ka ka' ra.
  assert (e1 : esk P[tRel 0 .: (↑ >> (↑ >> tRel))] = esk P) by
    (apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]).
  assert (e2 : esk (P[consVars A .: (↑ >> (↑ >> tRel))])⟨↑⟩ = esk P) by
    (rewrite esk_ren'; apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]).
  assert (eL : esk (tList A⟨↑⟩) = esk (tList A)) by (cbn [esk]; rewrite esk_ren'; reflexivity).
  pose proof (proj1 (RD_Pi gp A (tProd gq (tList A⟨↑⟩) (arr gr P[tRel 0 .: (↑ >> (↑ >> tRel))]
    P[consVars A .: (↑ >> (↑ >> tRel))])) σ ξ _ _ _ _ sc sc') Hc h dh h' dh' hdh hdh' kh kh' rh) as h1.
  assert (rt1 : RD (esk (tList A⟨↑⟩)) (tList A⟨↑⟩) (h .: σ) (dh .: ξ) tl dt tl' dt').
  { rewrite eL; eapply RD_tr_inv; [exact (RT_wk1 _ (tList A) h σ ξ dh hg)|exact hdt|exact hdt'|exact rt]. }
  pose proof (proj1 (RD_Pi gq (tList A⟨↑⟩) (arr gr P[tRel 0 .: (↑ >> (↑ >> tRel))] P[consVars A .: (↑ >> (↑ >> tRel))])
    (h .: σ) (dh .: ξ) _ _ _ _ (dapp_sk' _ _ _ (esk A) _ sc) (dapp_sk' _ _ _ (esk A) _ sc')) h1 tl dt tl' dt'
    hdt hdt' (eq_trans kt (eq_sym eL)) (eq_trans kt' (eq_sym eL)) rt1) as h2.
  assert (ra1 : RD (esk P[tRel 0 .: (↑ >> (↑ >> tRel))]) P[tRel 0 .: (↑ >> (↑ >> tRel))] (tl .: (h .: σ)) (dt .: (dh .: ξ))
     a da a' da').
  { rewrite e1; eapply RD_tr_inv; [exact (RT_cons_ih _ P tl h σ ξ dt dh hg hdt hdh)|exact hda|exact hda'|exact ra]. }
  pose proof (proj1 (RD_Pi gr P[tRel 0 .: (↑ >> (↑ >> tRel))] (P[consVars A .: (↑ >> (↑ >> tRel))])⟨↑⟩
    (tl .: (h .: σ)) (dt .: (dh .: ξ)) _ _ _ _
    (dapp_sk' _ _ _ (esk (tList A⟨↑⟩)) _ (dapp_sk' _ _ _ (esk A) _ sc))
    (dapp_sk' _ _ _ (esk (tList A⟨↑⟩)) _ (dapp_sk' _ _ _ (esk A) _ sc'))) h2 a da a' da'
    hda hda' (eq_trans ka (eq_sym e1)) (eq_trans ka' (eq_sym e1)) ra1) as h3.
  rewrite e2 in h3.
  eapply RD_tr in h3; [exact h3|apply RT_cons_step; assumption| |].
  - apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact hdh]|exact hdt]|exact hda].
  - apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg'|exact hdh']|exact hdt']|exact hda'].
Qed.

Lemma consVars_inst A h tl σ : (consVars A)[tl .: (h .: σ)] = tCons A[σ] h tl.
Proof. unfold consVars; now asimpl. Qed.

Lemma ev_consVars A tl h σ dt dh ξ : ev (consVars A) (tl .: (h .: σ)) (dt .: (dh .: ξ)) = dcons (esk A) dh dt.
Proof. unfold consVars; cbn [ev]; rewrite !esk_ren'; reflexivity. Qed.

Lemma listElim_iter Γ gp gq gr A A' P P' hn hn' hc hc' σ ξ σ' ξ' :
  VCtx Γ -> TyV Γ A -> TyV (Γ,, tList A) P ->
  SkTm Γ (elimConsHypTy gp gq gr A P) hc -> SkTm Γ (elimConsHypTy gp gq gr A P) hc' ->
  ER Γ σ ξ σ' ξ' -> projT1 (ev hn σ ξ) = esk P -> projT1 (ev hn' σ' ξ') = esk P ->
  RD (esk P) P[(tNil A)..] σ ξ hn[σ] (ev hn σ ξ) hn'[σ'] (ev hn' σ' ξ') ->
  RD (esk (elimConsHypTy gp gq gr A P)) (elimConsHypTy gp gq gr A P) σ ξ hc[σ] (ev hc σ ξ) hc'[σ'] (ev hc' σ' ξ') ->
  forall l d l' d', ListR (RT (esk A) A σ ξ) l d l' d' -> DE d d -> DE d' d' ->
    projT1 d = mkL (esk A) -> projT1 d' = mkL (esk A) -> exists w w',
    ListIter (NE_z (esk P) hn σ ξ) (LE_st (esk P) gp gq gr A P hn hc σ ξ) l d w /\
    ListIter (NE_z (esk P) hn' σ' ξ') (LE_st (esk P) gp gq gr A' P' hn' hc' σ' ξ') l' d' w' /\
    SE (esk P) w w /\ SE (esk P) w' w' /\
    RD (esk P) P (l .: σ) (d .: ξ) (tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] l) (existT Sem (esk P) w)
      (tListElim gp gq gr A'[σ'] P'[up_term_term σ'] hn'[σ'] hc'[σ'] l') (existT Sem (esk P) w').
Proof.
  intros V VA VP kc kc' HE ez ez' Hn Hc.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (TyV_per _ _ _ _ _ _ V VA HE) as PA.
  assert (EL : forall l1 d1 l2 d2, DE d1 d1 -> DE d2 d2 -> projT1 d1 = mkL (esk A) -> projT1 d2 = mkL (esk A) ->
     ListR (RT (esk A) A σ ξ) l1 d1 l2 d2 -> ER (Γ,, tList A) (l1 .: σ) (d1 .: ξ) (l2 .: σ) (d2 .: ξ)).
  { intros l1 d1 l2 d2 h1 h2 k1 k2 h; apply (ER_cons _ (tList A) _ _ _ _ _ _ _ _ HL h1 h2 k1 k2).
    exact (proj2 (RD_List _ _ _ _ _ _ _ k1 k2) h). }
  assert (dz : DE (ev hn σ ξ) (existT Sem (esk P) (NE_z (esk P) hn σ ξ))) by
    (unfold NE_z; rewrite <- (D_eta _ _ ez); apply ev_proper, hg).
  assert (dz' : DE (ev hn' σ' ξ') (existT Sem (esk P) (NE_z (esk P) hn' σ' ξ'))) by
    (unfold NE_z; rewrite <- (D_eta _ _ ez'); apply ev_proper, hg').
  assert (sc : projT1 (ev hc σ ξ) = esk (elimConsHypTy gp gq gr A P)) by exact (sk_at _ _ _ σ ξ kc hg sk).
  assert (sc' : projT1 (ev hc' σ' ξ') = esk (elimConsHypTy gp gq gr A P)) by exact (sk_at _ _ _ σ' ξ' kc' hg' sk').
  assert (e2 : esk (P[consVars A .: (↑ >> (↑ >> tRel))])⟨↑⟩ = esk P) by
    (rewrite esk_ren'; apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]).
  intros l d l' d' H; induction H as [l d l' d' A1 A1' r r'|l d l' d' A1 h tl A1' h' tl' r r' Hh Ht IH];
    intros hd hd' kd kd'.
  - exists (NE_z (esk P) hn σ ξ), (NE_z (esk P) hn' σ' ξ').
    split; [eapply li_nil; exact r|split; [eapply li_nil; exact r'|]].
    split; [apply DE_as, ev_proper, hg|split; [apply DE_as, ev_proper, hg'|]].
    assert (en : DE (ev (tNil A) σ ξ) (ev (tNil A) σ ξ)) by (apply ev_proper, hg).
    assert (kn : projT1 (ev (tNil A) σ ξ) = mkL (esk A)) by (cbn [ev]; apply dnil_sk).
    assert (L0 : ListR (RT (esk A) A σ ξ) (tNil A)[σ] (ev (tNil A) σ ξ) l d) by
      (eapply lr_nil; [exact (rd_refl _)|exact r]).
    assert (L1 : ListR (RT (esk A) A σ ξ) l d l' d') by (eapply lr_nil; [exact r|exact r']).
    destruct (VP _ _ _ _ (EL _ _ _ _ en hd kn kd L0)) as (_&_&S0).
    destruct (VP _ _ _ _ (EL _ _ _ _ hd hd kd kd (ListR_refl_l _ _ _ _ _ PA hd hd' L1))) as (PM&_&_).
    pose proof Hn as h0.
    eapply RD_tr in h0; [|apply RT_inst1; [reflexivity|exact hg]|exact dz|exact dz'].
    eapply RD_tr in h0; [|exact S0|apply DE_existT, DE_as, ev_proper, hg|apply DE_existT, DE_as, ev_proper, hg'].
    refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PM _ _ (rd_listElim_nil _ _ _ _ _ _ _ _ _ r') _ _);
      [apply DE_existT, DE_as, ev_proper, hg|apply DE_existT, DE_as, ev_proper, hg'|apply DE_existT, DE_as, ev_proper, hg'|].
    exact (RD_exp_l _ _ _ _ _ _ _ _ _ _ PM (DE_existT _ _ _ (DE_as _ _ _ (ev_proper _ _ _ hg)))
      (DE_existT _ _ _ (DE_as _ _ _ (ev_proper _ _ _ hg'))) (rd_listElim_nil _ _ _ _ _ _ _ _ _ r)
      (DE_existT _ _ _ (DE_as _ _ _ (ev_proper _ _ _ hg))) h0).
  - assert (ht : DE (dtail d) (dtail d)) by (apply dtail_DE, hd).
    assert (ht' : DE (dtail d') (dtail d')) by (apply dtail_DE, hd').
    assert (kt : projT1 (dtail d) = mkL (esk A)) by (apply dtail_sk, kd).
    assert (kt' : projT1 (dtail d') = mkL (esk A)) by (apply dtail_sk, kd').
    assert (hh : DE (delem d 0) (delem d 0)) by (apply delem_DE, hd).
    assert (hh' : DE (delem d' 0) (delem d' 0)) by (apply delem_DE, hd').
    assert (kh : projT1 (delem d 0) = esk A) by (apply delem_sk, kd).
    assert (kh' : projT1 (delem d' 0) = esk A) by (apply delem_sk, kd').
    destruct (IH ht ht' kt kt') as (w1&w1'&i1&i1'&sw1&sw1'&r1).
    assert (L1 : ListR (RT (esk A) A σ ξ) l d l' d') by (eapply lr_cons; [exact r|exact r'|exact Hh|exact Ht]).
    pose proof (ListR_refl_l _ _ _ _ _ PA hd hd' L1) as LL.
    destruct (ListR_inv_cons _ _ _ _ _ _ _ _ _ _ _ LL r r) as [HhL HtL].
    set (E1 := tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] tl) in *.
    set (E1' := tListElim gp gq gr A'[σ'] P'[up_term_term σ'] hn'[σ'] hc'[σ'] tl') in *.
    set (D1 := dapp (dapp (dapp (ev hc σ ξ) h (delem d 0)) tl (dtail d)) E1 (existT Sem (esk P) w1)).
    set (D1' := dapp (dapp (dapp (ev hc' σ' ξ') h' (delem d' 0)) tl' (dtail d')) E1' (existT Sem (esk P) w1')).
    assert (dd : DE D1 D1) by
      (apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact hh]|exact ht]|apply DE_existT, sw1]).
    assert (dd' : DE D1' D1') by
      (apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg'|exact hh']|exact ht']|apply DE_existT, sw1']).
    assert (k1 : projT1 D1 = esk P) by (rewrite <- e2; apply (dapp_sk' _ _ _ (esk P[tRel 0 .: (↑ >> (↑ >> tRel))])),
      (dapp_sk' _ _ _ (esk (tList A⟨↑⟩))), (dapp_sk' _ _ _ (esk A)), sc).
    assert (k1' : projT1 D1' = esk P) by (rewrite <- e2; apply (dapp_sk' _ _ _ (esk P[tRel 0 .: (↑ >> (↑ >> tRel))])),
      (dapp_sk' _ _ _ (esk (tList A⟨↑⟩))), (dapp_sk' _ _ _ (esk A)), sc').
    exists (as_ (esk P) D1), (as_ (esk P) D1').
    split; [exact (li_cons _ _ _ _ _ _ _ _ r i1)|split; [exact (li_cons _ _ _ _ _ _ _ _ r' i1')|]].
    split; [apply DE_as, dd|split; [apply DE_as, dd'|]].
    pose proof (cons_hyp_app gp gq gr A P hc hc' σ ξ σ' ξ' h (delem d 0) h' (delem d' 0) tl (dtail d) tl' (dtail d')
      E1 (existT Sem (esk P) w1) E1' (existT Sem (esk P) w1') hg hg' sc sc' Hc hh hh' kh kh' Hh ht ht' kt kt'
      (proj2 (RD_List _ _ _ _ _ _ _ kt kt') Ht) (DE_existT _ _ _ sw1) (DE_existT _ _ _ sw1') eq_refl eq_refl r1) as h2.
    rewrite consVars_inst, ev_consVars in h2.
    assert (dc : DE (dcons (esk A) (delem d 0) (dtail d)) (dcons (esk A) (delem d 0) (dtail d))) by
      (apply dcons_DE; assumption).
    assert (kc1 : projT1 (dcons (esk A) (delem d 0) (dtail d)) = mkL (esk A)) by apply dcons_sk.
    assert (Lc : ListR (RT (esk A) A σ ξ) (tCons A[σ] h tl) (dcons (esk A) (delem d 0) (dtail d)) l d).
    { eapply lr_cons; [exact (rd_refl _)|exact r| |].
      - eapply RD_tr; [exact (proj1 PA)| |exact hh|exact HhL].
        apply DE_sym, delem_dcons; assumption.
      - refine (ListR_SE _ _ _ _ _ _ _ _ _ (proj1 PA) _ ht HtL).
        apply DE_sym, dtail_dcons; assumption. }
    destruct (VP _ _ _ _ (EL _ _ _ _ dc hd kc1 kd Lc)) as (_&_&S1).
    destruct (VP _ _ _ _ (EL _ _ _ _ hd hd kd kd LL)) as (PM&_&_).
    eapply RD_tr in h2; [|exact S1|exact dd|exact dd'].
    assert (e1 : DE D1 (existT Sem (esk P) (as_ (esk P) D1))) by (rewrite <- (D_eta _ _ k1); exact dd).
    assert (e1' : DE D1' (existT Sem (esk P) (as_ (esk P) D1'))) by (rewrite <- (D_eta _ _ k1'); exact dd').
    refine (RD_exp_r _ _ _ _ _ _ _ _ _ _ PM _ _ (rd_listElim_cons _ _ _ _ _ _ _ _ _ _ _ r') _ _);
      [apply DE_existT, DE_as, dd|apply DE_existT, DE_as, dd'|apply DE_existT, DE_as, dd'|].
    refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PM _ _ (rd_listElim_cons _ _ _ _ _ _ _ _ _ _ _ r) _ _);
      [apply DE_existT, DE_as, dd|apply DE_existT, DE_as, dd'|apply DE_existT, DE_as, dd|].
    eapply RD_tr; [exact (proj1 PM)|exact e1|exact e1'|exact h2].
Qed.

Lemma TmR_listElim Γ gp gq gr A A' P P' hn hn' hc hc' l l' :
  VCtx Γ -> TyV Γ A -> TyV (Γ,, tList A) P -> esk P' = esk P ->
  SkTm Γ P[(tNil A)..] hn -> SkTm Γ P[(tNil A)..] hn' ->
  SkTm Γ (elimConsHypTy gp gq gr A P) hc -> SkTm Γ (elimConsHypTy gp gq gr A P) hc' ->
  SkTm Γ (tList A) l -> SkTm Γ (tList A) l' ->
  TmR Γ P[(tNil A)..] hn hn' -> TmR Γ (elimConsHypTy gp gq gr A P) hc hc' -> TmR Γ (tList A) l l' ->
  TmR Γ P[l..] (tListElim gp gq gr A P hn hc l) (tListElim gp gq gr A' P' hn' hc' l').
Proof.
  intros V VA VP eP khn khn' khc khc' kl kl' Hn Hc Hl σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (e0 : esk P[(tNil A)..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (en : esk P[l..] = esk P) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 kl)|exact sk_free_ids]).
  assert (ez : projT1 (ev hn σ ξ) = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ ξ khn hg sk)).
  assert (ez' : projT1 (ev hn' σ' ξ') = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ' ξ' khn' hg' sk')).
  assert (sl : projT1 (ev l σ ξ) = mkL (esk A)) by exact (sk_at _ _ _ σ ξ kl hg sk).
  assert (sl' : projT1 (ev l' σ' ξ') = mkL (esk A)) by exact (sk_at _ _ _ σ' ξ' kl' hg' sk').
  pose proof (Hn _ _ _ _ HE) as rn; rewrite e0 in rn.
  destruct (listElim_iter Γ gp gq gr A A' P P' hn hn' hc hc' σ ξ σ' ξ' V VA VP khc khc' HE ez ez' rn (Hc _ _ _ _ HE) _ _ _ _
    (proj1 (RD_List _ _ _ _ _ _ _ sl sl') (Hl _ _ _ _ HE)) (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') sl sl')
    as (w&w'&i&i'&sw&sw'&r).
  rewrite en.
  eapply RD_tr_inv; [|exact (ev_listElim_DE _ _ _ _ _ _ _ _ _ _ _ _ _ hg eq_refl (ev_proper _ _ _ hg) i sw)|
    exact (ev_listElim_DE _ _ _ _ _ _ _ _ _ _ _ _ _ hg' eP (ev_proper _ _ _ hg') i' sw')|exact r].
  apply RT_inst1; [exact (proj1 kl)|exact hg].
Qed.

Lemma TmR_listElim_nil Γ gp gq gr A P hn hc A' : VCtx Γ -> TyV (Γ,, tList A) P -> TyV Γ P[(tNil A')..] ->
  esk A' = esk A -> SkTm Γ P[(tNil A)..] hn ->
  TmR Γ P[(tNil A)..] hn hn -> TmR Γ P[(tNil A')..] (tListElim gp gq gr A P hn hc (tNil A')) hn.
Proof.
  intros V VP VN eA khn Hn σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  assert (e0 : esk P[(tNil A)..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (e1 : esk P[(tNil A')..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (ez : projT1 (ev hn σ ξ) = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ ξ khn hg sk)).
  assert (dz : DE (ev (tListElim gp gq gr A P hn hc (tNil A')) σ ξ) (ev hn σ ξ)).
  { eapply DE_trans; [exact (ev_listElim_DE (esk P) gp gq gr A P hn hc (tNil A') σ ξ (ev (tNil A') σ ξ)
      (NE_z (esk P) hn σ ξ) hg eq_refl (ev_proper _ _ _ hg) (li_nil _ _ _ _ _ (rd_refl _))
      (DE_as _ _ _ (ev_proper _ _ _ hg)))|].
    unfold NE_z; rewrite <- (D_eta _ _ ez); apply ev_proper, hg. }
  pose proof (TyV_per _ _ _ _ _ _ V VN HE) as PN.
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PN (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') _ (DE_sym _ _ dz) _).
  - exact (rd_listElim_nil _ _ _ _ _ _ _ _ _ (rd_refl _)).
  - pose proof (Hn _ _ _ _ HE) as h0; rewrite e0 in h0; rewrite e1.
    assert (k1 : projT1 (ev (tNil A) σ ξ) = mkL (esk A)) by (cbn [ev]; apply dnil_sk).
    assert (k2 : projT1 (ev (tNil A') σ ξ) = mkL (esk A)) by (cbn [ev]; rewrite dnil_sk, eA; reflexivity).
    assert (EN : ER (Γ,, tList A) ((tNil A)[σ] .: σ) (ev (tNil A) σ ξ .: ξ) ((tNil A')[σ] .: σ) (ev (tNil A') σ ξ .: ξ)).
    { apply (ER_cons _ (tList A) _ _ _ _ _ _ _ _ HL (ev_proper _ _ _ hg) (ev_proper _ _ _ hg) k1 k2).
      apply (proj2 (RD_List _ _ _ _ _ _ _ k1 k2)); eapply lr_nil; exact (rd_refl _). }
    destruct (VP _ _ _ _ EN) as (_&_&S).
    eapply RD_tr_inv; [apply RT_inst1; [reflexivity|exact hg]|apply ev_proper, hg|apply ev_proper, hg'|].
    eapply RD_tr_inv; [exact (SE_sym _ _ _ S)|apply ev_proper, hg|apply ev_proper, hg'|].
    eapply RD_tr; [apply RT_inst1; [reflexivity|exact hg]|apply ev_proper, hg|apply ev_proper, hg'|exact h0].
Qed.

Lemma TmR_listElim_cons Γ gp gq gr A P hn hc A' hd tl :
  VCtx Γ -> TyV Γ A -> TyV (Γ,, tList A) P -> TyV Γ P[(tCons A' hd tl)..] -> esk A' = esk A ->
  SkTm Γ P[(tNil A)..] hn -> SkTm Γ (elimConsHypTy gp gq gr A P) hc -> SkTm Γ A hd -> SkTm Γ (tList A) tl ->
  TmR Γ P[(tNil A)..] hn hn -> TmR Γ (elimConsHypTy gp gq gr A P) hc hc -> TmR Γ A hd hd -> TmR Γ (tList A) tl tl ->
  TmR Γ P[(tCons A' hd tl)..] (tListElim gp gq gr A P hn hc (tCons A' hd tl))
    (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)).
Proof.
  intros V VA VP VS eA khn khc khd ktl Hn Hc Hh Ht σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (TyV_per _ _ _ _ _ _ V VA HE) as PA.
  assert (e0 : esk P[(tNil A)..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (et : esk P[tl..] = esk P) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 ktl)|exact sk_free_ids]).
  assert (es : esk P[(tCons A' hd tl)..] = esk P) by (apply esk_subst'; apply sk_free_scons; [reflexivity|exact sk_free_ids]).
  assert (e2 : esk (P[consVars A .: (↑ >> (↑ >> tRel))])⟨↑⟩ = esk P) by
    (rewrite esk_ren'; apply esk_subst'; apply sk_free_scons; [reflexivity|intros x; reflexivity]).
  assert (ez : projT1 (ev hn σ ξ) = esk P) by (rewrite <- e0; exact (sk_at _ _ _ σ ξ khn hg sk)).
  assert (sc : projT1 (ev hc σ ξ) = esk (elimConsHypTy gp gq gr A P)) by exact (sk_at _ _ _ σ ξ khc hg sk).
  assert (sc' : projT1 (ev hc σ' ξ') = esk (elimConsHypTy gp gq gr A P)) by exact (sk_at _ _ _ σ' ξ' khc hg' sk').
  assert (sh : projT1 (ev hd σ ξ) = esk A) by exact (sk_at _ _ _ σ ξ khd hg sk).
  assert (sh' : projT1 (ev hd σ' ξ') = esk A) by exact (sk_at _ _ _ σ' ξ' khd hg' sk').
  assert (st : projT1 (ev tl σ ξ) = mkL (esk A)) by exact (sk_at _ _ _ σ ξ ktl hg sk).
  assert (st' : projT1 (ev tl σ' ξ') = mkL (esk A)) by exact (sk_at _ _ _ σ' ξ' ktl hg' sk').
  (* the recursive call on the tail *)
  pose proof (TmR_listElim Γ gp gq gr A A P P hn hn hc hc tl tl V VA VP eq_refl khn khn khc khc ktl ktl Hn Hc Ht _ _ _ _ HE) as rE.
  rewrite et in rE.
  eapply RD_tr in rE; [|apply RT_inst1; [exact (proj1 ktl)|exact hg]|apply ev_proper, hg|apply ev_proper, hg'].
  pose proof (cons_hyp_app gp gq gr A P hc hc σ ξ σ' ξ' hd[σ] (ev hd σ ξ) hd[σ'] (ev hd σ' ξ') tl[σ] (ev tl σ ξ)
    tl[σ'] (ev tl σ' ξ') (tListElim gp gq gr A P hn hc tl)[σ] (ev (tListElim gp gq gr A P hn hc tl) σ ξ)
    (tListElim gp gq gr A P hn hc tl)[σ'] (ev (tListElim gp gq gr A P hn hc tl) σ' ξ') hg hg' sc sc' (Hc _ _ _ _ HE)
    (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') sh sh' (Hh _ _ _ _ HE) (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') st st'
    (Ht _ _ _ _ HE) (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') eq_refl eq_refl rE) as hs.
  rewrite consVars_inst, ev_consVars in hs.
  (* the type: from A to A' in the annotation of the cons *)
  assert (kC : projT1 (ev (tCons A hd tl) σ ξ) = mkL (esk A)) by (cbn [ev]; apply dcons_sk).
  assert (kC' : projT1 (ev (tCons A' hd tl) σ ξ) = mkL (esk A)) by (cbn [ev]; rewrite dcons_sk, eA; reflexivity).
  assert (EC : ER (Γ,, tList A) ((tCons A hd tl)[σ] .: σ) (ev (tCons A hd tl) σ ξ .: ξ)
      ((tCons A' hd tl)[σ] .: σ) (ev (tCons A' hd tl) σ ξ .: ξ)).
  { apply (ER_cons _ (tList A) _ _ _ _ _ _ _ _ HL (ev_proper _ _ _ hg) (ev_proper _ _ _ hg) kC kC').
    exact (TmR_cons Γ A A A' hd hd tl tl eq_refl eA khd khd ktl ktl Hh Ht _ _ _ _ HL). }
  destruct (VP _ _ _ _ EC) as (_&_&SC).
  assert (dR : forall σ0 ξ0, GoodEnv ξ0 ->
    DE (ev (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)) σ0 ξ0)
       (dapp (dapp (dapp (ev hc σ0 ξ0) hd[σ0] (ev hd σ0 ξ0)) tl[σ0] (ev tl σ0 ξ0))
          (tListElim gp gq gr A P hn hc tl)[σ0] (ev (tListElim gp gq gr A P hn hc tl) σ0 ξ0))).
  { intros σ0 ξ0 h0; cbn [ev]; apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, h0|apply ev_proper, h0]|
      apply ev_proper, h0]|exact (ev_proper (tListElim gp gq gr A P hn hc tl) σ0 ξ0 h0)]. }
  assert (dl : DE (dapp (dapp (dapp (ev hc σ ξ) hd[σ] (ev hd σ ξ)) tl[σ] (ev tl σ ξ))
          (tListElim gp gq gr A P hn hc tl)[σ] (ev (tListElim gp gq gr A P hn hc tl) σ ξ))
      (dapp (dapp (dapp (ev hc σ ξ) hd[σ] (ev hd σ ξ)) tl[σ] (ev tl σ ξ))
          (tListElim gp gq gr A P hn hc tl)[σ] (ev (tListElim gp gq gr A P hn hc tl) σ ξ))) by
    (apply DE_r with (ev (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)) σ ξ), dR, hg).
  assert (dr : DE (dapp (dapp (dapp (ev hc σ' ξ') hd[σ'] (ev hd σ' ξ')) tl[σ'] (ev tl σ' ξ'))
          (tListElim gp gq gr A P hn hc tl)[σ'] (ev (tListElim gp gq gr A P hn hc tl) σ' ξ'))
      (dapp (dapp (dapp (ev hc σ' ξ') hd[σ'] (ev hd σ' ξ')) tl[σ'] (ev tl σ' ξ'))
          (tListElim gp gq gr A P hn hc tl)[σ'] (ev (tListElim gp gq gr A P hn hc tl) σ' ξ'))) by
    (apply DE_r with (ev (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)) σ' ξ'), dR, hg').
  assert (rR : RD (esk P) P[(tCons A' hd tl)..] σ ξ
     (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl))[σ]
     (ev (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)) σ ξ)
     (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl))[σ']
     (ev (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)) σ' ξ')).
  { eapply RD_tr_inv; [apply RT_inst1; [reflexivity|exact hg]|apply dR, hg|apply dR, hg'|].
    eapply RD_tr_inv; [exact (SE_sym _ _ _ SC)|exact dl|exact dr|exact hs]. }
  (* the left-hand side computes to the right-hand side, with equal information *)
  set (dC := ev (tCons A' hd tl) σ ξ).
  assert (dtl : DE (ev tl σ ξ) (dtail dC)) by
    (apply DE_sym, dtail_dcons; [rewrite eA; exact st|apply ev_proper, hg]).
  assert (dhd : DE (delem dC 0) (ev hd σ ξ)) by
    (apply delem_dcons; [rewrite eA; exact sh|apply ev_proper, hg]).
  assert (hC : DE dC dC) by (apply ev_proper, hg).
  assert (kt : projT1 (dtail dC) = mkL (esk A)) by (apply dtail_sk, kC').
  pose proof (proj1 (RD_List _ _ _ _ _ _ _ st st) (Ht _ _ _ _ HL)) as LtL.
  assert (LtL' : ListR (RT (esk A) A σ ξ) tl[σ] (dtail dC) tl[σ] (dtail dC)) by
    exact (ListR_SE _ _ _ _ _ _ _ _ _ (proj1 PA) dtl dtl LtL).
  pose proof (Hn _ _ _ _ HL) as rnL; rewrite e0 in rnL.
  destruct (listElim_iter Γ gp gq gr A A P P hn hn hc hc σ ξ σ ξ V VA VP khc khc HL ez ez rnL (Hc _ _ _ _ HL) _ _ _ _
    LtL' (dtail_DE _ _ hC) (dtail_DE _ _ hC) kt kt) as (w1&_&i1&_&sw1&_&_).
  assert (E1 : DE (ev (tListElim gp gq gr A P hn hc tl) σ ξ) (existT Sem (esk P) w1)) by
    exact (ev_listElim_DE _ _ _ _ _ _ _ _ _ _ _ _ _ hg eq_refl dtl i1 sw1).
  set (X := dapp (dapp (dapp (ev hc σ ξ) hd[σ] (delem dC 0)) tl[σ] (dtail dC))
    (tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] tl[σ]) (existT Sem (esk P) w1)).
  assert (hX : DE X X) by
    (apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|apply delem_DE, hC]|apply dtail_DE, hC]|
      apply DE_existT, sw1]).
  assert (kX : projT1 X = esk P) by (rewrite <- e2; apply (dapp_sk' _ _ _ (esk P[tRel 0 .: (↑ >> (↑ >> tRel))])),
      (dapp_sk' _ _ _ (esk (tList A⟨↑⟩))), (dapp_sk' _ _ _ (esk A)), sc).
  assert (E2 : DE (ev (tListElim gp gq gr A P hn hc (tCons A' hd tl)) σ ξ) X).
  { rewrite (D_eta _ _ kX).
    refine (ev_listElim_DE _ _ _ _ _ _ _ _ _ _ _ _ _ hg eq_refl hC _ (DE_as _ _ _ hX)).
    exact (li_cons _ _ _ _ _ _ _ _ (rd_refl (tCons A'[σ] hd[σ] tl[σ])) i1). }
  assert (dL : DE (ev (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)) σ ξ)
                  (ev (tListElim gp gq gr A P hn hc (tCons A' hd tl)) σ ξ)).
  { eapply DE_trans; [apply dR, hg|]; apply DE_sym; eapply DE_trans; [exact E2|].
    apply dapp_DE; [apply dapp_DE; [apply dapp_DE; [apply ev_proper, hg|exact dhd]|apply DE_sym, dtl]|].
    apply DE_sym, E1. }
  pose proof (TyV_per _ _ _ _ _ _ V VS HE) as PS; rewrite es in PS |- *.
  refine (RD_exp_l _ _ _ _ _ _ _ _ _ _ PS (ev_proper _ _ _ hg) (ev_proper _ _ _ hg') _ dL rR).
  exact (rd_listElim_cons _ _ _ _ _ _ _ _ _ _ _ (rd_refl _)).
Qed.

(** ** Propositions and proofs *)

Lemma Stable_iff C C' : Stable C -> (C <-> C') -> Stable C'.
Proof. intros h [h1 h2] nn; apply h1, h; intros n; apply nn; intros c; apply n, h2, c. Qed.

Lemma PallP_stable ka RA PB : (forall a va, SE ka va va -> RA a va a va -> Stable (PB a (existT Sem ka va))) ->
  Stable (PallP ka RA PB).
Proof. intros h nn a va hv hr; apply (h a va hv hr); intros n; apply nn; intros H; apply n, H; assumption. Qed.

Lemma TmR_prf_intro Γ P u u' : (forall σ ξ σ' ξ', ER Γ σ ξ σ' ξ' -> as_ kP (ev P σ ξ)) -> TmR Γ (tPrf P) u u'.
Proof. intros H σ ξ σ' ξ' HE; apply RD_Prf, (H _ _ _ _ HE). Qed.

Lemma TmR_prf_truth Γ P t u σ ξ σ' ξ' : TmR Γ (tPrf P) t u -> ER Γ σ ξ σ' ξ' -> as_ kP (ev P σ ξ).
Proof. intros H HE; exact (proj1 (RD_Prf _ _ _ _ _ _ _) (H _ _ _ _ HE)). Qed.

(** Definitional proof irrelevance: any two terms are related at a type of proofs that has one. *)
Lemma TmR_proof_irr Γ P t t' u u' : TmR Γ (tPrf P) t t' -> TmR Γ (tPrf P) u u'.
Proof. intros H; apply TmR_prf_intro; intros σ ξ σ' ξ' HE; exact (TmR_prf_truth _ _ _ _ _ _ _ _ H HE). Qed.

Lemma TmR_Prf_code Γ P P' : TmR Γ tProp P P' -> TmR Γ U (tPrf P) (tPrf P').
Proof.
  intros H; apply U_TmR; intros σ ξ σ' ξ' HE.
  exact (TyEq_Prf Γ P P' (fun σ0 ξ0 σ0' ξ0' HE0 => proj2 (proj2 (TmR_Prop _ _ _ _ _ _ _ H HE0))) _ _ _ _ HE).
Qed.

Lemma TmR_Pall Γ A A' B B' : VCtx Γ -> VTyEq Γ A A' -> TmR (Γ,, A) tProp B B' ->
  TmR Γ tProp (tPall A B) (tPall A' B').
Proof.
  intros V (VA&VA'&eA&SA) HB σ ξ σ' ξ' HE.
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (TyV_per _ _ _ _ _ _ V (VTy_TyV _ _ VA) HE) as PA.
  apply RD_Prop; cbn [ev]; rewrite !as_self; rewrite <- eA.
  assert (hl : Stable (PallP (esk A) (RT (esk A) A σ ξ) (fun a d => as_ kP (ev B (a .: σ) (d .: ξ))))).
  { apply PallP_stable; intros a va hv hr.
    refine (proj1 (TmR_Prop _ _ _ _ _ _ _ HB (ER_cons _ A _ _ _ _ _ _ _ _ HL (DE_existT _ _ _ hv)
      (DE_existT _ _ _ hv) eq_refl eq_refl _))).
    unfold RD; rewrite as_self; exact hr. }
  assert (hi : PallP (esk A) (RT (esk A) A σ ξ) (fun a d => as_ kP (ev B (a .: σ) (d .: ξ))) <->
     PallP (esk A) (RT (esk A) A' σ' ξ') (fun a d => as_ kP (ev B' (a .: σ') (d .: ξ')))).
  { apply PallP_iff; [exact (SA _ _ _ _ HE)|intros a d d' a' y kd hdd hy hr].
    assert (hd : DE d d) by exact (DE_l _ _ hdd).
    assert (hd' : DE d' d') by exact (DE_r _ _ hdd).
    assert (kd' : projT1 d' = esk A) by (rewrite <- (proj1 hdd); exact kd).
    pose proof (per_l _ PA _ _ _ _ (DE_as _ _ _ hd) hy hr) as h1.
    assert (h2 : RD (esk A) A σ ξ a d a d') by
      (unfold RD; exact (SE_rel _ _ _ _ _ _ _ _ (proj1 PA) (DE_as _ _ _ hd) (DE_as _ _ _ hdd) h1)).
    exact (proj2 (proj2 (TmR_Prop _ _ _ _ _ _ _ HB (ER_cons _ A _ _ _ _ _ _ _ _ HE hd hd' kd kd' h2)))). }
  split; [exact hl|split; [exact (Stable_iff _ _ hl hi)|exact hi]].
Qed.

Lemma TmR_Plam Γ A B t u u' : VCtx Γ -> TmR (Γ,, A) (tPrf B) t t -> TmR Γ (tPrf (tPall A B)) u u'.
Proof.
  intros V Ht; apply TmR_prf_intro; intros σ ξ σ' ξ' HE.
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  cbn [ev]; rewrite as_self; intros a va hv hr.
  refine (TmR_prf_truth _ _ _ _ _ _ _ _ Ht (ER_cons _ A _ _ _ _ _ _ _ _ HL (DE_existT _ _ _ hv)
    (DE_existT _ _ _ hv) eq_refl eq_refl _)).
  unfold RD; rewrite as_self; exact hr.
Qed.

Lemma TmR_Papp Γ A B f a u u' : VCtx Γ -> SkTm Γ A a -> TmR Γ (tPrf (tPall A B)) f f -> TmR Γ A a a ->
  TmR Γ (tPrf B[a..]) u u'.
Proof.
  intros V ka Hf Ha; apply TmR_prf_intro; intros σ ξ σ' ξ' HE.
  destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  pose proof (ER_refl_l _ _ _ _ _ V HE) as HL.
  pose proof (TmR_prf_truth _ _ _ _ _ _ _ _ Hf HE) as h; cbn [ev] in h; rewrite as_self in h.
  assert (sa : projT1 (ev a σ ξ) = esk A) by exact (sk_at _ _ _ σ ξ ka hg sk).
  specialize (h a[σ] (as_ (esk A) (ev a σ ξ)) (DE_as _ _ _ (ev_proper _ _ _ hg)) (Ha _ _ _ _ HL)).
  rewrite <- (D_eta _ _ sa) in h.
  exact (proj2 (DE_as kP _ _ (ev_inst1 B a σ ξ (proj1 ka) hg)) h).
Qed.

Lemma pFalse_false σ ξ : as_ kP (ev pFalse σ ξ) -> False.
Proof.
  unfold pFalse; cbn [ev esk]; rewrite as_self; intros h.
  assert (hP : as_ (kT kP) (dty kP PropRel) (tRel 0) False (tRel 0) False).
  { unfold dty; rewrite as_self; unfold PropRel, Stable; tauto. }
  specialize (h (tRel 0) False ltac:(cbn; tauto) hP); cbn in h; try rewrite as_self in h; exact h.
Qed.

(** In a context with a proof of [pFalse] every two terms are related. *)
Lemma TmR_PAbsurd Γ A e e' t u : TmR Γ (tPrf pFalse) e e' -> TmR Γ A t u.
Proof. intros He σ ξ σ' ξ' HE; exfalso; exact (pFalse_false σ ξ (TmR_prf_truth _ _ _ _ _ _ _ _ He HE)). Qed.
