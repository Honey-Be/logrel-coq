(** * Stage J7: the truth model, part 6: the fundamental theorem

    Every derivable judgment of the declarative system is valid in the truth model of
    [TruthValid]: propositions are read as (double-negation stable) Rocq propositions,
    proofs carry no information, and the types are partial equivalence relations on
    terms.  The consequences (consistency, canonicity) are in [TruthConseq]. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping.
From LogRel.PropModel Require Import TruthModel TruthPER TruthSk TruthValid TruthRules.
Import DeclarativeTypingData.

(** ** The skeleton facts of derivations *)

Definition skTm {Γ A t} (H : [Γ |- t : A]) : SkTm Γ A t := fst (snd (snd sk_facts)) Γ A t H.
Definition skTmEq {Γ A t u} (H : [Γ |- t ≅ u : A]) : SkTmEq Γ A t u := snd (snd (snd (snd sk_facts))) Γ A t u H.

Definition tmR {Γ A t u} (h : VTmEq Γ A t u) : TmR Γ A t u := proj2 (proj2 (proj2 h)).

Lemma SkTm_fst Γ g A B p : SkTm Γ (tSig g A B) p -> SkTm Γ A (tFst g p).
Proof. intros [_ hp]; split; [reflexivity|]; intros σ ξ hg hs; cbn [ev]; exact (dfst_sk' _ _ _ (hp σ ξ hg hs)). Qed.

Lemma SkTm_nil Γ A A' : esk A' = esk A -> SkTm Γ (tList A) (tNil A').
Proof. intros e; split; [reflexivity|]; intros; cbn [ev esk]; rewrite dnil_sk, e; reflexivity. Qed.

Lemma SkTm_cons Γ A A' hd tl : esk A' = esk A -> SkTm Γ (tList A) (tCons A' hd tl).
Proof. intros e; split; [reflexivity|]; intros; cbn [ev esk]; rewrite dcons_sk, e; reflexivity. Qed.

Lemma SkTm_esk Γ A A' t σ ξ σ' ξ' : SkTm Γ A t -> SkTm Γ A' t -> ER Γ σ ξ σ' ξ' -> esk A = esk A'.
Proof.
  intros h h' HE; destruct (ER_good _ _ _ _ _ HE) as [hg _]; destruct (ER_sk _ _ _ _ _ HE) as [sk _].
  rewrite <- (sk_at _ _ _ σ ξ h hg sk); exact (sk_at _ _ _ σ ξ h' hg sk).
Qed.

Lemma VTyEq_esk Γ A B : VTyEq Γ A B -> esk A = esk B.
Proof. intros H; exact (proj1 (proj2 (proj2 H))). Qed.

(** ** Instances of types *)

Lemma SubV_one Γ A a : SkTm Γ A a -> DeepPart Γ a -> TmR Γ A a a -> SubV Γ (a..) (Γ,, A).
Proof.
  intros [ea ha] da H; apply SubV_single; [exact ea|exact da|].
  intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  split; [exact (ha σ ξ hg sk)|split; [exact (ha σ' ξ' hg' sk')|exact (H _ _ _ _ HE)]].
Qed.

Lemma SubV_one' Γ A a : SkTm Γ A a -> VTmEq Γ A a a -> SubV Γ (a..) (Γ,, A).
Proof. intros k h; exact (SubV_one _ _ _ k (proj1 (proj2 h)) (tmR h)). Qed.

Lemma VTy_inst1 Γ A P a : VTy (Γ,, A) P -> SkTm Γ A a -> VTmEq Γ A a a -> VTy Γ P[a..].
Proof.
  intros [_ hP] ka h; split; [exact (VTy_ctx _ _ (proj1 h))|].
  exact (DTy_subst P Γ (Γ,, A) (a..) (SubV_one' _ _ _ ka h) hP).
Qed.

Lemma SubV_two Γ A B a b : SkTm Γ A a -> VTmEq Γ A a a -> SkTm Γ B[a..] b -> VTmEq Γ B[a..] b b ->
  SubV Γ (b .: a..) (Γ,, A,, B).
Proof.
  intros ka ha [eb kb] hb; apply SubV_cons; [exact (SubV_one' _ _ _ ka ha)|exact eb|exact (proj1 (proj2 hb))|].
  intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  assert (e : esk B[a..] = esk B) by (apply esk_subst'; apply sk_free_scons; [exact (proj1 ka)|exact sk_free_ids]).
  split; [rewrite <- e; exact (kb σ ξ hg sk)|split; [rewrite <- e; exact (kb σ' ξ' hg' sk')|]].
  pose proof (tmR hb _ _ _ _ HE) as r; rewrite e in r; exact r.
Qed.

Lemma VTy_idinst Γ A x P y e : VTy (Γ,, A,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0)) P -> SkTm Γ A y -> VTmEq Γ A y y ->
  SkTm Γ (tId A x y) e -> VTmEq Γ (tId A x y) e e -> VTy Γ P[e .: y..].
Proof.
  intros [_ hP] ky hy [ee ke] he; split; [exact (VTy_ctx _ _ (proj1 hy))|].
  refine (DTy_subst P Γ _ (e .: y..) _ hP).
  apply SubV_cons; [exact (SubV_one' _ _ _ ky hy)|exact ee|exact (proj1 (proj2 he))|].
  intros σ ξ σ' ξ' HE; destruct (ER_good _ _ _ _ _ HE) as [hg hg']; destruct (ER_sk _ _ _ _ _ HE) as [sk sk'].
  split; [exact (ke σ ξ hg sk)|split; [exact (ke σ' ξ' hg' sk')|]].
  replace (subst_term (y..) (tId A⟨↑⟩ x⟨↑⟩ (tRel 0))) with (tId A x y) by (now asimpl).
  exact (tmR he _ _ _ _ HE).
Qed.

Lemma VTy_Prod_inv Γ g A B : VTy Γ (tProd g A B) -> VTy Γ A /\ VTy (Γ,, A) B.
Proof. intros [V [_ [hA hB]]]; split; [split; [exact V|exact hA]|split; [split; [exact V|exact hA]|exact hB]]. Qed.

Lemma VTy_Sig_inv Γ g A B : VTy Γ (tSig g A B) -> VTy Γ A /\ VTy (Γ,, A) B.
Proof. intros [V [_ [hA hB]]]; split; [split; [exact V|exact hA]|split; [split; [exact V|exact hA]|exact hB]]. Qed.

Lemma VTm_intro Γ A t u : VTy Γ A -> DeepPart Γ t -> DeepPart Γ u -> TmR Γ A t u -> VTmEq Γ A t u.
Proof. intros h1 h2 h3 h4; split; [exact h1|split; [exact h2|split; [exact h3|exact h4]]]. Qed.

Lemma code_univ Γ A B : VTyEq Γ A B -> esk A = kN -> esk B = kN -> VTmEq Γ U A B.
Proof. exact (ty_univ Γ A B). Qed.

(** ** The fundamental theorem *)

Theorem truth_fundamental :
  WfDeclInductionConcl VCtx VTy (fun Γ A t => VTmEq Γ A t t) VTyEq VTmEq.
Proof.
  apply WfDeclInduction.
  (* contexts *)
  - exact I.
  - intros Γ A _ _ _ hA; exact (VCtx_cons _ _ hA).
  (* types *)
  - intros Γ _ hΓ; exact (VTy_U _ _ hΓ).
  - intros Γ g A B _ hA _ hB; exact (VTy_Prod _ _ _ _ hA hB).
  - intros Γ _ hΓ; exact (VTy_Nat _ hΓ).
  - intros Γ _ hΓ; exact (VTy_Empty _ hΓ).
  - intros Γ g A B _ hA _ hB; exact (VTy_Sig _ _ _ _ hA hB).
  - intros Γ A x y _ hA _ hx _ hy; exact (VTy_Id _ _ _ _ hA (tmR hx) (tmR hy)).
  - intros Γ g A B _ hA _ hB; exact (VTy_SigW _ _ _ _ hA hB).
  - intros Γ A _ hA; exact (VTy_List _ _ hA).
  - intros Γ _ hΓ; exact (VTy_Prop _ hΓ).
  - intros Γ P _ hP; exact (proj1 (VTyEq_Prf _ _ _ (VTy_ctx _ _ (proj1 hP)) (tmR hP))).
  - intros Γ A HA hA; exact (proj1 (univ_ty _ _ _ hA (proj1 (skTm HA)) (proj1 (skTm HA)))).
  (* terms *)
  - intros Γ n d _ hΓ i; apply VTm_intro; [split; [exact hΓ|exact (VCtx_lookup _ _ _ hΓ i)]|exact I|exact I|].
    exact (TmR_var _ _ _ i).
  - intros Γ g A B HA hA HB hB.
    pose proof (proj1 (skTm HA)) as eA; pose proof (proj1 (skTm HB)) as eB.
    apply code_univ; [|cbn [esk]; rewrite eA, eB; reflexivity|cbn [esk]; rewrite eA, eB; reflexivity].
    exact (VTyEq_Prod _ _ _ _ _ _ (univ_ty _ _ _ hA eA eA) (univ_ty _ _ _ hB eB eB)).
  - intros Γ g A B t _ hA Ht ht; pose proof (VTy_ctx _ _ hA) as V.
    apply VTm_intro; [exact (VTy_Prod _ _ _ _ hA (proj1 ht))|exact I|exact I|].
    exact (TmR_lam _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (proj1 ht)) eq_refl eq_refl (skTm Ht) (skTm Ht) (tmR ht)).
  - intros Γ g f a A B Hf hf Ha ha.
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ (proj2 (VTy_Prod_inv _ _ _ _ (proj1 hf))) (skTm Ha) ha)|exact I|exact I|].
    exact (TmR_app _ _ _ _ _ _ _ _ (skTm Hf) (skTm Hf) (skTm Ha) (skTm Ha) (tmR hf) (tmR ha)).
  - intros Γ _ hΓ; apply code_univ; [exact (VTyEq_refl _ _ (VTy_Nat _ hΓ))|reflexivity|reflexivity].
  - intros Γ _ hΓ; apply VTm_intro; [exact (VTy_Nat _ hΓ)|exact I|exact I|exact (TmR_zero _)].
  - intros Γ n _ hn; apply VTm_intro; [exact (proj1 hn)|exact I|exact I|exact (TmR_succ _ _ _ (tmR hn))].
  - intros Γ gp gq P hz hs n _ iP Hz iz Hs is Hn in_; pose proof (VTy_ctx _ _ (proj1 in_)) as V.
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ iP (skTm Hn) in_)|exact I|exact I|].
    exact (TmR_natElim _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iP) eq_refl (skTm Hz) (skTm Hz) (skTm Hs) (skTm Hs)
      (skTm Hn) (tmR iz) (tmR is) (tmR in_)).
  - intros Γ _ hΓ; apply code_univ; [exact (VTyEq_refl _ _ (VTy_Empty _ hΓ))|reflexivity|reflexivity].
  - intros Γ P e _ iP He ie.
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ iP (skTm He) ie)|exact I|exact I|].
    exact (TmR_emptyElim _ _ _ _ _ (tmR ie)).
  - intros Γ g A B HA hA HB hB.
    pose proof (proj1 (skTm HA)) as eA; pose proof (proj1 (skTm HB)) as eB.
    apply code_univ; [|cbn [esk]; rewrite eA, eB; reflexivity|cbn [esk]; rewrite eA, eB; reflexivity].
    exact (VTyEq_Sig _ _ _ _ _ _ (univ_ty _ _ _ hA eA eA) (univ_ty _ _ _ hB eB eB)).
  - intros Γ g A B a b _ iA _ iB Ha ia Hb ib; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_Sig _ _ _ _ iA iB)|exact I|exact I|].
    exact (TmR_pair _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iB) eq_refl eq_refl eq_refl eq_refl
      (skTm Ha) (skTm Ha) (skTm Hb) (skTm Hb) (tmR ia) (tmR ib)).
  - intros Γ g A B p Hp ip.
    apply VTm_intro; [exact (proj1 (VTy_Sig_inv _ _ _ _ (proj1 ip)))|exact I|exact I|].
    exact (TmR_fst _ _ _ _ _ _ (skTm Hp) (skTm Hp) (tmR ip)).
  - intros Γ g A B p Hp ip.
    destruct (VTy_Sig_inv _ _ _ _ (proj1 ip)) as [iA iB].
    assert (ifst : VTmEq Γ A (tFst g p) (tFst g p)) by
      (apply VTm_intro; [exact iA|exact I|exact I|exact (TmR_fst _ _ _ _ _ _ (skTm Hp) (skTm Hp) (tmR ip))]).
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ iB (SkTm_fst _ _ _ _ _ (skTm Hp)) ifst)|exact I|exact I|].
    exact (TmR_snd _ _ _ _ _ _ (skTm Hp) (skTm Hp) (tmR ip)).
  - intros Γ A x y HA hA _ hx _ hy.
    pose proof (proj1 (skTm HA)) as eA.
    apply code_univ; [|reflexivity|reflexivity].
    exact (VTyEq_Id _ _ _ _ _ _ _ (univ_ty _ _ _ hA eA eA) (tmR hx) (tmR hy)).
  - intros Γ A x _ iA _ ix; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_Id _ _ _ _ iA (tmR ix) (tmR ix))|exact I|exact I|].
    exact (TmR_refl _ _ _ _ _ V (tmR ix)).
  - intros Γ A x P hr y e _ iA Hx ix _ iP _ ihr Hy iy He ie; pose proof (VTy_ctx _ _ iA) as V.
    rewrite (wk1_ren_on Γ A A), (wk1_ren_on Γ A x) in iP.
    pose proof (VTy_idinst _ _ _ _ _ _ iP (skTm Hy) iy (skTm He) ie) as iPe.
    apply VTm_intro; [exact iPe|exact I|exact I|].
    exact (TmR_idElim _ _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iP) (VTy_TyV _ _ iPe) (skTm Hx) (skTm Hy) (skTm He)
      (tmR ix) (tmR ihr) (tmR ie)).
  - intros Γ g A B HA hA HB hB.
    pose proof (proj1 (skTm HA)) as eA; pose proof (proj1 (skTm HB)) as eB.
    apply code_univ; [|cbn [esk]; rewrite eA, eB; reflexivity|cbn [esk]; rewrite eA, eB; reflexivity].
    exact (VTyEq_SigW _ _ _ _ _ _ (univ_ty _ _ _ hA eA eA) (univ_ty _ _ _ hB eB eB)).
  - intros Γ g A B a b _ iA _ iB Ha ia Hb ib; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_SigW _ _ _ _ iA iB)|exact I|exact I|].
    exact (TmR_pairW _ _ _ _ _ _ _ _ _ _ _ _ V eq_refl eq_refl eq_refl eq_refl
      (skTm Ha) (skTm Ha) (skTm Hb) (skTm Hb) (tmR ia) (tmR ib)).
  - intros Γ r g A B C t u _ iA _ iB _ iC Ht it Hu iu; pose proof (VTy_ctx _ _ iA) as V.
    pose proof (VTy_inst1 _ _ _ _ iC (skTm Ht) it) as iCt.
    apply VTm_intro; [exact iCt|exact I|exact I|].
    exact (TmR_prodRec _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (VTy_SigW _ _ _ _ iA iB)) (VTy_TyV _ _ iC) (VTy_TyV _ _ iCt)
      eq_refl (skTm Ht) (skTm Ht) (skTm Hu) (skTm Hu) (tmR it) (tmR iu)).
  - intros Γ A HA hA.
    pose proof (proj1 (skTm HA)) as eA.
    apply code_univ; [|cbn [esk]; rewrite eA; reflexivity|cbn [esk]; rewrite eA; reflexivity].
    exact (VTyEq_List _ _ _ (univ_ty _ _ _ hA eA eA)).
  - intros Γ A _ iA; apply VTm_intro; [exact (VTy_List _ _ iA)|exact I|exact I|exact (TmR_nil _ _ _ _ eq_refl eq_refl)].
  - intros Γ A hd tl _ iA Hh ih Ht it.
    apply VTm_intro; [exact (VTy_List _ _ iA)|exact I|exact I|].
    exact (TmR_cons _ _ _ _ _ _ _ _ eq_refl eq_refl (skTm Hh) (skTm Hh) (skTm Ht) (skTm Ht) (tmR ih) (tmR it)).
  - intros Γ gp gq gr A P hn hc l _ iA _ iP Hn in_ Hc ic Hl il; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ iP (skTm Hl) il)|exact I|exact I|].
    exact (TmR_listElim _ _ _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iP) eq_refl
      (skTm Hn) (skTm Hn) (skTm Hc) (skTm Hc) (skTm Hl) (skTm Hl) (tmR in_) (tmR ic) (tmR il)).
  - intros Γ P _ iP; pose proof (VTy_ctx _ _ (proj1 iP)) as V.
    apply VTm_intro; [exact (VTy_U _ _ V)|exact I|exact I|exact (TmR_Prf_code _ _ _ (tmR iP))].
  - intros Γ A B _ iA _ iB; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_Prop _ V)|exact I|exact I|].
    exact (TmR_Pall _ _ _ _ _ V (VTyEq_refl _ _ iA) (tmR iB)).
  - intros Γ A B t _ iA _ iB _ it; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [|exact I|exact I|exact (TmR_Plam _ _ _ _ _ _ V (tmR it))].
    exact (proj1 (VTyEq_Prf _ _ _ V (TmR_Pall _ _ _ _ _ V (VTyEq_refl _ _ iA) (tmR iB)))).
  - intros Γ f a A B _ iA _ iB _ if_ Ha ia; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [|exact I|exact I|exact (TmR_Papp _ _ _ _ _ _ _ V (skTm Ha) (tmR if_) (tmR ia))].
    exact (proj1 (VTyEq_Prf _ _ _ V (TmR_subst _ _ _ _ _ _ (SubV_one' _ _ _ (skTm Ha) ia) (tmR iB)))).
  - intros Γ A e _ iA _ ie.
    apply VTm_intro; [exact iA|exact I|exact I|exact (TmR_PAbsurd _ _ _ _ _ _ (tmR ie))].
  - intros Γ t A B _ it _ iAB; exact (VTmEq_conv _ _ _ _ _ it iAB).
  (* type conversion *)
  - intros Γ g A B C D _ _ _ hAB _ hCD; exact (VTyEq_Prod _ _ _ _ _ _ hAB hCD).
  - intros Γ g A B C D _ _ _ hAB _ hCD; exact (VTyEq_Sig _ _ _ _ _ _ hAB hCD).
  - intros Γ A A' x x' y y' _ hA _ hx _ hy; exact (VTyEq_Id _ _ _ _ _ _ _ hA (tmR hx) (tmR hy)).
  - intros Γ g A B C D _ _ _ hAB _ hCD; exact (VTyEq_SigW _ _ _ _ _ _ hAB hCD).
  - intros Γ A A' _ hA; exact (VTyEq_List _ _ _ hA).
  - intros Γ P P' _ hP; exact (VTyEq_Prf _ _ _ (VTy_ctx _ _ (proj1 hP)) (tmR hP)).
  - intros Γ A _ hA; exact (VTyEq_refl _ _ hA).
  - intros Γ A B HAB hAB; exact (univ_ty _ _ _ hAB (proj1 (proj1 (skTmEq HAB))) (proj1 (proj2 (skTmEq HAB)))).
  - intros Γ A B _ h; exact (VTyEq_sym _ _ _ h).
  - intros Γ A B C _ h _ h'; exact (VTyEq_trans _ _ _ _ h h').
  (* term conversion *)
  - intros Γ g a t A B _ iA Ht it Ha ia; pose proof (VTy_ctx _ _ iA) as V.
    pose proof (VTy_inst1 _ _ _ _ (proj1 it) (skTm Ha) ia) as iB.
    pose proof (SubV_one' _ _ _ (skTm Ha) ia) as sa.
    apply VTm_intro; [exact iB|exact I|exact (DeepPart_subst _ _ _ _ sa (proj1 (proj2 it)))|].
    exact (TmR_beta _ _ _ _ _ _ _ V (VTy_TyV _ _ iB) (skTm Ht) (skTm Ha) sa (tmR it)).
  - intros Γ g A B C D HA hA HAB hAB HCD hCD.
    pose proof (proj1 (proj1 (skTmEq HAB))) as eA; pose proof (proj1 (proj2 (skTmEq HAB))) as eB.
    pose proof (proj1 (proj1 (skTmEq HCD))) as eC; pose proof (proj1 (proj2 (skTmEq HCD))) as eD.
    apply code_univ; [|cbn [esk]; rewrite eA, eC; reflexivity|cbn [esk]; rewrite eB, eD; reflexivity].
    exact (VTyEq_Prod _ _ _ _ _ _ (univ_ty _ _ _ hAB eA eB) (univ_ty _ _ _ hCD eC eD)).
  - intros Γ g a b f h A B Hfh ifh Hab iab.
    apply VTm_intro; [|exact I|exact I|].
    + exact (VTy_inst1 _ _ _ _ (proj2 (VTy_Prod_inv _ _ _ _ (proj1 ifh))) (proj1 (skTmEq Hab)) (VTmEq_refl_l _ _ _ _ iab)).
    + exact (TmR_app _ _ _ _ _ _ _ _ (proj1 (skTmEq Hfh)) (proj2 (skTmEq Hfh)) (proj1 (skTmEq Hab)) (proj2 (skTmEq Hab))
        (tmR ifh) (tmR iab)).
  - intros Γ g t u A A' A'' B _ iA _ iA' _ iA'' Htu itu; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_Prod _ _ _ _ iA (proj1 itu))|exact I|exact I|].
    exact (TmR_lam _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (proj1 itu)) (eq_sym (VTyEq_esk _ _ _ iA')) (eq_sym (VTyEq_esk _ _ _ iA''))
      (proj1 (skTmEq Htu)) (proj2 (skTmEq Htu)) (tmR itu)).
  - intros Γ g f A B Hf if_.
    apply VTm_intro; [exact (proj1 if_)|exact I|exact (proj1 (proj2 if_))|].
    exact (TmR_eta _ _ _ _ _ (VTy_TyV _ _ (proj2 (VTy_Prod_inv _ _ _ _ (proj1 if_)))) (skTm Hf) (tmR if_)).
  - intros Γ n n' _ in_; apply VTm_intro; [exact (proj1 in_)|exact I|exact I|exact (TmR_succ _ _ _ (tmR in_))].
  - intros Γ gp gq P P' hz hz' hs hs' n n' _ iP Hz iz Hs is Hn in_; pose proof (VTy_ctx _ _ (proj1 in_)) as V.
    apply VTm_intro; [|exact I|exact I|].
    + exact (VTy_inst1 _ _ _ _ (proj1 iP) (proj1 (skTmEq Hn)) (VTmEq_refl_l _ _ _ _ in_)).
    + exact (TmR_natElim _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (proj1 iP)) (eq_sym (VTyEq_esk _ _ _ iP))
        (proj1 (skTmEq Hz)) (proj2 (skTmEq Hz)) (proj1 (skTmEq Hs)) (proj2 (skTmEq Hs)) (proj1 (skTmEq Hn))
        (tmR iz) (tmR is) (tmR in_)).
  - intros Γ gp gq P hz hs _ iP Hz iz Hs is; pose proof (VTy_ctx _ _ (proj1 iz)) as V.
    apply VTm_intro; [exact (proj1 iz)|exact I|exact (proj1 (proj2 iz))|].
    exact (TmR_natElim_zero _ _ _ _ _ _ V (VTy_TyV _ _ (proj1 iz)) (skTm Hz) (tmR iz)).
  - intros Γ gp gq P hz hs n _ iP Hz iz Hs is Hn in_; pose proof (VTy_ctx _ _ (proj1 in_)) as V.
    assert (iSn : VTmEq Γ tNat (tSucc n) (tSucc n)) by
      (apply VTm_intro; [exact (proj1 in_)|exact I|exact I|exact (TmR_succ _ _ _ (tmR in_))]).
    pose proof (VTy_inst1 _ _ _ _ iP (skTm (wfTermSucc Hn)) iSn) as iPS.
    apply VTm_intro; [exact iPS|exact I|exact I|].
    exact (TmR_natElim_succ _ _ _ _ _ _ _ V (VTy_TyV _ _ iP) (VTy_TyV _ _ iPS) (skTm Hz) (skTm Hs) (skTm Hn)
      (tmR iz) (tmR is) (tmR in_)).
  - intros Γ P P' e e' _ iP He ie.
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ (proj1 iP) (proj1 (skTmEq He)) (VTmEq_refl_l _ _ _ _ ie))|exact I|exact I|].
    exact (TmR_emptyElim _ _ _ _ _ (tmR ie)).
  - intros Γ g A A' B B' HA hA HAA hAA HBB hBB.
    pose proof (proj1 (proj1 (skTmEq HAA))) as eA; pose proof (proj1 (proj2 (skTmEq HAA))) as eA'.
    pose proof (proj1 (proj1 (skTmEq HBB))) as eB; pose proof (proj1 (proj2 (skTmEq HBB))) as eB'.
    apply code_univ; [|cbn [esk]; rewrite eA, eB; reflexivity|cbn [esk]; rewrite eA', eB'; reflexivity].
    exact (VTyEq_Sig _ _ _ _ _ _ (univ_ty _ _ _ hAA eA eA') (univ_ty _ _ _ hBB eB eB')).
  - intros Γ g A A' A'' B B' B'' a a' b b' _ iA _ iA' _ iA'' _ iB' _ iB'' Ha ia Hb ib; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_Sig _ _ _ _ iA (proj1 iB'))|exact I|exact I|].
    exact (TmR_pair _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ (proj1 iB'))
      (eq_sym (VTyEq_esk _ _ _ iA')) (eq_sym (VTyEq_esk _ _ _ iA'')) (eq_sym (VTyEq_esk _ _ _ iB')) (eq_sym (VTyEq_esk _ _ _ iB''))
      (proj1 (skTmEq Ha)) (proj2 (skTmEq Ha)) (proj1 (skTmEq Hb)) (proj2 (skTmEq Hb)) (tmR ia) (tmR ib)).
  - intros Γ g A B p Hp ip; pose proof (VTy_ctx _ _ (proj1 ip)) as V.
    destruct (VTy_Sig_inv _ _ _ _ (proj1 ip)) as [iA iB].
    apply VTm_intro; [exact (proj1 ip)|exact I|exact (proj1 (proj2 ip))|].
    exact (TmR_pair_eta _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iB) (skTm Hp) (tmR ip)).
  - intros Γ g A B p p' Hp ip.
    apply VTm_intro; [exact (proj1 (VTy_Sig_inv _ _ _ _ (proj1 ip)))|exact I|exact I|].
    exact (TmR_fst _ _ _ _ _ _ (proj1 (skTmEq Hp)) (proj2 (skTmEq Hp)) (tmR ip)).
  - intros Γ g A B a b _ iA _ iB Ha ia Hb ib; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact iA|exact I|exact (proj1 (proj2 ia))|].
    exact (TmR_fst_beta _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (skTm Ha) (tmR ia)).
  - intros Γ g A B p p' Hp ip.
    destruct (VTy_Sig_inv _ _ _ _ (proj1 ip)) as [iA iB].
    assert (ifst : VTmEq Γ A (tFst g p) (tFst g p)).
    { apply VTm_intro; [exact iA|exact I|exact I|].
      exact (TmR_fst _ _ _ _ _ _ (proj1 (skTmEq Hp)) (proj1 (skTmEq Hp)) (tmR (VTmEq_refl_l _ _ _ _ ip))). }
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ iB (SkTm_fst _ _ _ _ _ (proj1 (skTmEq Hp))) ifst)|exact I|exact I|].
    exact (TmR_snd _ _ _ _ _ _ (proj1 (skTmEq Hp)) (proj2 (skTmEq Hp)) (tmR ip)).
  - intros Γ g A B a b HA iA HB iB Ha ia Hb ib; pose proof (VTy_ctx _ _ iA) as V.
    pose proof (skTm (wfTermPair (gr := g) HA HB Ha Hb)) as kp.
    assert (ip : TmR Γ (tSig g A B) (tPair g A B a b) (tPair g A B a b)) by
      exact (TmR_pair _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iB) eq_refl eq_refl eq_refl eq_refl
        (skTm Ha) (skTm Ha) (skTm Hb) (skTm Hb) (tmR ia) (tmR ib)).
    assert (ifst : VTmEq Γ A (tFst g (tPair g A B a b)) (tFst g (tPair g A B a b))) by
      (apply VTm_intro; [exact iA|exact I|exact I|exact (TmR_fst _ _ _ _ _ _ kp kp ip)]).
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ iB (SkTm_fst _ _ _ _ _ kp) ifst)|exact I|exact (proj1 (proj2 ib))|].
    exact (TmR_snd_beta _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iB) (skTm Ha) (skTm Hb) (tmR ia) (tmR ib)).
  - intros Γ A A' x x' y y' HAA hAA _ ix _ iy.
    pose proof (proj1 (proj1 (skTmEq HAA))) as eA; pose proof (proj1 (proj2 (skTmEq HAA))) as eA'.
    apply code_univ; [|reflexivity|reflexivity].
    exact (VTyEq_Id _ _ _ _ _ _ _ (univ_ty _ _ _ hAA eA eA') (tmR ix) (tmR iy)).
  - intros Γ A A' x x' _ iA _ ix; pose proof (VTy_ctx _ _ (proj1 iA)) as V.
    pose proof (tmR (VTmEq_refl_l _ _ _ _ ix)) as hx.
    apply VTm_intro; [exact (VTy_Id _ _ _ _ (proj1 iA) hx hx)|exact I|exact I|].
    exact (TmR_refl _ _ _ _ _ V hx).
  - intros Γ A A' x x' P P' hr hr' y y' e e' _ iA Hx ix _ _ _ _ _ iP _ ihr Hy iy He ie; pose proof (VTy_ctx _ _ iA) as V.
    rewrite (wk1_ren_on Γ A A), (wk1_ren_on Γ A x) in iP.
    pose proof (VTy_idinst _ _ _ _ _ _ (proj1 iP) (proj1 (skTmEq Hy)) (VTmEq_refl_l _ _ _ _ iy)
      (proj1 (skTmEq He)) (VTmEq_refl_l _ _ _ _ ie)) as iPe.
    apply VTm_intro; [exact iPe|exact I|exact I|].
    exact (TmR_idElim _ _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (proj1 iP)) (VTy_TyV _ _ iPe) (skTm Hx)
      (proj1 (skTmEq Hy)) (proj1 (skTmEq He)) (tmR ix) (tmR ihr) (tmR ie)).
  - intros Γ A x P hr y A' z _ iA Hx ix _ iP _ ihr Hy iy _ iA' Hz iz _ iAA _ ixy _ ixz; pose proof (VTy_ctx _ _ iA) as V.
    rewrite (wk1_ren_on Γ A A), (wk1_ren_on Γ A x) in iP.
    assert (iId : VTyEq Γ (tId A x x) (tId A x y)) by
      exact (VTyEq_Id _ _ _ _ _ _ _ (VTyEq_refl _ _ iA) (tmR ix) (tmR ixy)).
    assert (ir : VTmEq Γ (tId A x y) (tRefl A' z) (tRefl A' z)).
    { refine (VTmEq_conv _ _ _ _ _ _ iId); apply VTm_intro; [exact (proj1 iId)|exact I|exact I|].
      exact (TmR_refl_r _ _ _ _ V (VTy_TyV _ _ (proj1 iId)) (TmR_refl _ _ A' _ z V (tmR ix))). }
    assert (kr : SkTm Γ (tId A x y) (tRefl A' z)) by (split; [reflexivity|intros; reflexivity]).
    pose proof (VTy_idinst _ _ _ _ _ _ iP (skTm Hy) iy kr ir) as iPe.
    apply VTm_intro; [exact iPe|exact I|exact (proj1 (proj2 ihr))|].
    exact (TmR_idElim_refl _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iP) (VTy_TyV _ _ iPe) (skTm Hx) (skTm Hy)
      (tmR ixy) (tmR ihr)).
  - intros Γ g A A' B B' HA hA HAA hAA HBB hBB.
    pose proof (proj1 (proj1 (skTmEq HAA))) as eA; pose proof (proj1 (proj2 (skTmEq HAA))) as eA'.
    pose proof (proj1 (proj1 (skTmEq HBB))) as eB; pose proof (proj1 (proj2 (skTmEq HBB))) as eB'.
    apply code_univ; [|cbn [esk]; rewrite eA, eB; reflexivity|cbn [esk]; rewrite eA', eB'; reflexivity].
    exact (VTyEq_SigW _ _ _ _ _ _ (univ_ty _ _ _ hAA eA eA') (univ_ty _ _ _ hBB eB eB')).
  - intros Γ g A A' A'' B B' B'' a a' b b' _ iA _ iB _ _ _ _ _ _ _ _ _ _ _ _ Ha ia Hb ib Ha1 _ Hb1 _ Ha2 _ Hb2 _.
    pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_SigW _ _ _ _ iA iB)|exact I|exact I|].
    intros σ ξ σ' ξ' HE.
    assert (ka : esk (B[a..]) = esk B) by
      (apply esk_subst'; apply sk_free_scons; [exact (proj1 (skTm Ha1))|exact sk_free_ids]).
    assert (ka' : esk (B[a'..]) = esk B) by
      (apply esk_subst'; apply sk_free_scons; [exact (proj1 (skTm Ha2))|exact sk_free_ids]).
    assert (kB' : esk (B'[a..]) = esk B') by
      (apply esk_subst'; apply sk_free_scons; [exact (proj1 (skTm Ha1))|exact sk_free_ids]).
    assert (kB'' : esk (B''[a'..]) = esk B'') by
      (apply esk_subst'; apply sk_free_scons; [exact (proj1 (skTm Ha2))|exact sk_free_ids]).
    pose proof (SkTm_esk _ _ _ _ _ _ _ _ (proj1 (skTmEq Ha)) (skTm Ha1) HE) as e1.
    pose proof (SkTm_esk _ _ _ _ _ _ _ _ (proj2 (skTmEq Ha)) (skTm Ha2) HE) as e2.
    pose proof (SkTm_esk _ _ _ _ _ _ _ _ (proj1 (skTmEq Hb)) (skTm Hb1) HE) as e3.
    pose proof (SkTm_esk _ _ _ _ _ _ _ _ (proj2 (skTmEq Hb)) (skTm Hb2) HE) as e4.
    rewrite ka, kB' in e3; rewrite ka, kB'' in e4.
    exact (TmR_pairW _ _ _ _ _ _ _ _ _ _ _ _ V (eq_sym e1) (eq_sym e2) (eq_sym e3) (eq_sym e4)
      (proj1 (skTmEq Ha)) (proj2 (skTmEq Ha)) (proj1 (skTmEq Hb)) (proj2 (skTmEq Hb)) (tmR ia) (tmR ib) _ _ _ _ HE).
  - intros Γ r g A B C C' t t' u u' _ iA _ iB _ iC Ht it Hu iu; pose proof (VTy_ctx _ _ iA) as V.
    pose proof (VTy_inst1 _ _ _ _ (proj1 iC) (proj1 (skTmEq Ht)) (VTmEq_refl_l _ _ _ _ it)) as iCt.
    apply VTm_intro; [exact iCt|exact I|exact I|].
    exact (TmR_prodRec _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (VTy_SigW _ _ _ _ iA iB)) (VTy_TyV _ _ (proj1 iC))
      (VTy_TyV _ _ iCt) (eq_sym (VTyEq_esk _ _ _ iC)) (proj1 (skTmEq Ht)) (proj2 (skTmEq Ht))
      (proj1 (skTmEq Hu)) (proj2 (skTmEq Hu)) (tmR it) (tmR iu)).
  - intros Γ r g A B C A' B' a b u HA iA HB iB _ iC HA' iA' HB' iB' HS iS Ha ia Hb ib Ha' ia' Hb' ib' Hu iu.
    pose proof (VTy_ctx _ _ iA) as V.
    pose proof (wfTermConv (wfTermPairW (gr := g) HA' HB' Ha' Hb') (TypeSym HS)) as Hp.
    assert (ip' : VTmEq Γ (tSigW g A' B') (tPairW g A' B' a b) (tPairW g A' B' a b)).
    { apply VTm_intro; [exact (VTy_SigW _ _ _ _ iA' iB')|exact I|exact I|].
      exact (TmR_pairW _ _ _ _ _ _ _ _ _ _ _ _ V eq_refl eq_refl eq_refl eq_refl
        (skTm Ha') (skTm Ha') (skTm Hb') (skTm Hb') (tmR ia') (tmR ib')). }
    pose proof (VTmEq_conv _ _ _ _ _ ip' (VTyEq_sym _ _ _ iS)) as ip.
    pose proof (VTy_inst1 _ _ _ _ iC (skTm Hp) ip) as iCp.
    apply VTm_intro; [exact iCp|exact I|exact (DeepPart_subst _ _ _ _ (SubV_two _ _ _ _ _ (skTm Ha) ia (skTm Hb) ib)
      (proj1 (proj2 iu)))|].
    exact (TmR_prodRec_beta _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ (VTy_SigW _ _ _ _ iA iB)) (VTy_TyV _ _ iC) (VTy_TyV _ _ iCp)
      (skTm Hp) (skTm Ha') (skTm Hb') (skTm Hu) (tmR ip) (tmR iu)).
  - intros Γ A A' HAA hAA.
    pose proof (proj1 (proj1 (skTmEq HAA))) as eA; pose proof (proj1 (proj2 (skTmEq HAA))) as eA'.
    apply code_univ; [|cbn [esk]; rewrite eA; reflexivity|cbn [esk]; rewrite eA'; reflexivity].
    exact (VTyEq_List _ _ _ (univ_ty _ _ _ hAA eA eA')).
  - intros Γ A A' A'' _ iA _ iA' _ iA''.
    apply VTm_intro; [exact (VTy_List _ _ iA)|exact I|exact I|].
    exact (TmR_nil _ _ _ _ (eq_sym (VTyEq_esk _ _ _ iA')) (eq_sym (VTyEq_esk _ _ _ iA''))).
  - intros Γ A A' A'' hd hd' tl tl' _ iA _ iA' _ iA'' Hh ih Ht it.
    apply VTm_intro; [exact (VTy_List _ _ iA)|exact I|exact I|].
    exact (TmR_cons _ _ _ _ _ _ _ _ (eq_sym (VTyEq_esk _ _ _ iA')) (eq_sym (VTyEq_esk _ _ _ iA''))
      (proj1 (skTmEq Hh)) (proj2 (skTmEq Hh)) (proj1 (skTmEq Ht)) (proj2 (skTmEq Ht)) (tmR ih) (tmR it)).
  - intros Γ gp gq gr A A' P P' hn hn' hc hc' l l' _ iA _ _ _ iP Hn in_ Hc ic Hl il; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_inst1 _ _ _ _ (proj1 iP) (proj1 (skTmEq Hl)) (VTmEq_refl_l _ _ _ _ il))|exact I|exact I|].
    exact (TmR_listElim _ _ _ _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ (proj1 iP)) (eq_sym (VTyEq_esk _ _ _ iP))
      (proj1 (skTmEq Hn)) (proj2 (skTmEq Hn)) (proj1 (skTmEq Hc)) (proj2 (skTmEq Hc)) (proj1 (skTmEq Hl)) (proj2 (skTmEq Hl))
      (tmR in_) (tmR ic) (tmR il)).
  - intros Γ gp gq gr A P hn hc A' _ iA _ iP Hn in_ _ _ _ _ _ iAA; pose proof (VTy_ctx _ _ iA) as V.
    pose proof (eq_sym (VTyEq_esk _ _ _ iAA)) as eA.
    assert (inl : VTmEq Γ (tList A) (tNil A') (tNil A')) by
      (apply VTm_intro; [exact (VTy_List _ _ iA)|exact I|exact I|exact (TmR_nil _ _ _ _ eA eA)]).
    pose proof (VTy_inst1 _ _ _ _ iP (SkTm_nil _ _ _ eA) inl) as iPn.
    apply VTm_intro; [exact iPn|exact I|exact (proj1 (proj2 in_))|].
    exact (TmR_listElim_nil _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iP) (VTy_TyV _ _ iPn) eA (skTm Hn) (tmR in_)).
  - intros Γ gp gq gr A P hn hc A' hd tl _ iA _ iP Hn in_ Hc ic _ _ _ iAA Hh ih Ht it; pose proof (VTy_ctx _ _ iA) as V.
    pose proof (eq_sym (VTyEq_esk _ _ _ iAA)) as eA.
    assert (icn : VTmEq Γ (tList A) (tCons A' hd tl) (tCons A' hd tl)) by
      (apply VTm_intro; [exact (VTy_List _ _ iA)|exact I|exact I|
        exact (TmR_cons _ _ _ _ _ _ _ _ eA eA (skTm Hh) (skTm Hh) (skTm Ht) (skTm Ht) (tmR ih) (tmR it))]).
    pose proof (VTy_inst1 _ _ _ _ iP (SkTm_cons _ _ _ _ _ eA) icn) as iPc.
    apply VTm_intro; [exact iPc|exact I|exact I|].
    exact (TmR_listElim_cons _ _ _ _ _ _ _ _ _ _ _ V (VTy_TyV _ _ iA) (VTy_TyV _ _ iP) (VTy_TyV _ _ iPc) eA
      (skTm Hn) (skTm Hc) (skTm Hh) (skTm Ht) (tmR in_) (tmR ic) (tmR ih) (tmR it)).
  - intros Γ P P' _ iP; pose proof (VTy_ctx _ _ (proj1 iP)) as V.
    apply VTm_intro; [exact (VTy_U _ _ V)|exact I|exact I|exact (TmR_Prf_code _ _ _ (tmR iP))].
  - intros Γ A A' B B' _ iA _ iAA _ iB; pose proof (VTy_ctx _ _ iA) as V.
    apply VTm_intro; [exact (VTy_Prop _ V)|exact I|exact I|exact (TmR_Pall _ _ _ _ _ V iAA (tmR iB))].
  - intros Γ P t u _ _ _ it _ iu.
    apply VTm_intro; [exact (proj1 it)|exact (proj1 (proj2 it))|exact (proj1 (proj2 iu))|].
    exact (TmR_proof_irr _ _ _ _ _ _ (tmR it)).
  - intros Γ A A' e e' _ iA _ _ _ ie _ _.
    apply VTm_intro; [exact iA|exact I|exact I|exact (TmR_PAbsurd _ _ _ _ _ _ (tmR ie))].
  - intros Γ t A _ h; exact h.
  - intros Γ t t' A B _ h _ hAB; exact (VTmEq_conv _ _ _ _ _ h hAB).
  - intros Γ t t' A _ h; exact (VTmEq_sym _ _ _ _ h).
  - intros Γ t t' t'' A _ h _ h'; exact (VTmEq_trans _ _ _ _ _ h h').
Qed.
