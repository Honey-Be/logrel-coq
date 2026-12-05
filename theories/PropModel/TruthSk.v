(** * Stage J7: the truth model, part 3: skeletons of well-typed terms

    The information of a well-typed term has the skeleton of its type ([esk]), and every
    term (as opposed to a type that is not in a universe) has skeleton [kN] as a type. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping.
From LogRel.PropModel Require Import TruthModel TruthPER.
Import DeclarativeTypingData.

Definition GoodEnv (ξ : nat -> D) : Prop := forall x, DE (ξ x) (ξ x).

Definition SkEnv (Γ : context) (ξ : nat -> D) : Prop :=
  forall n T, in_ctx Γ n T -> projT1 (ξ n) = esk T.

Lemma good_scons ξ d : GoodEnv ξ -> DE d d -> GoodEnv (d .: ξ).
Proof. intros H h [|x]; cbn; [exact h|apply H]. Qed.

Lemma good_ev ξ t σ : GoodEnv ξ -> GoodEnv (ev t σ ξ .: ξ).
Proof. intros H; apply good_scons; [exact H|now apply ev_proper]. Qed.

Lemma good_dflt ξ k : GoodEnv ξ -> GoodEnv (existT Sem k (dflt k) .: ξ).
Proof. intros H; apply good_scons; [exact H|apply DE_existT, dflt_SE]. Qed.

Lemma good_shift ξ : GoodEnv ξ -> GoodEnv (↑ >> ξ).
Proof. intros H x; apply H. Qed.

Lemma esk_ren' t (ρ : nat -> nat) : esk t⟨ρ⟩ = esk t.
Proof. apply esk_ren. Qed.

Lemma esk_subst' t τ : sk_free τ -> esk t[τ] = esk t.
Proof. apply esk_subst. Qed.

Lemma sk_scons Γ A ξ d : SkEnv Γ ξ -> projT1 d = esk A -> SkEnv (Γ,,A) (d .: ξ).
Proof.
  intros H h n T i; inversion i; subst; cbn.
  - now rewrite esk_ren.
  - rewrite esk_ren; now apply H.
Qed.

Lemma sk_nil ξ : SkEnv ε ξ.
Proof. intros n T i; inversion i. Qed.

Ltac sk_free_tac := repeat first
  [ apply sk_free_up
  | apply sk_free_scons; [first [assumption|reflexivity]|]
  | intros ?; reflexivity ].

Ltac esk_simp := repeat first
  [ rewrite esk_ren' | rewrite esk_ren
  | rewrite esk_subst' by sk_free_tac | rewrite esk_subst by sk_free_tac ].

(** ** Skeletons of the information operations *)

Lemma dlam_sk a b f : projT1 (dlam a b f) = mkA a b.
Proof. unfold dlam, mkA; destruct (isN b); reflexivity. Qed.

Lemma dpair_sk a b x y : projT1 (dpair a b x y) = mkS a b.
Proof. unfold dpair, mkS; destruct (andb (isN a) (isN b)); reflexivity. Qed.

Lemma dnil_sk a : projT1 (dnil a) = mkL a.
Proof. unfold dnil, mkL; destruct (isN a); reflexivity. Qed.

Lemma dcons_sk a x y : projT1 (dcons a x y) = mkL a.
Proof. unfold dcons, mkL; destruct (isN a); reflexivity. Qed.

Lemma dapp_sk' d t x ka kb : projT1 d = mkA ka kb -> projT1 (dapp d t x) = kb.
Proof. intros e; rewrite (D_eta _ d e); apply dapp_sk. Qed.

Lemma dapp2_sk d t x u y ka kb kc : projT1 d = mkA ka (mkA kb kc) ->
  projT1 (dapp (dapp d t x) u y) = kc.
Proof. intros e; eapply dapp_sk', dapp_sk', e. Qed.

Lemma dapp3_sk d t x u y v z ka kb kc kd : projT1 d = mkA ka (mkA kb (mkA kc kd)) ->
  projT1 (dapp (dapp (dapp d t x) u y) v z) = kd.
Proof. intros e; eapply dapp_sk', dapp_sk', dapp_sk', e. Qed.

Lemma dfst_sk' d ka kb : projT1 d = mkS ka kb -> projT1 (dfst d) = ka.
Proof. intros e; rewrite (D_eta _ d e); apply dfst_sk. Qed.

Lemma dsnd_sk' d ka kb : projT1 d = mkS ka kb -> projT1 (dsnd d) = kb.
Proof. intros e; rewrite (D_eta _ d e); apply dsnd_sk. Qed.

Lemma dapp_dlam_sk a b f t x : projT1 (dapp (dlam a b f) t x) = b.
Proof.
  unfold dlam; destruct (isN b) eqn:e; [apply isN_true in e; now subst|reflexivity].
Qed.

(** ** Skeletons under substitution *)

Lemma ev_sk_inst1 t a σ ξ : esk a = kN -> GoodEnv ξ ->
  projT1 (ev t[a..] σ ξ) = projT1 (ev t (a[σ] .: σ) (ev a σ ξ .: ξ)).
Proof.
  intros ea hg; apply (ev_subst_gen t (a..) σ ξ (a[σ] .: σ) (ev a σ ξ .: ξ)).
  - now apply sk_free_scons; [|intros ?; reflexivity].
  - exact hg.
  - intros [|x]; reflexivity.
  - intros [|x]; cbn; [now apply ev_proper|apply hg].
Qed.

Lemma ev_sk_inst2 t a b σ ξ : esk a = kN -> esk b = kN -> GoodEnv ξ ->
  projT1 (ev t[b .: a..] σ ξ) = projT1 (ev t (b[σ] .: (a[σ] .: σ)) (ev b σ ξ .: (ev a σ ξ .: ξ))).
Proof.
  intros ea eb hg; apply (ev_subst_gen t (b .: a..) σ ξ).
  - apply sk_free_scons; [exact eb|]; now apply sk_free_scons; [|intros ?; reflexivity].
  - exact hg.
  - intros [|[|x]]; reflexivity.
  - intros [|[|x]]; cbn; [now apply ev_proper|now apply ev_proper|apply hg].
Qed.

Lemma ev_sk_ren1 t a d σ ξ : GoodEnv ξ -> projT1 (ev t⟨↑⟩ (a .: σ) (d .: ξ)) = projT1 (ev t σ ξ).
Proof. intros hg; apply (ev_ren_gen t ↑ (a .: σ) (d .: ξ) σ ξ); [reflexivity|intros x; apply hg]. Qed.

(** ** The skeleton facts *)

Definition SkTy (Γ : context) (A : term) : Prop :=
  forall σ ξ, GoodEnv ξ -> SkEnv Γ ξ -> projT1 (ev A σ ξ) = kT (esk A).
Definition SkTm (Γ : context) (A t : term) : Prop :=
  esk t = kN /\ forall σ ξ, GoodEnv ξ -> SkEnv Γ ξ -> projT1 (ev t σ ξ) = esk A.
Definition SkTyEq (Γ : context) (A B : term) : Prop := esk A = esk B /\ SkTy Γ A /\ SkTy Γ B.
Definition SkTmEq (Γ : context) (A t u : term) : Prop := SkTm Γ A t /\ SkTm Γ A u.

Lemma sk_facts : WfDeclInductionConcl (fun _ => True) SkTy SkTm SkTyEq SkTmEq.
Proof.
  apply WfDeclInduction.
  (* contexts *)
  - constructor.
  - constructor.
  (* types *)
  - intros Γ _ _ σ ξ _ _; reflexivity.
  - intros Γ gr A B _ _ _ _ σ ξ _ _; reflexivity.
  - intros Γ _ _ σ ξ _ _; reflexivity.
  - intros Γ _ _ σ ξ _ _; reflexivity.
  - intros Γ gr A B _ _ _ _ σ ξ _ _; reflexivity.
  - intros Γ A x y _ _ _ _ _ _ σ ξ _ _; reflexivity.
  - intros Γ gr A B _ _ _ _ σ ξ _ _; reflexivity.
  - intros Γ A _ _ σ ξ _ _; reflexivity.
  - intros Γ _ _ σ ξ _ _; reflexivity.
  - intros Γ P _ _ σ ξ _ _; reflexivity.
  - intros Γ A _ [eA hA] σ ξ hg hs; rewrite (hA σ ξ hg hs), eA; reflexivity.
  (* terms *)
  - intros Γ n decl _ _ i; split; [reflexivity|]; intros σ ξ _ hs; exact (hs n decl i).
  - intros Γ gr A B _ [eA _] _ [eB _]; split; [cbn; now rewrite eA, eB|].
    intros σ ξ _ _; cbn; now rewrite eA, eB.
  - intros Γ gr A B t _ _ _ [_ ht]; split; [reflexivity|]; intros σ ξ hg hs; cbn [ev]; cbv zeta.
    rewrite dlam_sk, ht; [reflexivity|now apply good_dflt|now apply sk_scons].
  - intros Γ gr f a A B _ [_ hf] _ [ea _]; split; [reflexivity|]; intros σ ξ hg hs; cbn [ev].
    rewrite (dapp_sk' _ _ _ (esk A) (esk B) (hf σ ξ hg hs)); symmetry; esk_simp; reflexivity.
  - intros Γ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ n _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ gp gq P hz hs n _ _ _ _ _ _ _ [en _]; split; [reflexivity|]; intros; cbn [ev projT1].
    symmetry; esk_simp; reflexivity.
  - intros Γ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ P e _ _ _ [ee _]; split; [reflexivity|]; intros; cbn [ev projT1]; symmetry; esk_simp; reflexivity.
  - intros Γ gr A B _ [eA _] _ [eB _]; split; [cbn; now rewrite eA, eB|].
    intros σ ξ _ _; cbn; now rewrite eA, eB.
  - intros Γ gr A B a b _ _ _ _ _ _ _ _; split; [reflexivity|]; intros; cbn [ev]; apply dpair_sk.
  - intros Γ gr A B p _ [_ hp]; split; [reflexivity|]; intros σ ξ hg hs; cbn [ev].
    exact (dfst_sk' _ _ _ (hp σ ξ hg hs)).
  - intros Γ gr A B p _ [_ hp]; split; [reflexivity|]; intros σ ξ hg hs; cbn [ev].
    rewrite (dsnd_sk' _ _ _ (hp σ ξ hg hs)); symmetry; esk_simp; reflexivity.
  - intros Γ A x y _ _ _ _ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ A x _ _ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ A x P hr y e _ _ _ [ex _] _ _ _ [_ hr'] _ [ey _] _ [ee _]; split; [reflexivity|].
    intros σ ξ hg hs; cbn [ev]; rewrite (hr' σ ξ hg hs); esk_simp; reflexivity.
  - intros Γ gr A B _ [eA _] _ [eB _]; split; [cbn; now rewrite eA, eB|].
    intros σ ξ _ _; cbn; now rewrite eA, eB.
  - intros Γ gr A B a b _ _ _ _ _ _ _ _; split; [reflexivity|]; intros; cbn [ev]; apply dpair_sk.
  - intros Γ r gr A B C t u _ _ _ _ _ _ _ [et _] _ _; split; [reflexivity|]; intros; cbn [ev projT1].
    symmetry; esk_simp; reflexivity.
  - intros Γ A _ [eA _]; split; [cbn; now rewrite eA|]; intros σ ξ _ _; cbn; now rewrite eA.
  - intros Γ A _ _; split; [reflexivity|]; intros; cbn [ev]; apply dnil_sk.
  - intros Γ A hd tl _ _ _ _ _ _; split; [reflexivity|]; intros; cbn [ev]; apply dcons_sk.
  - intros Γ gp gq gr A P hn hc l _ _ _ _ _ _ _ _ _ [el _]; split; [reflexivity|]; intros; cbn [ev projT1].
    symmetry; esk_simp; reflexivity.
  - intros Γ P _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ A B _ _ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ A B t _ _ _ _ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ f a A B _ _ _ _ _ _ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ A e _ _ _ _; split; [reflexivity|]; intros; reflexivity.
  - intros Γ t A B _ [et ht] _ [eAB _]; split; [exact et|]; intros σ ξ hg hs.
    rewrite (ht σ ξ hg hs); exact eAB.
  (* type conversion *)
  - intros Γ gr A B C D _ _ _ [eAB _] _ [eCD _]; split; [cbn; now rewrite eAB, eCD|split]; intros σ ξ _ _; reflexivity.
  - intros Γ gr A B C D _ _ _ [eAB _] _ [eCD _]; split; [cbn; now rewrite eAB, eCD|split]; intros σ ξ _ _; reflexivity.
  - intros Γ A A' x x' y y' _ _ _ _ _ _; split; [reflexivity|split]; intros σ ξ _ _; reflexivity.
  - intros Γ gr A B C D _ _ _ [eAB _] _ [eCD _]; split; [cbn; now rewrite eAB, eCD|split]; intros σ ξ _ _; reflexivity.
  - intros Γ A A' _ [e _]; split; [cbn; now rewrite e|split]; intros σ ξ _ _; reflexivity.
  - intros Γ P P' _ _; split; [reflexivity|split]; intros σ ξ _ _; reflexivity.
  - intros Γ A _ hA; split; [reflexivity|split]; exact hA.
  - intros Γ A B _ [[eA hA] [eB hB]]; split; [congruence|split]; intros σ ξ hg hs;
      [rewrite (hA σ ξ hg hs), eA|rewrite (hB σ ξ hg hs), eB]; reflexivity.
  - intros Γ A B _ [e [hA hB]]; split; [now symmetry|split; assumption].
  - intros Γ A B C _ [e [hA hB]] _ [e' [hB' hC]]; split; [congruence|split; assumption].
  (* term conversion *)
  - intros Γ gr a t A B _ _ _ [et ht] _ [ea ha]; split; split.
    + reflexivity.
    + intros σ ξ hg hs; cbn [ev]; cbv zeta.
      rewrite dapp_dlam_sk, ht; [symmetry; esk_simp; reflexivity|now apply good_dflt|now apply sk_scons].
    + esk_simp; exact et.
    + intros σ ξ hg hs; rewrite (ev_sk_inst1 _ _ _ _ ea hg).
      rewrite (ht _ _ (good_ev _ _ _ hg) (sk_scons _ _ _ _ hs (ha σ ξ hg hs))).
      symmetry; esk_simp; reflexivity.
  - intros Γ gr A B C D _ [eA _] _ [[eA' _] [eB _]] _ [[eC _] [eD _]]; split; split;
      [cbn; now rewrite eA, eC|intros; cbn; now rewrite eA, eC|cbn; now rewrite eB, eD
      |intros; cbn; now rewrite eB, eD].
  - intros Γ gr a b f g A B _ [[_ hf] [_ hg']] _ [[ea _] _]; split; split; [reflexivity| |reflexivity| ];
      intros σ ξ hgd hs; cbn [ev];
      [rewrite (dapp_sk' _ _ _ (esk A) (esk B) (hf σ ξ hgd hs))
      |rewrite (dapp_sk' _ _ _ (esk A) (esk B) (hg' σ ξ hgd hs))]; symmetry; esk_simp; reflexivity.
  - intros Γ gr t u A A' A'' B _ _ _ [e' _] _ [e'' _] _ [[_ ht] [_ hu]]; split; split;
      [reflexivity| |reflexivity| ]; intros σ ξ hg hs; cbn [ev]; cbv zeta.
    + rewrite dlam_sk, ht; [cbn; now rewrite e'|now apply good_dflt|apply sk_scons; [exact hs|exact (eq_sym e')]].
    + rewrite dlam_sk, hu; [cbn; now rewrite e''|now apply good_dflt|apply sk_scons; [exact hs|exact (eq_sym e'')]].
  - intros Γ gr f A B _ [ef hf]; split; split; [reflexivity| |exact ef|exact hf].
    intros σ ξ hg hs; cbn [ev]; cbv zeta; rewrite dlam_sk; cbn [ev].
    erewrite dapp_sk'; [reflexivity|]. rewrite ev_sk_ren1 by exact hg. exact (hf σ ξ hg hs).
  - intros Γ n n' _ _; split; split; first [reflexivity|intros; reflexivity].
  - intros Γ gp gq P P' hz hz' hs hs' n n' _ [eP _] _ _ _ _ _ [[en _] _]; split; split;
      [reflexivity| |reflexivity| ]; intros; cbn [ev projT1]; esk_simp; congruence.
  - intros Γ gp gq P hz hs _ _ _ [ez hz'] _ _; split; split; [reflexivity| |exact ez|exact hz'].
    intros; cbn [ev projT1]; esk_simp; reflexivity.
  - intros Γ gp gq P hz hs n _ _ _ _ _ [_ hs'] _ [en _]; split; split;
      [reflexivity| |reflexivity| ].
    + intros; cbn [ev projT1]; esk_simp; reflexivity.
    + intros σ ξ hg hsk; cbn [ev]. rewrite (dapp2_sk _ _ _ _ _ _ _ _ (hs' σ ξ hg hsk)).
      esk_simp; reflexivity.
  - intros Γ P P' e e' _ [eP _] _ [[ee _] _]; split; split;
      [reflexivity| |reflexivity| ]; intros; cbn [ev projT1]; esk_simp; congruence.
  - intros Γ gr A B C D _ [eA _] _ [[eA' _] [eB _]] _ [[eC _] [eD _]]; split; split;
      [cbn; now rewrite eA, eC|intros; cbn; now rewrite eA, eC|cbn; now rewrite eB, eD
      |intros; cbn; now rewrite eB, eD].
  - intros Γ gr A A' A'' B B' B'' a a' b b' _ _ _ [e1 _] _ [e2 _] _ [e3 _] _ [e4 _] _ _ _ _;
      split; split; [reflexivity| |reflexivity| ]; intros; cbn [ev]; rewrite dpair_sk; cbn [esk]; congruence.
  - intros Γ gr A B p _ [ep hp]; split; split; [reflexivity| |exact ep|exact hp].
    intros; cbn [ev]; apply dpair_sk.
  - intros Γ gr A B p p' _ [[_ hp] [_ hp']]; split; split; [reflexivity| |reflexivity| ];
      intros σ ξ hg hs; cbn [ev]; [exact (dfst_sk' _ _ _ (hp σ ξ hg hs))|exact (dfst_sk' _ _ _ (hp' σ ξ hg hs))].
  - intros Γ gr A B a b _ _ _ _ _ [ea ha] _ _; split; split; [reflexivity| |exact ea|exact ha].
    intros; cbn [ev]; eapply dfst_sk'; apply dpair_sk.
  - intros Γ gr A B p p' _ [[_ hp] [_ hp']]; split; split; [reflexivity| |reflexivity| ];
      intros σ ξ hg hs; cbn [ev];
      [rewrite (dsnd_sk' _ _ _ (hp σ ξ hg hs))|rewrite (dsnd_sk' _ _ _ (hp' σ ξ hg hs))];
      symmetry; esk_simp; reflexivity.
  - intros Γ gr A B a b _ _ _ _ _ [ea _] _ [eb hb]; split; split; [reflexivity| |exact eb| ].
    + intros; cbn [ev]; erewrite dsnd_sk'; [|apply dpair_sk]. symmetry; esk_simp; reflexivity.
    + intros σ ξ hg hs; rewrite (hb σ ξ hg hs); esk_simp; reflexivity.
  - intros Γ A A' x x' y y' _ _ _ _ _ _; split; split; first [reflexivity|intros; reflexivity].
  - intros Γ A A' x x' _ _ _ _; split; split; first [reflexivity|intros; reflexivity].
  - intros Γ A A' x x' P P' hr hr' y y' e e' _ _ _ [ex _] _ _ _ [[ex' _] _] _ _
      _ [[_ hr1] [_ hr2]] _ [[ey _] [ey' _]] _ [[ee _] [ee' _]];
      split; split; [reflexivity| |reflexivity| ]; intros σ ξ hg hs; cbn [ev];
      [rewrite (hr1 σ ξ hg hs)|rewrite (hr2 σ ξ hg hs)]; esk_simp; reflexivity.
  - intros Γ A x P hr y A' z _ _ _ [ex _] _ _ _ [er hr'] _ [ey _] _ _ _ [ez _] _ _ _ _ _ _;
      split; split; [reflexivity| |exact er| ].
    + intros σ ξ hg hs; cbn [ev]; rewrite (hr' σ ξ hg hs); esk_simp; reflexivity.
    + intros σ ξ hg hs; rewrite (hr' σ ξ hg hs); esk_simp; reflexivity.
  - intros Γ gr A B C D _ [eA _] _ [[eA' _] [eB _]] _ [[eC _] [eD _]]; split; split;
      [cbn; now rewrite eA, eC|intros; cbn; now rewrite eA, eC|cbn; now rewrite eB, eD
      |intros; cbn; now rewrite eB, eD].
  - intros Γ gr A A' A'' B B' B'' a a' b b' _ _ _ _ _ _ _ _ _ _ _ _ _ [e1 _] _ [e2 _]
      _ _ _ _ _ _ _ _ _ _ _ _; split; split; [reflexivity| |reflexivity| ]; intros; cbn [ev];
      rewrite dpair_sk; [exact (eq_sym e1)|exact (eq_sym e2)].
  - intros Γ r gr A B C C' t t' u u' _ _ _ _ _ [eC _] _ [[et _] _] _ _; split; split;
      [reflexivity| |reflexivity| ]; intros; cbn [ev projT1]; esk_simp; congruence.
  - intros Γ r gr A B C A' B' a b u _ _ _ _ _ _ _ _ _ _ _ _ _ [ea ha] _ [eb hb] _ _ _ _ _ [eu hu];
      split; split; [reflexivity| | | ].
    + intros; cbn [ev projT1]; esk_simp; reflexivity.
    + esk_simp; exact eu.
    + intros σ ξ hg hs; rewrite (ev_sk_inst2 _ _ _ _ _ ea eb hg).
      assert (hs' : SkEnv (Γ,, A,, B) (ev b σ ξ .: (ev a σ ξ .: ξ))).
      { apply sk_scons; [apply sk_scons; [exact hs|exact (ha σ ξ hg hs)]|].
        rewrite (hb σ ξ hg hs); esk_simp; reflexivity. }
      rewrite (hu _ _ (good_scons _ _ (good_ev _ _ _ hg) (ev_proper _ _ _ hg)) hs').
      unfold prodRecMotive; esk_simp; reflexivity.
  - intros Γ A A' _ [[eA _] [eA' _]]; split; split;
      [cbn; now rewrite eA|intros; cbn; now rewrite eA|cbn; now rewrite eA'|intros; cbn; now rewrite eA'].
  - intros Γ A A' A'' _ _ _ [e' _] _ [e'' _]; split; split; [reflexivity| |reflexivity| ];
      intros; cbn [ev]; rewrite dnil_sk; cbn [esk]; congruence.
  - intros Γ A A' A'' hd hd' tl tl' _ _ _ [e' _] _ [e'' _] _ _ _ _; split; split;
      [reflexivity| |reflexivity| ]; intros; cbn [ev]; rewrite dcons_sk; cbn [esk]; congruence.
  - intros Γ gp gq gr A A' P P' hn hn' hc hc' l l' _ _ _ _ _ [eP _] _ _ _ _ _ [[el _] _];
      split; split; [reflexivity| |reflexivity| ]; intros; cbn [ev projT1]; esk_simp; congruence.
  - intros Γ gp gq gr A P hn hc A' _ _ _ _ _ [en hn'] _ _ _ _ _ _; split; split;
      [reflexivity| |exact en| ].
    + intros; cbn [ev projT1]; esk_simp; reflexivity.
    + intros σ ξ hg hs; rewrite (hn' σ ξ hg hs); esk_simp; reflexivity.
  - intros Γ gp gq gr A P hn hc A' hd tl _ _ _ _ _ _ _ [_ hc'] _ _ _ _ _ [ehd _] _ [etl _];
      split; split; [reflexivity| |reflexivity| ].
    + intros; cbn [ev projT1]; esk_simp; reflexivity.
    + intros σ ξ hg hs; cbn [ev]; rewrite (dapp3_sk _ _ _ _ _ _ _ _ _ _ _ (hc' σ ξ hg hs)).
      esk_simp; reflexivity.
  - intros Γ P P' _ _; split; split; first [reflexivity|intros; reflexivity].
  - intros Γ A A' B B' _ _ _ _ _ _; split; split; first [reflexivity|intros; reflexivity].
  - intros Γ P t u _ _ _ ht _ hu; split; assumption.
  - intros Γ A A' e e' _ _ _ [eAA' _] _ _ _ _; split; split; [reflexivity| |reflexivity| ];
      intros; cbn [ev projT1]; congruence.
  - intros Γ t A _ h; split; assumption.
  - intros Γ t t' A B _ [[et ht] [et' ht']] _ [eAB _]; split; split; [exact et| |exact et'| ];
      intros σ ξ hg hs; [rewrite (ht σ ξ hg hs)|rewrite (ht' σ ξ hg hs)]; exact eAB.
  - intros Γ t t' A _ [h h']; split; assumption.
  - intros Γ t t' t'' A _ [h _] _ [_ h'']; split; assumption.
Qed.
