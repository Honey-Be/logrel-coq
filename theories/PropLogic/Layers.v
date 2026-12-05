(** * Stage J7: the intuitionistic and classical layers of J

    Stage I separated a logic layer from the type theory, with Rocq derivations as
    proofs.  In J the logic is J's own [Prop], with proof terms:
    - the intuitionistic layer [ProvI P := Prov ε P] and the classical layer
      [ProvC P := Prov (ε,, Prf LEM) P⟨↑⟩] (J with a hypothesis of excluded middle);
      [ProvI] is included in [ProvC], and [ProvC] proves excluded middle and double negation
      elimination,
    - soundness of both layers for the truth model of stage J7 (propositions are ¬¬-stable
      Rocq propositions), so both are consistent,
    - a provable equality of two closed natural numbers relates terms with the same
      numeral, in both layers,
    - a proof checker: whether a term proves a proposition is decidable ([check_proof],
      which is [Decidability.check] at the type [Prf P]); it is sound and complete and,
      as a Rocq function, total,
    - induction is needed: for a variable [n], [n + 0] and [n] are not convertible
      ([add_zero_not_conv]), so [∀n. n + 0 = n] ([prov_add_zero]) has no proof by
      reflexivity and uses the induction rule. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition NeutralConvProperties LogRelConsequences.
From LogRel Require Import Decidability.
From LogRel.PropModel Require Import TruthModel TruthPER TruthSk TruthValid TruthRules TruthFund
  TruthConseq.
From LogRel.PropLogic Require Import Connectives Rules.
From LogRel.Graded Require Import ErasureFund.
Import DeclarativeTypingProperties.

#[local] Existing Instances TypingSubstLogRel TypeConstructorsInjLogRel ConvNeutralConvPosLogRel.

(** ** The two layers *)

Definition ctxC : context := ε,, tPrf pLEM.

Lemma wf_ctxC : [|- ctxC].
Proof. exact (wfc_cons wfc_nil (wfTypePrf (ty_pLEM _ wfc_nil))). Qed.

(** Intuitionistic provability. *)
Definition ProvI (P : term) : Type := Prov ε P.

(** Classical provability: from a hypothesis of excluded middle. *)
Definition ProvC (P : term) : Type := Prov ctxC P⟨↑⟩.

Lemma provI_provC P : ProvI P -> ProvC P.
Proof. exact (prov_wk1 ε (tPrf pLEM) P (wfTypePrf (ty_pLEM _ wfc_nil))). Qed.

Lemma lem_C : ProvC pLEM.
Proof. exact (prov_hyp ε pLEM (ty_pLEM _ wfc_nil)). Qed.

(** Double negation elimination from excluded middle, in any context. *)
Lemma dne_from_lem Γ P : [Γ |- P : tProp] -> Prov Γ pLEM -> Prov Γ (pImp (pNot (pNot P)) P).
Proof.
  intros hP l; pose proof (wfc_ty hP) as hΓ.
  pose proof (ty_pNot _ _ (ty_pNot _ _ hP)) as hNN; pose proof (wfTypePrf hNN) as hA.
  apply imp_intro; [exact hNN|exact hP|].
  pose proof (ty_prop_wk1 _ _ _ hA hP) as hP1; pose proof (ty_pNot _ _ hP1) as hN1.
  pose proof (wfc_ty hP1) as hΓ1.
  pose proof (prov_wk1 _ _ _ hA l) as l1; rewrite pLEM_ren in l1.
  pose proof (all_elim _ tProp (pOr (tRel 0) (pNot (tRel 0))) P⟨↑⟩ (wfTypeProp hΓ1)
    (ty_pOr _ _ _ (ty_rel0_prop _ hΓ1) (ty_pNot _ _ (ty_rel0_prop _ hΓ1))) l1 hP1) as o.
  rewrite pOr_subst, pNot_subst in o.
  assert (e0 : (tRel 0)[P⟨↑⟩..] = P⟨↑⟩) by reflexivity; rewrite e0 in o.
  apply (or_elim _ _ _ _ hP1 hN1 hP1 o).
  - exact (imp_intro _ _ _ hP1 hP1 (prov_hyp _ _ hP1)).
  - apply imp_intro; [exact hN1|exact hP1|].
    pose proof (wfTypePrf hN1) as hB.
    pose proof (prov_wk1 _ _ _ hB (prov_hyp _ _ hNN)) as h2.
    rewrite !pNot_ren in h2.
    pose proof (prov_hyp _ _ hN1) as n2; rewrite pNot_ren in n2.
    pose proof (ty_prop_wk1 _ _ _ hB hP1) as hP2.
    pose proof (ty_pNot _ _ hP2) as hN2.
    pose proof (wfc_ty hP2) as hΓ2.
    exact (false_elim _ _ hP2 (imp_elim _ _ _ hN2 (ty_pFalse _ hΓ2) h2 n2)).
Qed.

Lemma dne_C P : [ε |- P : tProp] -> ProvC (pImp (pNot (pNot P)) P).
Proof.
  intros hP; unfold ProvC; rewrite pImp_ren, !pNot_ren.
  pose proof lem_C as l; unfold ProvC in l; rewrite pLEM_ren in l.
  exact (dne_from_lem _ _ (ty_prop_wk1 _ _ _ (wfTypePrf (ty_pLEM _ wfc_nil)) hP) l).
Qed.

(** [∀X:Prop. ¬¬X → X] in the classical layer. *)
Definition pDNE : term := tPall tProp (pImp (pNot (pNot (tRel 0))) (tRel 0)).

Lemma dne_all_C : ProvC pDNE.
Proof.
  unfold ProvC; change pDNE⟨↑⟩ with pDNE; unfold pDNE.
  pose proof wf_ctxC as hΓ; pose proof (ty_rel0_prop _ hΓ) as hX.
  apply all_intro; [exact (wfTypeProp hΓ)|exact (ty_pImp _ _ _ (ty_pNot _ _ (ty_pNot _ _ hX)) hX)|].
  apply dne_from_lem; [exact hX|].
  pose proof lem_C as l; unfold ProvC in l; rewrite pLEM_ren in l.
  pose proof (prov_wk1 _ _ _ (wfTypeProp hΓ) l) as l1; rewrite pLEM_ren in l1; exact l1.
Qed.

(** ** Soundness for the truth model *)

Theorem provI_sound P : ProvI P -> forall σ ξ, GoodEnv ξ -> as_ kP (ev P σ ξ).
Proof.
  intros [p hp] σ ξ hg; exact (TmR_prf_truth _ _ _ _ _ _ _ _ (tmR (tmFund hp)) (ER_nil σ ξ hg)).
Qed.

Lemma ER_ctxC σ ξ : GoodEnv ξ -> ER ctxC (tRel 0 .: σ) (dN .: ξ) (tRel 0 .: σ) (dN .: ξ).
Proof.
  intros hg; apply ER_cons; [exact (ER_nil σ ξ hg)|exact dN_DE|exact dN_DE|reflexivity|reflexivity|].
  apply RD_Prf, truth_pLEM, hg.
Qed.

Theorem provC_sound P : ProvC P -> forall σ ξ, GoodEnv ξ -> as_ kP (ev P σ ξ).
Proof.
  intros [p hp] σ ξ hg.
  pose proof (TmR_prf_truth _ _ _ _ _ _ _ _ (tmR (tmFund hp)) (ER_ctxC σ ξ hg)) as h.
  exact (proj1 (truth_wk1 P _ _ σ ξ hg) h).
Qed.

Theorem provI_consistent : ProvI pFalse -> False.
Proof. intros h; exact (pFalse_false tRel _ (provI_sound _ h tRel _ good_dN)). Qed.

Theorem provC_consistent : ProvC pFalse -> False.
Proof. intros h; exact (pFalse_false tRel _ (provC_sound _ h tRel _ good_dN)). Qed.

(** ** Provable equalities of natural numbers *)

Lemma sevaln_NatR t k : sevaln t k -> NatR t t.
Proof.
  induction 1 as [t r|t t' k r _ IH].
  - apply natR0; constructor; exact r.
  - eapply natRS; [constructor; exact r|constructor; exact r|exact IH].
Qed.

Lemma NatR_sevaln_eq t u k m : NatR t u -> sevaln t k -> sevaln u m -> k = m.
Proof.
  intros h st; revert u m h; induction st as [t r|t t' k r st IH]; intros u m h su.
  - destruct h as [? ? rt ru|? ? t1 u1 rt ru h1].
    + destruct su as [? r'|? u' m' r' _]; [reflexivity|].
      exfalso; exact (rd_zero_succ _ _ ru (inhabits r')).
    + exfalso; exact (rd_zero_succ _ _ (inhabits r) rt).
  - destruct h as [? ? rt ru|? ? t1 u1 rt ru h1].
    + exfalso; exact (rd_zero_succ _ _ rt (inhabits r)).
    + pose proof (rd_succ_inj _ _ _ (inhabits r) rt) as e; subst t1.
      destruct su as [? r'|? u' m' r' su'].
      * exfalso; exact (rd_zero_succ _ _ (inhabits r') ru).
      * pose proof (rd_succ_inj _ _ _ (inhabits r') ru) as e; subst u1.
        f_equal; exact (IH _ _ h1 su').
Qed.

(** Truth of a Leibniz equality of natural numbers: transport along any stable predicate
    that respects the interpretation of [ℕ]. *)
Lemma truth_pEq_nat a b σ ξ (C : term -> Prop) : GoodEnv ξ ->
  (forall t t', NatR t t' -> (C t <-> C t')) -> (forall t, Stable (C t)) ->
  as_ kP (ev (pEq tNat a b) σ ξ) -> C a[σ] -> C b[σ].
Proof.
  intros hg hC hS h ca.
  unfold pEq in h; cbn [ev esk mkA isN] in h; unfold dty in h; rewrite !as_self in h.
  set (va := (fun t (_ : unit) => C t) : Sem (kA kN kP)).
  assert (hva : SE (kA kN kP) va va) by (cbn; intros; reflexivity).
  assert (hRA : PiR kN kP pg NatRel (fun _ _ => PropRel) tZero va tZero va).
  { intros t vt t' vt' _ _ r; cbn; unfold va, PropRel.
    split; [apply hS|split; [apply hS|exact (hC _ _ r)]]. }
  specialize (h tZero va hva hRA).
  pose proof (good_scons _ _ hg (DE_existT _ _ _ hva)) as hg1.
  pose proof (proj1 (truth_pimp _ _ _ _ hg1) h) as h'.
  assert (ea : forall t, as_ kP (ev (tApp pg (tRel 0) t⟨↑⟩) (tZero .: σ) (existT Sem (kA kN kP) va .: ξ)) = C t[σ]).
  { intros t; cbn [ev dapp scons]; rewrite as_self; unfold va; f_equal; asimpl; reflexivity. }
  rewrite !ea in h'; exact (h' ca).
Qed.

Lemma true_nat_eq a b k m : (forall σ ξ, GoodEnv ξ -> as_ kP (ev (pEq tNat a b) σ ξ)) ->
  sevaln a k -> sevaln b m -> k = m.
Proof.
  intros h sa sb.
  assert (nn : ~ ~ NatR b a).
  { pose proof (truth_pEq_nat a b tRel _ (fun t => ~ ~ NatR t a) good_dN) as T.
    rewrite !instId'_term in T; apply T.
    - intros t t' r; split; intros nt nt'; apply nt; intros q; apply nt'.
      + exact (NatR_trans _ _ _ (NatR_sym _ _ r) q).
      + exact (NatR_trans _ _ _ r q).
    - intros t nnn nt; apply nnn; intros c; exact (c nt).
    - apply h, good_dN.
    - intros n; exact (n (sevaln_NatR _ _ sa)). }
  destruct (PeanoNat.Nat.eq_dec k m) as [e|ne]; [exact e|exfalso].
  apply nn; intros r; apply ne; symmetry; exact (NatR_sevaln_eq _ _ _ _ r sb sa).
Qed.

Theorem provI_nat_eq a b k m : ProvI (pEq tNat a b) -> sevaln a k -> sevaln b m -> k = m.
Proof. intros h; apply true_nat_eq; exact (provI_sound _ h). Qed.

Theorem provC_nat_eq a b k m : ProvC (pEq tNat a b) -> sevaln a k -> sevaln b m -> k = m.
Proof. intros h; apply true_nat_eq; exact (provC_sound _ h). Qed.

(** ** The proof checker *)

Definition check_proof Γ p P (hΓ : [|- Γ]) (hP : [Γ |- P : tProp]) :
  [Γ |- p : tPrf P] + ¬ [Γ |- p : tPrf P] :=
  check Γ p (tPrf P) hΓ (wfTypePrf hP).

Lemma check_proof_sound Γ p P hΓ hP d : check_proof Γ p P hΓ hP = inl d -> Prov Γ P.
Proof. intros _; exact (p; d). Qed.

Lemma check_proof_complete Γ p P hΓ hP : [Γ |- p : tPrf P] -> ∑ d, check_proof Γ p P hΓ hP = inl d.
Proof.
  intros hp; destruct (check_proof Γ p P hΓ hP) as [d|n]; [now exists d|destruct (n hp)].
Qed.

Lemma check_proof_refutes Γ p P hΓ hP n : check_proof Γ p P hΓ hP = inr n -> ([Γ |- p : tPrf P] -> False).
Proof. intros _ hp; exact (n hp). Qed.

(** ** Induction is needed *)

Definition is_rel (t : term) : bool := match t with tRel _ => true | _ => false end.

(** Structural neutral conversion relates variables only to variables. *)
Lemma neu_conv_is_rel Γ T m n : DeclNeutralConversion Γ T m n -> is_rel m = is_rel n.
Proof. induction 1; cbn; auto. Qed.

(** For a variable [n], [n + 0] (recursion on [n]) is not convertible to [n]. *)
Theorem add_zero_not_conv Γ k : [Γ |- tAdd (tRel k) tZero ≅ tRel k : tNat] -> False.
Proof.
  intros h.
  pose proof (conv_neu_conv_p Γ tNat _ _ (whne_tNatElim whne_tRel) whne_tRel NatPos h) as h'.
  exact (Bool.diff_false_true (neu_conv_is_rel _ _ _ _ h')).
Qed.

Print Assumptions dne_all_C.
Print Assumptions provI_sound.
Print Assumptions provC_sound.
Print Assumptions provI_consistent.
Print Assumptions provC_consistent.
Print Assumptions provI_nat_eq.
Print Assumptions provC_nat_eq.
Print Assumptions check_proof_complete.
Print Assumptions add_zero_not_conv.
