(** * LogRel.Graded.ErasureFund: the fundamental lemma of erasure (stage R4).

    [fundamental]: if [Γ ⊢ t : A] and [γ ▸ t], then for every well-typed substitution
    [σ : Δ → Γ] and target substitution [σ'] that agree on the variables whose grade in
    [γ] is not in E ([Good]), [t[σ]] is related to [(ext t)[σ']] at [A[σ]].

    Typing and usage are separate judgments; the proof is by induction on typing, and the
    usage of each subterm comes from the generation lemmas of [Usage].  Type annotations
    (λ domains, pair types, motives) have no usage: what the relation needs about them
    (that the types involved have a relation at all) comes from [interp1_total].

    Stage J: propositions and proofs are related to anything.  [absurd A e] never
    reduces, and its proof [e] has usage 0, so for a term that contains [absurd] the lemma
    needs the context [Δ] of the substitution to be consistent ([Consistent Δ]: no proof of
    [⊥] in [Δ]); [e[σ]] would be one.  A term without [absurd] ([absurd_free]) needs
    nothing, as before stage J.  Closed terms with [absurd] need [Consistent ε] (stage J7,
    the truth model); open terms a consistent [Γ] ([erasure_open_needs_consistency] shows
    that the premise is needed). *)
From Stdlib Require Import Arith.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties
  SubstConsequences TypeInjectivityConsequences NeutralConvProperties LogRelConsequences.
From LogRel.Graded Require Import Modality Usage Target Erasure ErasureRel ErasureTotal.

Import DeclarativeTypingData DeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel.

Section NE.
  Variable R : Modality.

  Lemma nE_add_l p q : inE R p = false -> inE R (add R p q) = false.
  Proof. intros H. destruct (inE R (add R p q)) eqn:E; auto. apply inE_add in E as [E _]. congruence. Qed.
  Lemma nE_add_r p q : inE R q = false -> inE R (add R p q) = false.
  Proof. intros H. destruct (inE R (add R p q)) eqn:E; auto. apply inE_add in E as [_ E]. congruence. Qed.
  Lemma nE_mul p q : inE R p = false -> inE R q = false -> inE R (mul R p q) = false.
  Proof. intros H1 H2. destruct (inE R (mul R p q)) eqn:E; auto. apply inE_prime in E as [E|E]; congruence. Qed.
  Lemma nE_meet_l p q : inE R p = false -> inE R (meet R p q) = false.
  Proof. intros H. destruct (inE R (meet R p q)) eqn:E; auto. apply inE_meet in E as [E _]. congruence. Qed.
  Lemma nE_meet_r p q : inE R q = false -> inE R (meet R p q) = false.
  Proof. intros H. destruct (inE R (meet R p q)) eqn:E; auto. apply inE_meet in E as [_ E]. congruence. Qed.
  Lemma nE_le p q : le R p q -> inE R q = false -> inE R p = false.
  Proof. intros Hle H. destruct (inE R p) eqn:E; auto. rewrite (inE_up R p q E Hle) in H. discriminate. Qed.
  Lemma nE_nr_z p r z s n : inE R z = false -> inE R (nr R p r z s n) = false.
  Proof. intros H. destruct (inE R (nr R p r z s n)) eqn:E; auto. apply inE_nr in E as (E & _ & _). congruence. Qed.
  Lemma nE_nr_s p r z s n : inE R s = false -> inE R (nr R p r z s n) = false.
  Proof. intros H. destruct (inE R (nr R p r z s n)) eqn:E; auto. apply inE_nr in E as (_ & E & _). congruence. Qed.
  Lemma nE_nr_n p r z s n : inE R n = false -> inE R (nr R p r z s n) = false.
  Proof. intros H. destruct (inE R (nr R p r z s n)) eqn:E; auto. apply inE_nr in E as (_ & _ & E). congruence. Qed.
  Lemma nE_mul_r p q : inE R (mul R p q) = false -> inE R q = false.
  Proof. intros H. destruct (inE R q) eqn:E; [|reflexivity]. now rewrite (inE_mul_l R p q E) in H. Qed.
End NE.

(** A context is consistent when it has no proof of [⊥] (stage J). *)
Definition Consistent (Δ : context) : Prop := forall e, [Δ |-[de] e : tPrf pFalse] -> False.

Lemma pFalse_wf' Γ : [|-[de] Γ] -> [Γ |-[de] pFalse : tProp].
Proof.
  intros; unfold pFalse; econstructor.
  1: now econstructor.
  assert [|-[de] Γ,, tProp] by (econstructor; tea; now econstructor).
  eapply typing_meta_conv; [econstructor; tea; now econstructor|reflexivity].
Qed.

(** Consistency is inherited along a substitution: a closed instance of [Γ] makes [Γ]
    consistent whenever [ε] is. *)
Lemma consistent_subst Δ Γ σ : [|-[de] Δ] -> [Δ |-[de]s σ : Γ] -> Consistent Δ -> Consistent Γ.
Proof.
  intros wfΔ Hσ HΔ e He. apply (HΔ e[σ]).
  exact (tm_subst wfΔ Hσ He).
Qed.

Lemma prodRecMotive_scons2' gr A B C a b σ :
  (prodRecMotive gr A B C)[b .: (a .: σ)] = C[(tPairW gr A[σ] B[up_term_term σ] a b) .: σ].
Proof. unfold prodRecMotive, pairWVars; now asimpl. Qed.

Section Fund.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable Δ : context.
  Variable wfΔ : [|-[de] Δ].

  Local Notation usage := (usage R decode).
  Local Notation I := (Interp1 R decode Δ).
  Local Notation ext := (ext R decode).
  Local Notation arg := (arg R decode).
  Local Notation natrec_body := (natrec_body R decode).
  Local Notation listrec_body := (listrec_body R decode).

  (** ** Wrappers around the properties of the relation, at level 1 *)
  Lemma I_det A P Q t v : I A P -> I A Q -> [Δ |-[de] t : A] -> P t v -> Q t v.
  Proof. intros HP HQ Ht H. eapply (interp_det R decode Δ true _ A P HP Q HQ t v Ht), H. Qed.

  Lemma I_conv A B P : I A P -> [Δ |-[de] A ≅ B] -> I B P.
  Proof. intros HP H. eapply interp_conv; eassumption. Qed.

  Lemma I_exp A P t t' v : I A P -> [Δ |-[de] t : A] -> [t ⤳* t'] -> P t' v -> P t v.
  Proof. intros HP Ht Hr H. eapply (interp_exp R decode Δ true _ (interp0_exp R decode Δ)); eassumption. Qed.

  Lemma I_texp A P t v v' : I A P -> [Δ |-[de] t : A] -> treds v v' -> P t v' -> P t v.
  Proof. intros HP Ht Hr H. eapply interp_texp; eassumption. Qed.

  Lemma I_univ_rel P X v : I U P -> [Δ |-[de] X : U] -> P X v.
  Proof.
    intros HP HX. apply interp_univ_inv in HP as [_ HP]. apply HP.
    now apply interp0_total.
  Qed.

  Lemma I_total A : [Δ |-[de] A] -> exists P, I A P.
  Proof. now apply interp1_total. Qed.

  (** ** Substitutions *)
  Definition Good (Γ : context) (γ : nat -> M R) (σ : nat -> term) (σ' : nat -> ttm) : Prop :=
    forall x A, in_ctx Γ x A -> inE R (γ x) = false ->
      forall P, I A[σ] P -> P (σ x) (σ' x).

  Definition Valid (Γ : context) (γ : nat -> M R) (t A : term) : Prop :=
    forall σ σ', [Δ |-[de]s σ : Γ] -> Good Γ γ σ σ' ->
      forall P, I A[σ] P -> P t[σ] (tsubst σ' (ext t)).

  Lemma good_mono Γ g d σ σ' :
    (forall x, inE R (d x) = false -> inE R (g x) = false) -> Good Γ g σ σ' -> Good Γ d σ σ'.
  Proof. intros H Hg x A Hin Hx. apply Hg; auto. Qed.

  Lemma good_vle Γ g d σ σ' : vle g d -> Good Γ g σ σ' -> Good Γ d σ σ'.
  Proof. intros H. apply good_mono. intros x Hx. eapply nE_le; [apply H|exact Hx]. Qed.

  Lemma ws_cons Γ A σ a : [Δ |-[de]s σ : Γ] -> [Δ |-[de] a : A[σ]] -> [Δ |-[de]s (a .: σ) : Γ,, A].
  Proof.
    intros Hσ Ha. econstructor.
    - eapply well_subst_ext; [|exact Hσ]. now intros x.
    - cbn. replace (A[↑ >> (a .: σ)]) with A[σ] by (now asimpl). exact Ha.
  Qed.

  Lemma shift_scons T a σ : T⟨↑⟩[a .: σ] = T[σ].
  Proof. now asimpl. Qed.

  Lemma subst_shift_scons T a σ : T[↑ >> (a .: σ)] = T[σ].
  Proof. now asimpl. Qed.

  Lemma good_cons Γ γ σ σ' A a w p PA :
    Good Γ γ σ σ' -> I A[σ] PA -> [Δ |-[de] a : A[σ]] -> (inE R p = false -> PA a w) ->
    Good (Γ,, A) (scons p γ) (a .: σ) (tcons w σ').
  Proof.
    intros Hg HA Ha Hw x B Hin. inversion Hin; subst; intros Hp P HP; cbn in Hp |- *;
      rewrite shift_scons in HP.
    - eapply I_det; [exact HA|exact HP|exact Ha|]. now apply Hw.
    - eapply Hg; eassumption.
  Qed.

  Lemma tm_subst_eq Γ t A σ T : [Γ |-[de] t : A] -> [Δ |-[de]s σ : Γ] -> A[σ] = T ->
    [Δ |-[de] t[σ] : T].
  Proof. intros Ht Hσ <-. eapply tm_subst; eassumption. Qed.

  Ltac tysubst tac := eapply tm_subst_eq; [tac|eassumption|try reflexivity].

  Lemma elimSuccHypTy_subst' gp gq P σ :
    (elimSuccHypTy gp gq P)[σ] = elimSuccHypTy gp gq P[up_term_term σ].
  Proof.
    unfold elimSuccHypTy. cbn. do 3 f_equal.
    unfold ren1, Ren1_subst. asimpl. apply ext_term. intros [|x]; [reflexivity|]. cbn. unfold funcomp. now rewrite rinstInst'_term.
  Qed.

  (** [natrec] on a related numeral: by induction on [RNat]. *)
  Lemma natrec_rel gp gq P hz hs z s :
    [Δ,, tNat |-[de] P] -> [Δ |-[de] hz : P[tZero..]] -> [Δ |-[de] hs : elimSuccHypTy gp gq P] ->
    (forall Q, I P[tZero..] Q -> Q hz z) ->
    (forall PH, I (elimSuccHypTy gp gq P) PH -> PH hs s) ->
    forall m vm, RNat m vm -> [Δ |-[de] m : tNat] ->
    forall Q, I P[m..] Q -> Q (tNatElim gp gq P hz hs m) (tnatrec z (natrec_body gp gq s) vm).
  Proof.
    intros HP Hz Hs Hzrel Hsrel.
    assert (Hne : forall m, [Δ |-[de] m : tNat] -> [Δ |-[de] tNatElim gp gq P hz hs m : P[m..]])
      by (intros; now econstructor).
    induction 1 as [m vm Hr Hv|m vm m1 vm1 Hr Hv Hrec IH]; intros Hm Q HQ.
    - assert (Hc : [Δ |-[de] P[m..] ≅ P[tZero..]]).
      { eapply ty_conv_subst1; [now eapply tm_conv_red|now eapply TypeRefl]. }
      eapply I_exp with (t' := hz); [exact HQ|now apply Hne|..].
      { etransitivity; [exact (redalg_natElim Hr)|]. apply redalg_one_step. constructor. }
      eapply I_texp; [eapply I_conv; [exact HQ|exact Hc]|exact Hz|..].
      { eapply treds_trans; [exact (treds_natrec _ _ _ _ Hv)|]. apply treds_one, ts_nr_zero. }
      apply Hzrel. eapply I_conv; [exact HQ|exact Hc].
    - assert (Hsucc : [Δ |-[de] tSucc m1 : tNat]) by (eapply subject_reduction_raw; eassumption).
      assert (Hm1 : [Δ |-[de] m1 : tNat]).
      { apply termGen' in Hsucc as (? & [_ ?] & _). assumption. }
      assert (Hc : [Δ |-[de] P[m..] ≅ P[(tSucc m1)..]]).
      { eapply ty_conv_subst1; [now eapply tm_conv_red|now eapply TypeRefl]. }
      pose proof (I_conv _ _ _ HQ Hc) as HQ'.
      assert (Happ : [Δ |-[de] tApp gq (tApp gp hs m1) (tNatElim gp gq P hz hs m1) : P[(tSucc m1)..]]).
      { pose proof (Hne _ Hsucc) as Hs1. eapply subject_reduction_raw; [|exact Hs1]. apply redalg_one_step. constructor. }
      eapply I_exp with (t' := tApp gq (tApp gp hs m1) (tNatElim gp gq P hz hs m1));
        [exact HQ|now apply Hne|..].
      { etransitivity; [exact (redalg_natElim Hr)|]. apply redalg_one_step. constructor. }
      eapply I_texp; [exact HQ'|exact Happ|..].
      { eapply treds_trans; [exact (treds_natrec _ _ _ _ Hv)|]. eapply tr_step; [apply ts_nr_succ|].
        rewrite natrec_body_step. apply tr_refl. }
      destruct (I_total (elimSuccHypTy gp gq P)) as [PH HPH]; [boundary|].
      pose proof (Hsrel PH HPH) as Hh.
      unfold elimSuccHypTy in HPH.
      apply interp_pi_inv in HPH as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in Hh.
      destruct (Htot m1 Hm1) as [PB HPB].
      specialize (Hh m1 vm1 PB Hm1 HPB).
      assert (H1 : PB (tApp gp hs m1) (tapp s (arg gp vm1))).
      { apply Hh. intros _. apply (interp_nat_inv R decode Δ true _ _ HA). exact Hrec. }
      pose proof (Hfam m1 PB Hm1 HPB) as HB.
      rewrite subst_arr in HB.
      apply interp_pi_inv in HB as (PA2 & PF2 & HA2 & Htot2 & Hfam2 & Hiff2).
      apply Hiff2 in H1.
      destruct (Htot2 _ (Hne m1 Hm1)) as [PB2 HPB2].
      specialize (H1 _ (tnatrec z (natrec_body gp gq s) vm1) PB2 (Hne m1 Hm1) HPB2).
      assert (H2 : PB2 (tApp gq (tApp gp hs m1) (tNatElim gp gq P hz hs m1))
                       (tapp (tapp s (arg gp vm1)) (arg gq (tnatrec z (natrec_body gp gq s) vm1)))).
      { apply H1. intros _. apply IH; [exact Hm1|exact HA2]. }
      pose proof (Hfam2 _ PB2 (Hne m1 Hm1) HPB2) as HB2.
      replace (_[_][_]) with P[(tSucc m1)..] in HB2 by (now bsimpl).
      eapply I_det; [exact HB2|exact HQ'|exact Happ|exact H2].
  Qed.

  (** [listrec] on a related list: by induction on [RList]. *)
  Lemma listrec_rel gp gq gr A P hn hc n c PA :
    [Δ |-[de] A] -> [Δ,, tList A |-[de] P] -> [Δ |-[de] hn : P[(tNil A)..]] ->
    [Δ |-[de] hc : elimConsHypTy gp gq gr A P] -> I A PA ->
    (forall Q, I P[(tNil A)..] Q -> Q hn n) ->
    (forall PH, I (elimConsHypTy gp gq gr A P) PH -> PH hc c) ->
    forall l vl, RList PA l vl -> [Δ |-[de] l : tList A] ->
    forall Q, I P[l..] Q ->
      Q (tListElim gp gq gr A P hn hc l) (tlistrec n (listrec_body gp gq gr c) vl).
  Proof.
    intros HA HP Hn Hc HPA Hnrel Hcrel.
    assert (Hne : forall l, [Δ |-[de] l : tList A] -> [Δ |-[de] tListElim gp gq gr A P hn hc l : P[l..]])
      by (intros; now econstructor).
    induction 1 as [l vl A' Hr Hv|l vl A' h tl vh vtl Hr Hv Hh Htlrel IH]; intros Hl Q HQ.
    - assert (Hnil : [Δ |-[de] tNil A' : tList A]) by (eapply subject_reduction_raw; eassumption).
      assert (Hc0 : [Δ |-[de] P[l..] ≅ P[(tNil A)..]]).
      { eapply ty_conv_subst1; [|now eapply TypeRefl].
        eapply TermTrans; [now eapply tm_conv_red|].
        apply termGen' in Hnil as (? & [-> HA'] & Hconv).
        pose proof (list_ty_inj Hconv) as HAA.
        eapply TermNilCong; [exact HA|now eapply TypeSym|now eapply TypeRefl]. }
      eapply I_exp with (t' := hn); [exact HQ|now apply Hne|..].
      { etransitivity; [exact (redalg_listElim Hr)|]. apply redalg_one_step. constructor. }
      eapply I_texp; [eapply I_conv; [exact HQ|exact Hc0]|exact Hn|..].
      { eapply treds_trans; [exact (treds_listrec _ _ _ _ Hv)|]. apply treds_one, ts_lr_nil. }
      apply Hnrel. eapply I_conv; [exact HQ|exact Hc0].
    - assert (Hcons : [Δ |-[de] tCons A' h tl : tList A]) by (eapply subject_reduction_raw; eassumption).
      destruct (cons_tm_inv _ _ _ _ _ Hcons) as [Hh' Htl].
      assert (HAA : [Δ |-[de] A' ≅ A]).
      { apply termGen' in Hcons as (? & [-> ? ? ?] & Hconv). exact (list_ty_inj Hconv). }
      assert (Hc0 : [Δ |-[de] P[l..] ≅ P[(tCons A h tl)..]]).
      { eapply ty_conv_subst1; [|now eapply TypeRefl].
        eapply TermTrans; [now eapply tm_conv_red|].
        eapply TermConsCong; [exact HA|now eapply TypeSym|now eapply TypeRefl|now eapply TermRefl|now eapply TermRefl]. }
      pose proof (I_conv _ _ _ HQ Hc0) as HQ'.
      assert (Hred : [tListElim gp gq gr A P hn hc l ⤳*
                      tApp gr (tApp gq (tApp gp hc h) tl) (tListElim gp gq gr A P hn hc tl)]).
      { etransitivity; [exact (redalg_listElim Hr)|]. apply redalg_one_step. constructor. }
      assert (Happ : [Δ |-[de] tApp gr (tApp gq (tApp gp hc h) tl) (tListElim gp gq gr A P hn hc tl)
                        : P[(tCons A h tl)..]]).
      { eapply wfTermConv; [|exact Hc0]. eapply subject_reduction_raw; [exact Hred|exact (Hne l Hl)]. }
      eapply I_exp; [exact HQ|now apply Hne|exact Hred|].
      eapply I_texp; [exact HQ'|exact Happ|..].
      { eapply treds_trans; [exact (treds_listrec _ _ _ _ Hv)|]. eapply tr_step; [apply ts_lr_cons|].
        rewrite listrec_body_step. apply tr_refl. }
      destruct (I_total (elimConsHypTy gp gq gr A P)) as [PH HPH]; [boundary|].
      pose proof (Hcrel PH HPH) as H0.
      unfold elimConsHypTy in HPH.
      apply interp_pi_inv in HPH as (PA1 & PF1 & HA1 & Htot1 & Hfam1 & Hiff1).
      apply Hiff1 in H0.
      destruct (Htot1 h Hh') as [PB1 HPB1].
      specialize (H0 h vh PB1 Hh' HPB1).
      assert (H1 : PB1 (tApp gp hc h) (tapp c (arg gp vh))).
      { apply H0. intros _. eapply I_det; [exact HPA|exact HA1|exact Hh'|exact Hh]. }
      pose proof (Hfam1 h PB1 Hh' HPB1) as HB1. rewrite consHyp_inst1 in HB1.
      apply interp_pi_inv in HB1 as (PA2 & PF2 & HA2 & Htot2 & Hfam2 & Hiff2).
      apply Hiff2 in H1.
      destruct (Htot2 tl Htl) as [PB2 HPB2].
      specialize (H1 tl vtl PB2 Htl HPB2).
      assert (H2 : PB2 (tApp gq (tApp gp hc h) tl) (tapp (tapp c (arg gp vh)) (arg gq vtl))).
      { apply H1. intros _. eapply I_det; [constructor; exact HPA|exact HA2|exact Htl|exact Htlrel]. }
      pose proof (Hfam2 tl PB2 Htl HPB2) as HB2. rewrite consHyp_inst2 in HB2.
      apply interp_pi_inv in HB2 as (PA3 & PF3 & HA3 & Htot3 & Hfam3 & Hiff3).
      apply Hiff3 in H2.
      destruct (Htot3 _ (Hne tl Htl)) as [PB3 HPB3].
      specialize (H2 _ (tlistrec n (listrec_body gp gq gr c) vtl) PB3 (Hne tl Htl) HPB3).
      assert (H3 : PB3 (tApp gr (tApp gq (tApp gp hc h) tl) (tListElim gp gq gr A P hn hc tl))
                       (tapp (tapp (tapp c (arg gp vh)) (arg gq vtl))
                          (arg gr (tlistrec n (listrec_body gp gq gr c) vtl)))).
      { apply H2. intros _. apply IH; [exact Htl|exact HA3]. }
      pose proof (Hfam3 _ PB3 (Hne tl Htl) HPB3) as HB3.
      rewrite shift_scons, instId'_term in HB3.
      eapply I_det; [exact HB3|exact HQ'|exact Happ|exact H3].
  Qed.

  (** The motive of [J] at a scrutinee that reduces to [refl] is convertible to the
      motive at [refl]. *)
  Lemma J_motive_conv A x P y e A1 x1 :
    [Δ |-[de] A] -> [Δ |-[de] x : A] ->
    [Δ,, A,, tId A⟨@wk1 Δ A⟩ x⟨@wk1 Δ A⟩ (tRel 0) |-[de] P] ->
    [Δ |-[de] y : A] -> [Δ |-[de] e : tId A x y] -> [e ⤳* tRefl A1 x1] ->
    [Δ |-[de] P[e .: y..] ≅ P[tRefl A x .: x..]].
  Proof.
    intros HA Hx HP Hy He Hred.
    assert (Hr : [Δ |-[de] tRefl A1 x1 : tId A x y]) by (eapply subject_reduction_raw; eassumption).
    apply termGen' in Hr as (T & [-> HA1 Hx1] & Hc).
    destruct (id_ty_inj Hc) as [HAA Hxx Hxy].
    assert (Hyx : [Δ |-[de] y ≅ x : A]).
    { eapply TermConv; [|exact HAA]. eapply TermTrans; [eapply TermSym; exact Hxy|exact Hxx]. }
    assert (Her : [Δ |-[de] e ≅ tRefl A x : tId A x y]).
    { eapply TermTrans; [now eapply tm_conv_red|].
      eapply TermConv; [|exact Hc]. now eapply TermReflCong. }
    eapply (snd (typing_subst2 (Γ := Δ) (A := A) (B := tId A⟨@wk1 Δ A⟩ x⟨@wk1 Δ A⟩ (tRel 0)) wfΔ));
      [exact Hyx| |now eapply TypeRefl].
    rewrite !wk1_ren_on. cbn. replace (A⟨↑⟩[y..]) with A by (now bsimpl).
    replace (x⟨↑⟩[y..]) with x by (now bsimpl). exact Her.
  Qed.

  (** ** The fundamental lemma *)
  (** The premise [Consistent Δ \/ absurd_free t] passes to the subterms. *)
  Ltac af_ihs Hc :=
    repeat match goal with
    | IH : Consistent Δ \/ absurd_free ?s -> _ |- _ =>
        let H := fresh "Haf" in
        assert (H : Consistent Δ \/ absurd_free s)
          by (destruct Hc as [Hc'|Hc']; [now left|right; cbn in Hc'; tauto]);
        specialize (IH H); clear H
    end.

  Theorem fundamental (prA : grade -> Prop) Γ t A :
    [Γ |-[de] t : A] -> Consistent Δ \/ absurd_free t -> forall γ, usage prA γ t -> Valid Γ γ t A.
  Proof.
    induction 1; intros HcA; af_ihs HcA; intros γ Hu σ σ' Hσ Hg PP HP.
    - (* var *)
      apply gen_var in Hu. cbn. apply (Hg n decl); [assumption| |exact HP].
      pose proof (Hu n) as Hn. unfold unitv in Hn. rewrite Nat.eqb_refl in Hn.
      eapply nE_le; [exact Hn|]. apply inE_one.
    - (* Π code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* λ *)
      apply gen_lam in Hu as (g & Hle & Hb).
      assert (Hlam : [Δ |-[de] (tLambda gr A t)[σ] : (tProd gr A B)[σ]]) by (tysubst ltac:(now econstructor)).
      cbn in HP |- *.
      apply interp_pi_inv in HP as (PA & PF & HA & Htot & Hfam & HP).
      apply HP. intros ea ew PB Ha HPB Hw.
      pose proof (Hfam ea PB Ha HPB) as HB.
      assert (Happ : [Δ |-[de] tApp gr (tLambda gr A[σ] t[up_term_term σ]) ea : B[up_term_term σ][ea..]])
        by (econstructor; eassumption).
      eapply I_exp; [exact HB|exact Happ|eapply redalg_one_step; constructor|].
      assert (Hbody : [Δ |-[de] t[ea .: σ] : B[ea .: σ]]).
      { eapply tm_subst; [exact wfΔ| |eassumption]. now apply ws_cons. }
      replace (t[up_term_term σ][ea..]) with t[ea .: σ] by (now asimpl).
      replace (B[up_term_term σ][ea..]) with B[ea .: σ] in HB by (now asimpl).
      eapply I_texp; [exact HB|exact Hbody|apply treds_one, ts_beta|].
      rewrite tbeta1.
      eapply IHTypingDecl; [exact Hb|now apply ws_cons| |exact HB].
      eapply good_cons; [|exact HA|exact Ha|].
      + eapply good_vle; [exact Hle|exact Hg].
      + intros Hp. rewrite arg_nE by exact Hp. now apply Hw.
    - (* application *)
      apply gen_app in Hu as (g & d & Hle & Hf & Ha).
      assert (Hf' : [Δ |-[de] f[σ] : (tProd gr A B)[σ]]) by (tysubst eassumption).
      assert (Ha' : [Δ |-[de] a[σ] : A[σ]]) by (tysubst eassumption).
      destruct (I_total (tProd gr A B)[σ]) as [Pf HPf]; [boundary|].
      pose proof (IHTypingDecl1 g Hf σ σ' Hσ) as IHf.
      assert (Hgf : Good Γ g σ σ').
      { eapply good_mono; [|eapply good_vle; [exact Hle|exact Hg]].
        intros x Hx. now apply nE_add_l. }
      specialize (IHf Hgf Pf HPf).
      cbn in HPf. apply interp_pi_inv in HPf as (PA & PF & HA & Htot & Hfam & HPf).
      apply HPf in IHf.
      destruct (Htot _ Ha') as [PB HPB].
      pose proof (IHf a[σ] (tsubst σ' (ext a)) PB Ha' HPB) as Hres.
      cbn. rewrite tsubst_arg.
      assert (HB : I B[up_term_term σ][a[σ]..] PB) by (now apply Hfam).
      replace (B[a..][σ]) with (B[up_term_term σ][a[σ]..]) in HP by (now asimpl).
      eapply I_det; [exact HB|exact HP|econstructor; eassumption|].
      apply Hres. intros Hp.
      eapply IHTypingDecl2; [exact Ha|exact Hσ| |exact HA].
      eapply good_mono; [|eapply good_vle; [exact Hle|exact Hg]].
      intros x Hx. apply nE_add_r. now apply nE_mul.
    - (* ℕ code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* zero *)
      cbn in HP |- *. apply (interp_nat_inv R decode Δ true _ _ HP).
      eapply rn_z; [reflexivity|apply tr_refl].
    - (* succ *)
      apply gen_succ in Hu.
      cbn in HP |- *. apply (interp_nat_inv R decode Δ true _ _ HP).
      eapply rn_s; [reflexivity|apply tr_refl|].
      eapply IHTypingDecl; [exact Hu|exact Hσ|exact Hg|now constructor].
    - (* natrec *)
      apply gen_natelim in Hu as (g & d & e & Hle & Hz & Hs & Hn).
      assert (Hall : [Δ |-[de] (tNatElim gp gq P hz hs n)[σ] : P[n..][σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall. apply termGen' in Hall as (? & [_ HP' Hz' Hs' Hn'] & _).
      rewrite ext_natrec_subst.
      change ((tNatElim gp gq P hz hs n)[σ]) with
        (tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] n[σ]).
      replace (P[n..][σ]) with (P[up_term_term σ][n[σ]..]) in HP by (now bsimpl).
      eapply natrec_rel; [exact HP'|exact Hz'|exact Hs'|..|exact Hn'|exact HP].
      + intros Q HQ. eapply IHTypingDecl1; [exact Hz|exact Hσ| |].
        * eapply good_mono; [|exact Hg]. intros x Hx.
          eapply nE_le; [apply Hle|]. now apply nE_nr_z.
        * replace (P[tZero..][σ]) with (P[up_term_term σ][tZero..]) by (now bsimpl). exact HQ.
      + intros PH HPH. eapply IHTypingDecl2; [exact Hs|exact Hσ| |].
        * eapply good_mono; [|exact Hg]. intros x Hx.
          eapply nE_le; [apply Hle|]. now apply nE_nr_s.
        * rewrite elimSuccHypTy_subst'. exact HPH.
      + eapply IHTypingDecl3; [exact Hn|exact Hσ| |constructor].
        eapply good_mono; [|exact Hg]. intros x Hx.
        eapply nE_le; [apply Hle|]. now apply nE_nr_n.
    - (* Empty code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* emptyrec: the scrutinee is related at Empty, which relates nothing *)
      apply gen_emptyelim in Hu. exfalso.
      eapply (IHTypingDecl γ Hu σ σ' Hσ Hg (fun _ _ => False)). cbn. constructor.
    - (* Σ code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* pair *)
      apply gen_pair in Hu as (g & d & Hle & Ha & Hb).
      assert (Hall : [Δ |-[de] (tPair gr A B a b)[σ] : (tSig gr A B)[σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall, HP |- *. rewrite tsubst_arg.
      pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HA' HB' Ha' Hb'] & _).
      apply interp_sig_inv in HP as (PA & PF & HA & Htot & Hfam & HP). apply HP.
      assert (Hfst : [Δ |-[de] tFst gr (tPair gr A[σ] B[up_term_term σ] a[σ] b[σ]) : A[σ]])
        by (econstructor; exact Hall).
      destruct (Htot _ Hfst) as [PB HPB]. exists PB. split; [exact HPB|split].
      + pose proof (Hfam _ _ Hfst HPB) as HB.
        assert (Hsnd : [Δ |-[de] tSnd gr (tPair gr A[σ] B[up_term_term σ] a[σ] b[σ])
                          : B[up_term_term σ][(tFst gr (tPair gr A[σ] B[up_term_term σ] a[σ] b[σ]))..]])
          by (econstructor; exact Hall).
        assert (Hc : [Δ |-[de] B[up_term_term σ][(tFst gr (tPair gr A[σ] B[up_term_term σ] a[σ] b[σ]))..]
                                 ≅ B[up_term_term σ][a[σ]..]]).
        { eapply ty_conv_subst1; [now eapply TermFstBeta|now eapply TypeRefl]. }
        eapply I_exp with (t' := b[σ]); [exact HB|exact Hsnd|apply redalg_one_step; constructor|].
        eapply I_texp; [eapply I_conv; [exact HB|exact Hc]|exact Hb'|apply treds_one, ts_snd_pair|].
        eapply IHTypingDecl2; [exact Hb|exact Hσ| |].
        2:{ replace (B[a..][σ]) with (B[up_term_term σ][a[σ]..]) by (now bsimpl).
            eapply I_conv; [exact HB|exact Hc]. }
        eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_meet_r.
      + intros Hp.
        eapply I_exp with (t' := a[σ]); [exact HA|exact Hfst|apply redalg_one_step; constructor|].
        eapply I_texp; [exact HA|exact Ha'|apply treds_one, ts_fst_pair|].
        rewrite arg_nE by exact Hp.
        eapply IHTypingDecl1; [exact Ha|exact Hσ| |exact HA].
        eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. apply nE_meet_l. now apply nE_mul.
    - (* fst *)
      apply gen_fst in Hu as [Hg1 Hu].
      assert (Hgr : inE R (decode gr) = false) by (eapply nE_le; [exact Hg1|apply inE_one]).
      assert (Hp' : [Δ |-[de] p[σ] : (tSig gr A B)[σ]]) by (tysubst eassumption).
      destruct (I_total (tSig gr A B)[σ]) as [PS HPS]; [boundary|].
      pose proof (IHTypingDecl γ Hu σ σ' Hσ Hg PS HPS) as Hrel.
      cbn in HPS, Hp' |- *. apply interp_sig_inv in HPS as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in Hrel as (PB & HPB & Hb & Ha).
      eapply I_det; [exact HA|exact HP|econstructor; exact Hp'|exact (Ha Hgr)].
    - (* snd *)
      apply gen_snd in Hu.
      assert (Hp' : [Δ |-[de] p[σ] : (tSig gr A B)[σ]]) by (tysubst eassumption).
      destruct (I_total (tSig gr A B)[σ]) as [PS HPS]; [boundary|].
      pose proof (IHTypingDecl γ Hu σ σ' Hσ Hg PS HPS) as Hrel.
      cbn in HPS, Hp' |- *. apply interp_sig_inv in HPS as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in Hrel as (PB & HPB & Hb & _).
      assert (Hfst : [Δ |-[de] tFst gr p[σ] : A[σ]]) by (econstructor; exact Hp').
      pose proof (Hfam _ _ Hfst HPB) as HB.
      replace (B[(tFst gr p)..][σ]) with (B[up_term_term σ][(tFst gr p[σ])..]) in HP by (now bsimpl).
      eapply I_det; [exact HB|exact HP|econstructor; exact Hp'|exact Hb].
    - (* Id code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* refl *)
      cbn in HP |- *. apply (interp_id_inv R decode Δ true _ _ _ _ _ HP).
      split; [|apply tr_refl]. exists A[σ], x[σ]. constructor. reflexivity.
    - (* J: the proof reduces to refl in the source and to [tzero] in the target *)
      apply gen_idelim in Hu as (g & d & Hle & Hr & He).
      assert (Hall : [Δ |-[de] (tIdElim A x P hr y e)[σ] : P[e .: y..][σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall |- *. pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HA' Hx' HP' Hhr' Hy' He'] & _).
      destruct (IHTypingDecl4 d He σ σ' Hσ) with (P := IdRel) as [(A1 & x1 & [Hred]) Hve].
      { eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_l. }
      { cbn. constructor. }
      assert (EP : P[e .: y..][σ] = P[up_term_term (up_term_term σ)][e[σ] .: y[σ]..]) by (now bsimpl).
      rewrite EP in HP, Hall.
      pose proof (J_motive_conv _ _ _ _ _ _ _ HA' Hx' HP' Hy' He' Hred) as Hc.
      eapply I_texp; [exact HP|exact Hall|..].
      { eapply treds_trans; [exact (treds_natrec _ _ _ _ Hve)|]. apply treds_one, ts_nr_zero. }
      eapply I_exp with (t' := hr[σ]); [exact HP|exact Hall|..].
      { etransitivity; [exact (redalg_idElim Hred)|]. apply redalg_one_step. constructor. }
      eapply IHTypingDecl2; [exact Hr|exact Hσ| |].
      + eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r.
      + replace (P[tRefl A x .: x..][σ]) with
          (P[up_term_term (up_term_term σ)][tRefl A[σ] x[σ] .: x[σ]..]) by (now bsimpl).
        eapply I_conv; [exact HP|exact Hc].
    - (* Σʷ code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* weak pair *)
      apply gen_pairW in Hu as (g & d & Hle & Ha & Hb).
      assert (Hall : [Δ |-[de] (tPairW gr A B a b)[σ] : (tSigW gr A B)[σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall, HP |- *. rewrite tsubst_arg.
      pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HA' HB' Ha' Hb'] & _).
      apply interp_sigW_inv in HP as (PA & PF & HA & Htot & Hfam & HP). apply HP.
      destruct (Htot _ Ha') as [PB HPB].
      exists gr, A[σ], B[up_term_term σ], a[σ], b[σ], (arg gr (tsubst σ' (ext a))),
        (tsubst σ' (ext b)), PB.
      split; [constructor; reflexivity|split; [apply tr_refl|split; [exact HPB|split]]].
      + pose proof (Hfam _ _ Ha' HPB) as HB.
        eapply IHTypingDecl2; [exact Hb|exact Hσ| |].
        2:{ replace (B[a..][σ]) with (B[up_term_term σ][a[σ]..]) by (now bsimpl). exact HB. }
        eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r.
      + intros Hp. rewrite arg_nE by exact Hp.
        eapply IHTypingDecl1; [exact Ha|exact Hσ| |exact HA].
        eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. apply nE_add_l. now apply nE_mul.
    - (* prodrec: the scrutinee is related at Σʷ, so it reduces to a weak pair *)
      apply gen_prodrec in Hu as (g & d & Hle & _ & Hr & Hgn & Hdu).
      match goal with HC : WfTypeDecl (Γ,, tSigW gr A B) C |- _ => rename HC into HCΓ end.
      assert (Hall : [Δ |-[de] (tProdRec r gr C t u)[σ] : C[t..][σ]])
        by (eapply (tm_subst_eq Γ); [eapply wfTermProdRec; eassumption|eassumption|reflexivity]).
      assert (Ht' : [Δ |-[de] t[σ] : (tSigW gr A B)[σ]]) by (tysubst eassumption).
      destruct (I_total (tSigW gr A B)[σ]) as [PS HPS]; [boundary|].
      assert (Hgd : Good Γ d σ σ').
      { eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r. }
      pose proof (IHTypingDecl1 g Hgn σ σ' Hσ) as IHn.
      specialize (IHn ltac:(eapply good_mono; [|exact Hg]; intros z Hz;
        eapply nE_le; [apply Hle|]; apply nE_add_l; now apply nE_mul) PS HPS).
      cbn in HPS, Ht'. apply interp_sigW_inv in HPS as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in IHn as (g' & A' & B' & a & b & va & vb & PB & [Hred] & Hv & HPB & Hb & Ha).
      assert (Hpair : [Δ |-[de] tPairW g' A' B' a b : tSigW gr A[σ] B[up_term_term σ]])
        by (eapply subject_reduction_raw; eassumption).
      pose proof (pairW_ty_grade _ _ _ _ _ _ _ Hpair) as ->.
      destruct (pairW_tm_inv _ _ _ _ _ _ _ _ _ Hpair) as [Hta Htb].
      assert (Hpc : [Δ |-[de] t[σ] ≅ tPairW gr A[σ] B[up_term_term σ] a b : tSigW gr A[σ] B[up_term_term σ]]).
      { eapply TermTrans; [now eapply tm_conv_red|].
        pose proof Hpair as (? & [-> HA1 HB1 Ha1 Hb1] & Hc1)%termGen'.
        assert [Δ |-[de] tSigW gr A[σ] B[up_term_term σ]] as [HA2 HB2]%sigW_ty_inv by boundary.
        eapply TermConv; [eapply pairW_annot_conv; eassumption|exact Hc1]. }
      assert (Hc : [Δ |-[de] C[(tPairW gr A[σ] B[up_term_term σ] a b) .: σ] ≅ C[t[σ] .: σ]]).
      { eapply (ty_conv_subst (Γ := Γ,, tSigW gr A B)); [exact wfΔ| |now eapply TypeRefl].
        econstructor; [exact (subst_refl _ _ _ Hσ)|]. cbn.
        rewrite subst_shift_scons. now eapply TermSym. }
      replace (C[t..][σ]) with (C[t[σ] .: σ]) in HP, Hall by (now asimpl).
      cbn in Hall |- *.
      assert (Hred2 : [tProdRec r gr C[up_term_term σ] t[σ] u[up_term_term (up_term_term σ)] ⤳* u[b .: (a .: σ)]]).
      { etransitivity; [exact (redalg_prodRec Hred)|]. apply redalg_one_step.
        replace (u[b .: (a .: σ)]) with (u[up_term_term (up_term_term σ)][b .: a..]) by (now asimpl).
        constructor. }
      assert (Hbody : [Δ |-[de] u[b .: (a .: σ)] : C[t[σ] .: σ]])
        by (eapply subject_reduction_raw; eassumption).
      assert (Htb' : [Δ |-[de] b : B[a .: σ]])
        by (replace (B[a .: σ]) with (B[up_term_term σ][a..]) by (now asimpl); exact Htb).
      assert (HB : I B[a .: σ] PB)
        by (replace (B[a .: σ]) with (B[up_term_term σ][a..]) by (now asimpl); now apply Hfam).
      eapply I_exp with (t' := u[b .: (a .: σ)]); [exact HP|exact Hall|exact Hred2|].
      eapply I_texp with (v' := tsubst (tcons vb (tcons va σ')) (ext u)); [exact HP|exact Hbody|..].
      { eapply treds_trans; [exact (treds_prodrec _ _ _ Hv)|].
        eapply tr_step; [apply ts_pr_pair|]. rewrite tbeta2. apply tr_refl. }
      eapply (IHTypingDecl2 _ Hdu (b .: (a .: σ)) (tcons vb (tcons va σ'))).
      + apply ws_cons; [apply ws_cons; [exact Hσ|exact Hta]|].
        exact Htb'.
      + eapply good_cons; [eapply good_cons; [exact Hgd|exact HA|exact Hta|]| |exact Htb'|].
        * intros Hp. apply Ha. eapply nE_mul_r; exact Hp.
        * exact HB.
        * intros _. exact Hb.
      + rewrite prodRecMotive_scons2'. eapply I_conv; [exact HP|now eapply TypeSym].
    - (* List code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* nil *)
      cbn in HP |- *. apply interp_list_inv in HP as (PA & HA & HP). apply HP.
      eapply rl_nil; [reflexivity|apply tr_refl].
    - (* cons: the head is used once, so it is always related *)
      apply gen_cons in Hu as (g & d & Hle & Hh & Htl).
      cbn in HP |- *. apply interp_list_inv in HP as (PA & HA & HP). apply HP.
      eapply rl_cons; [reflexivity|apply tr_refl| |].
      + eapply IHTypingDecl1; [exact Hh|exact Hσ| |exact HA].
        eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_l.
      + eapply IHTypingDecl2; [exact Htl|exact Hσ| |cbn; constructor; exact HA].
        eapply good_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r.
    - (* listrec: the scrutinee's grade [x] is at most [1], so it is not erased *)
      apply gen_listelim in Hu as (g & d & e & c & x & Hle & HX & [Hcg Hcd] & Hn & Hc & Hl).
      assert (HxE : inE R x = false) by (eapply nE_le; [apply (proj1 HX)|apply inE_one]).
      assert (Hall : [Δ |-[de] (tListElim gp gq gr A P hn hc l)[σ] : P[l..][σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall. apply termGen' in Hall as (? & [_ HA' HP' Hn' Hc' Hl'] & _).
      rewrite ext_listrec_subst.
      change ((tListElim gp gq gr A P hn hc l)[σ]) with
        (tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] l[σ]).
      replace (P[l..][σ]) with (P[up_term_term σ][l[σ]..]) in HP by (now bsimpl).
      destruct (I_total (tList A[σ])) as [PL HPL]; [boundary|].
      pose proof (IHTypingDecl3 e Hl σ σ' Hσ) as IHl.
      specialize (IHl ltac:(eapply good_mono; [|exact Hg]; intros z Hz;
        eapply nE_le; [apply Hle|]; apply nE_add_l; now apply nE_mul) PL HPL).
      apply interp_list_inv in HPL as (PA & HA & Hiff). apply Hiff in IHl.
      eapply listrec_rel; [exact HA'|exact HP'|exact Hn'|exact Hc'|exact HA|..|exact IHl|exact Hl'|exact HP].
      + intros Q HQ. eapply IHTypingDecl1; [exact Hn|exact Hσ| |].
        * eapply good_mono; [|exact Hg]. intros z Hz.
          eapply nE_le; [apply Hle|]. apply nE_add_r. eapply nE_le; [apply Hcg|exact Hz].
        * replace (P[(tNil A)..][σ]) with (P[up_term_term σ][(tNil A[σ])..]) by (now bsimpl). exact HQ.
      + intros PH HPH. eapply IHTypingDecl2; [exact Hc|exact Hσ| |].
        * eapply good_mono; [|exact Hg]. intros z Hz.
          eapply nE_le; [apply Hle|]. apply nE_add_r. eapply nE_le; [apply Hcd|]. now apply nE_add_l.
        * rewrite elimConsHypTy_subst. exact HPH.
    - (* Prf code *)
      apply I_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* ∀ (a proposition) *)
      cbn in HP. eapply interp_prop_inv in HP. now apply HP.
    - (* proof λ *)
      cbn in HP. eapply interp_prf_inv in HP. now apply HP.
    - (* proof application *)
      cbn in HP. eapply interp_prf_inv in HP. now apply HP.
    - (* absurd: [e[σ]] would be a proof of [⊥] in the consistent [Δ] *)
      destruct HcA as [consΔ|[]]. exfalso. apply (consΔ e[σ]).
      eapply tm_subst_eq; [eassumption|exact Hσ|reflexivity].
    - (* conversion *)
      eapply IHTypingDecl; [exact Hu|exact Hσ|exact Hg|].
      eapply I_conv; [exact HP|]. eapply TypeSym.
      eapply ty_conv_subst; [exact wfΔ|now apply subst_refl|eassumption].
  Qed.

End Fund.

(** ** Soundness of erasure *)

(** Weak-head evaluation of a source term to a numeral. *)
Inductive sevaln : term -> nat -> Prop :=
| sev_z t : [t ⤳* tZero] -> sevaln t 0
| sev_s t t' k : [t ⤳* tSucc t'] -> sevaln t' k -> sevaln t (S k).

Lemma rnat_evaln t v : RNat t v -> exists k, sevaln t k /\ tevaln v k.
Proof.
  induction 1 as [t v Hr Hv|t v t' v' Hr Hv _ (k & Hs & Ht)].
  - exists 0. split; [now constructor|now constructor].
  - exists (S k). split; [econstructor; eassumption|econstructor; eassumption].
Qed.

Section Soundness.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.

  (** Open terms: if every variable of [Γ] has an erased grade, and [Γ] is consistent or
      [t] has no [absurd], a term of type ℕ evaluates to a numeral, and its erasure, with
      [terased] for every free variable, evaluates to the same numeral.  For a term without
      [absurd] no consistency assumption is needed, as before stage J (an eliminator counts
      its scrutinee, so a variable of type [Empty] or [Id] that is eliminated cannot have an
      erased grade); [absurd] does not count its proof, and
      [erasure_open_needs_consistency] below shows that the premise is then needed (as in
      G4 when [emptyrec] at grade 0 is allowed). *)
  Theorem erasure_sound_open Γ γ t :
    [Γ |-[de] t : tNat] -> usage R decode prA γ t -> (forall x, inE R (γ x) = true) ->
    Consistent Γ \/ absurd_free t ->
    exists k, sevaln t k /\ tevaln (tsubst (fun _ => terased) (ext R decode t)) k.
  Proof.
    intros Ht Hu HE HΓ.
    assert (wfΓ : [|-[de] Γ]) by boundary.
    apply rnat_evaln.
    enough (H : RNat t[tRel] (tsubst (fun _ => terased) (ext R decode t)))
      by (now rewrite instId'_term in H).
    eapply (fundamental R decode Γ wfΓ prA Γ t tNat Ht HΓ γ Hu tRel (fun _ => terased)).
    - now apply id_subst.
    - intros x A _ Hx. rewrite HE in Hx. discriminate.
    - constructor.
  Qed.

  (** Closed terms: the erasure itself evaluates to the same numeral.  [Consistent ε]
      (stage J7) is what rules out a closed [absurd]; a term without [absurd] needs nothing. *)
  Theorem erasure_sound_closed γ t :
    Consistent ε \/ absurd_free t -> [ε |-[de] t : tNat] -> usage R decode prA γ t ->
    exists k, sevaln t k /\ tevaln (ext R decode t) k.
  Proof.
    intros Hε Ht Hu.
    apply rnat_evaln.
    enough (H : RNat t[tRel] (tsubst tvar (ext R decode t)))
      by (now rewrite instId'_term, tsubst_tvar in H).
    eapply (fundamental R decode ε (wfc_nil) prA ε t tNat Ht Hε γ Hu tRel tvar).
    - constructor.
    - intros x A Hin. inversion Hin.
    - constructor.
  Qed.

  (** [absurd] at [ℕ] never reduces, so it evaluates to no numeral. *)
  Lemma absurd_no_numeral A e : ~ exists k, sevaln (tPAbsurd A e) k.
  Proof.
    assert (Hn : forall u, [tPAbsurd A e ⤳* u] -> u = tPAbsurd A e).
    { intros u Hr. symmetry. eapply red_whnf; [exact Hr|]. now do 2 constructor. }
    intros [k Hk]. inversion Hk as [t Hr E|t t' k' Hr _ E]; subst; apply Hn in Hr; discriminate.
  Qed.

  (** The premise of [erasure_sound_open] is needed: in the inconsistent context
      [x : Prf ⊥] at an erased grade, [absurd ℕ x] has type ℕ and usage 0 but evaluates
      to no numeral.  The same holds in [x : Empty]: [absurd ℕ (emptyrec (Prf ⊥) x)]
      (the scrutinee of [emptyrec] is charged, but [absurd] does not charge its proof),
      so even a context without proof variables must be consistent. *)
  Theorem erasure_open_needs_consistency :
    (forall x, inE R (@vzero R x) = true) /\
    inhabited ([ε,, tPrf pFalse |-[de] tPAbsurd tNat (tRel 0) : tNat]) /\
    usage R decode prA vzero (tPAbsurd tNat (tRel 0)) /\
    ~ (exists k, sevaln (tPAbsurd tNat (tRel 0)) k) /\
    inhabited ([ε,, tEmpty |-[de] tPAbsurd tNat (tEmptyElim (tPrf pFalse) (tRel 0)) : tNat]) /\
    usage R decode prA vzero (tPAbsurd tNat (tEmptyElim (tPrf pFalse) (tRel 0))) /\
    ~ (exists k, sevaln (tPAbsurd tNat (tEmptyElim (tPrf pFalse) (tRel 0))) k).
  Proof.
    assert (Hw1 : [|-[de] ε,, tPrf pFalse]).
    { apply wfc_cons; [constructor|]. apply wfTypePrf, pFalse_wf'. constructor. }
    assert (Hw2 : [|-[de] ε,, tEmpty]).
    { apply wfc_cons; [constructor|]. apply wfTypeEmpty. constructor. }
    split; [intros x; apply inE_zero|].
    split.
    { constructor. apply wfTermPAbsurd; [apply wfTypeNat; exact Hw1|].
      exact (wfVar Hw1 (in_here ε (tPrf pFalse))). }
    split; [apply u_pabsurd|].
    split; [apply absurd_no_numeral|].
    split.
    { constructor. apply wfTermPAbsurd; [apply wfTypeNat; exact Hw2|].
      assert (HP : [ε,, tEmpty,, tEmpty |-[de] tPrf pFalse]).
      { apply wfTypePrf, pFalse_wf'. apply wfc_cons; [exact Hw2|]. apply wfTypeEmpty, Hw2. }
      exact (wfTermEmptyElim HP (wfVar Hw2 (in_here ε tEmpty))). }
    split; [apply u_pabsurd|].
    apply absurd_no_numeral.
  Qed.
End Soundness.

Print Assumptions erasure_sound_open.
Print Assumptions erasure_sound_closed.
Print Assumptions erasure_open_needs_consistency.
