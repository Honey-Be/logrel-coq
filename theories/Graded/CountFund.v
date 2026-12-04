(** * LogRel.Graded.CountFund: quantitative soundness (stage R5).

    [cfundamental]: if [Γ ⊢ t : A] and [γ ▸ t], then for every well-typed substitution
    [σ : Δ → Γ], target substitution [s] and budgets [gs] such that [s x] is related to
    [σ x] at budget [gs x] whenever [γ x ∉ E] ([CGood]), [(ext t)[s]] is related to
    [t[σ]] at the budget [Σ_x γ x · gs x] ([sumv]).

    [count_sound]: a program [t : ℕ] in a context [Γ], whose variables are labels bound
    to the erasures of closed terms [σ x], evaluates to a numeral; the evaluation of its
    erasure with labels has a trace [tr] with [γ x ≤ cnt tr x + e] for some [e ∈ E], for
    every label [x].  The proof follows [ErasureFund.v]; the budget arithmetic is that of
    the earlier [Count.v].  Strong pairs use G4's meet rule, so the law [HM] of the earlier
    [DTTCount.v] is not needed: [snd] pays with the second summand of the meet, [fst]
    (with [p ≤ 1]) with the first. *)
From Stdlib Require Import Arith List Lia.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties
  SubstConsequences TypeInjectivityConsequences NeutralConvProperties LogRelConsequences.
From LogRel.Graded Require Import Modality Usage Target Erasure ErasureRel ErasureTotal ErasureFund
  Count CountRel CountTotal.

Import DeclarativeTypingData DeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel.

Lemma in_ctx_lt Γ x A : in_ctx Γ x A -> x < length Γ.
Proof. induction 1; cbn; lia. Qed.

Lemma well_subst_in_ctx Δ Γ x A : in_ctx Γ x A -> forall σ, [Δ |-[de]s σ : Γ] -> [Δ |-[de] σ x : A[σ]].
Proof.
  induction 1 as [Γ d|Γ d d' n Hin IH]; intros σ Hσ; inversion Hσ as [|? ? ? Hσ' Hz]; subst.
  - replace (d⟨↑⟩[σ]) with (d[↑ >> σ]) by (now asimpl). exact Hz.
  - replace ((ren_term ↑ d)[σ]) with (d[↑ >> σ]) by (now asimpl). exact (IH _ Hσ').
Qed.

Section CFund.
  Variable R : Modality.
  Hypothesis CL : CountLaws R.
  Variable decode : grade -> M R.
  Variable Δ : context.
  Variable wfΔ : [|-[de] Δ].
  Variable ρ : nat -> ttm.

  Local Notation usage := (usage R decode).
  Local Notation I := (CInterp1 R decode Δ ρ).
  Local Notation ext := (ext R decode).
  Local Notation arg := (arg R decode).
  Local Notation natrec_body := (natrec_body R decode).
  Local Notation lv := (lv R).
  Local Notation sub := (@sub R).
  Local Notation ub := (@ub R).

  (** ** Wrappers *)
  Lemma C_det A P Q t v g : I A P -> I A Q -> [Δ |-[de] t : A] -> P t v g -> Q t v g.
  Proof. intros HP HQ Ht H. eapply (cinterp_det R decode Δ ρ true _ A P HP Q HQ t v g Ht), H. Qed.

  Lemma C_conv A B P : I A P -> [Δ |-[de] A ≅ B] -> I B P.
  Proof. intros HP H. eapply cinterp_conv; eassumption. Qed.

  Lemma C_exp A P t t' v g : I A P -> [Δ |-[de] t : A] -> [t ⤳* t'] -> P t' v g -> P t v g.
  Proof. intros HP Ht Hr H. eapply (cinterp_exp R decode Δ ρ true _ (cinterp0_exp R decode Δ ρ)); eassumption. Qed.

  Lemma C_back A P t v v' tr g' g : I A P -> [Δ |-[de] t : A] -> csteps ρ v v' tr -> P t v' g' ->
    sub g (vadd (embt tr) g') -> P t v g.
  Proof. intros HP Ht Hr H Hg. eapply (crel_back R CL); eassumption. Qed.

  Lemma C_sub A P t v g' g : I A P -> [Δ |-[de] t : A] -> P t v g' -> sub g g' -> P t v g.
  Proof. intros HP Ht H Hg. eapply (crel_sub R CL); eassumption. Qed.

  Lemma C_pure A P t v v' g : I A P -> [Δ |-[de] t : A] -> cstep ρ v v' nil -> P t v' g -> P t v g.
  Proof.
    intros HP Ht Hr H. eapply C_back; [exact HP|exact Ht|apply csteps1, Hr|exact H|].
    apply sub_vadd_nil.
  Qed.

  Lemma C_univ_rel P X v g : I U P -> [Δ |-[de] X : U] -> P X v g.
  Proof.
    intros HP HX. apply cinterp_univ_inv in HP as [_ HP]. apply HP.
    now apply cinterp0_total.
  Qed.

  Lemma C_total A : [Δ |-[de] A] -> exists P, I A P.
  Proof. now apply cinterp1_total. Qed.

  (** ** Budget arithmetic *)
  Lemma ub_le' p q : Modality.le R p q -> ub p q.
  Proof. apply ub_le. Qed.

  Lemma sub_zero_l (g : lv) : sub (fun _ => zero R) g -> forall h, sub h (fun _ => zero R) -> sub h g.
  Proof. intros H1 h H2. eapply (sub_trans R CL); eassumption. Qed.

  Lemma sumv_vzero n gs : forall l, sumv n vzero gs l = zero R.
  Proof. intros l. apply sumv_zero. reflexivity. Qed.

  Lemma bud_zero n γ gs : vle γ vzero -> sub (sumv n γ gs) (embt nil).
  Proof.
    intros H. eapply (sub_trans R CL); [apply (sumv_vle R n vzero γ gs H)|].
    apply sub_le. intros l. rewrite sumv_vzero. apply le_refl.
  Qed.

  Lemma bud_lam n γ g p ga gs : vle γ g ->
    sub (vadd (sumv n γ gs) (vmul p ga)) (vadd (embt nil) (sumv (S n) (scons p g) (scons ga gs))).
  Proof.
    intros H l. unfold vadd, vmul. rewrite embt_nil, (add_0_l R), sumv_scons, (add_comm R (mul R p (ga l))).
    apply ub_le, add_mono; [apply sumv_le, H|apply le_refl].
  Qed.

  Lemma bud_app n γ g d p gs : vle γ (vadd g (vmul p d)) ->
    sub (sumv n γ gs) (vadd (sumv n g gs) (vmul p (sumv n d gs))).
  Proof.
    intros H l.
    change (vadd (sumv n g gs) (vmul p (sumv n d gs)) l) with (add R (sumv n g gs l) (mul R p (sumv n d gs l))).
    rewrite <- sumv_mul, <- sumv_add.
    apply ub_le, sumv_le, H.
  Qed.

  Lemma bud_nr n γ p r g d e gs : vle γ (vnr p r g d e) ->
    sub (sumv n γ gs) (fun l => nr R p r (sumv n g gs l) (sumv n d gs l) (sumv n e gs l)).
  Proof.
    intros H l. apply ub_le. eapply le_trans; [apply sumv_le, H|]. apply (sumv_nr R CL).
  Qed.

  Lemma bud_J n γ g d gs tr : vle γ (vadd d g) -> sub (sumv n d gs) (embt tr) ->
    sub (sumv n γ gs) (vadd (embt tr) (sumv n g gs)).
  Proof.
    intros H Hd l. eapply (ub_trans R CL); [apply ub_le, sumv_le, H|].
    rewrite sumv_add. apply (ub_add_r R CL), Hd.
  Qed.

  Lemma bud_snd n γ p g1 g2 gs : vle γ (vmeet (vmul p g1) g2) ->
    sub (sumv n γ gs) (vadd (embt nil) (sumv n g2 gs)).
  Proof.
    intros H. eapply (sub_trans R CL); [|apply sub_vadd_nil].
    apply sumv_vle. intros x. eapply le_trans; [apply H|apply meet_le_r].
  Qed.

  Lemma bud_fst n γ p g1 g2 gs : Modality.le R p (one R) -> vle γ (vmeet (vmul p g1) g2) ->
    sub (sumv n γ gs) (vadd (embt nil) (sumv n g1 gs)).
  Proof.
    intros Hp H. eapply (sub_trans R CL); [|apply sub_vadd_nil].
    apply sumv_vle. intros x. eapply le_trans; [apply H|].
    eapply le_trans; [apply meet_le_l|]. unfold vmul.
    eapply le_trans; [apply mul_mono_r, Hp|]. rewrite mul_1_l. apply le_refl.
  Qed.

  Lemma bud_pairW n γ p g d gs : vle γ (vadd (vmul p g) d) ->
    sub (sumv n γ gs) (vadd (embt nil) (vadd (vmul p (sumv n g gs)) (sumv n d gs))).
  Proof.
    intros H l. apply ub_le.
    change (vadd (embt nil) (vadd (vmul p (sumv n g gs)) (sumv n d gs)) l)
      with (add R (embt nil l) (add R (mul R p (sumv n g gs l)) (sumv n d gs l))).
    rewrite embt_nil, (add_0_l R), <- sumv_mul, <- sumv_add. apply sumv_le, H.
  Qed.

  (** [prodrec r]: the scrutinee's budget is paid [r] times; [PRgood r] turns [r] times
      its trace into the trace. *)
  Lemma bud_prodrec n γ r p g d ga gb gs tr : PRgood r -> vle γ (vadd (vmul r g) d) ->
    sub (sumv n g gs) (vadd (embt tr) (vadd (vmul p ga) gb)) ->
    sub (sumv n γ gs)
      (vadd (embt tr) (sumv (S (S n)) (scons r (scons (mul R r p) d)) (scons gb (scons ga gs)))).
  Proof.
    intros Hr Hle Hg l.
    change (ub (sumv n γ gs l) (add R (embt tr l)
      (add R (mul R r (gb l)) (add R (mul R (mul R r p) (ga l)) (sumv n d gs l))))).
    eapply (ub_trans R CL); [apply ub_le, sumv_le, Hle|].
    rewrite sumv_add, sumv_mul.
    eapply (ub_trans R CL); [apply (ub_add_r R CL), ub_mul, Hg|].
    change (vadd (embt tr) (vadd (vmul p ga) gb) l) with (add R (embt tr l) (add R (mul R p (ga l)) (gb l))).
    rewrite (mul_add_l R).
    eapply (ub_trans R CL); [apply (ub_add_r R CL), (ub_add_r R CL), Hr|].
    apply ub_eq. rewrite (mul_add_l R), (mul_assoc R), !(add_assoc R). f_equal. apply add_swap.
  Qed.

  (** ** Substitutions *)
  Definition CGood (Γ : context) (γ : nat -> M R) (σ : nat -> term) (s : nat -> ttm) (gs : nat -> lv) : Prop :=
    forall x A, in_ctx Γ x A -> inE R (γ x) = false ->
      forall P, I A[σ] P -> P (σ x) (s x) (gs x).

  Definition CValid (Γ : context) (γ : nat -> M R) (t A : term) : Prop :=
    forall σ s gs, [Δ |-[de]s σ : Γ] -> CGood Γ γ σ s gs ->
      forall P, I A[σ] P -> P t[σ] (tsubst s (ext t)) (sumv (length Γ) γ gs).

  Lemma cgood_mono Γ g d σ s gs :
    (forall x, inE R (d x) = false -> inE R (g x) = false) -> CGood Γ g σ s gs -> CGood Γ d σ s gs.
  Proof. intros H Hg x A Hin Hx. apply Hg; auto. Qed.

  Lemma cgood_vle Γ g d σ s gs : vle g d -> CGood Γ g σ s gs -> CGood Γ d σ s gs.
  Proof. intros H. apply cgood_mono. intros x Hx. eapply nE_le; [apply H|exact Hx]. Qed.

  Lemma cgood_cons Γ γ σ s gs A a w ga p PA :
    CGood Γ γ σ s gs -> I A[σ] PA -> [Δ |-[de] a : A[σ]] -> (inE R p = false -> PA a w ga) ->
    CGood (Γ,, A) (scons p γ) (a .: σ) (tcons w s) (scons ga gs).
  Proof.
    intros Hg HA Ha Hw x B Hin. inversion Hin; subst; intros Hp P HP; cbn in Hp |- *;
      rewrite shift_scons in HP.
    - eapply C_det; [exact HA|exact HP|exact Ha|]. now apply Hw.
    - eapply Hg; eassumption.
  Qed.

  Lemma tm_subst_eq' Γ t A σ T : [Γ |-[de] t : A] -> [Δ |-[de]s σ : Γ] -> A[σ] = T ->
    [Δ |-[de] t[σ] : T].
  Proof. intros Ht Hσ <-. eapply tm_subst; eassumption. Qed.

  Ltac tysubst tac := eapply tm_subst_eq'; [tac|eassumption|try reflexivity].

  Lemma csteps_snoc t t' t'' tr : csteps ρ t t' tr -> cstep ρ t' t'' nil -> csteps ρ t t'' tr.
  Proof.
    intros H1 H2. rewrite <- (app_nil_r tr). eapply csteps_trans; [exact H1|].
    apply csteps1, H2.
  Qed.

  (** [natrec] on a related numeral: by induction on [NatC]. *)
  Lemma cnatrec_rel gp gq P hz hs z s (Z S : lv) :
    [Δ,, tNat |-[de] P] -> [Δ |-[de] hz : P[tZero..]] -> [Δ |-[de] hs : elimSuccHypTy gp gq P] ->
    (forall Q, I P[tZero..] Q -> Q hz z Z) ->
    (forall PH, I (elimSuccHypTy gp gq P) PH -> PH hs s S) ->
    forall m vm Nm, NatC R ρ m vm Nm -> [Δ |-[de] m : tNat] ->
    forall Q, I P[m..] Q -> Q (tNatElim gp gq P hz hs m) (tnatrec z (natrec_body gp gq s) vm)
      (fun l => nr R (decode gp) (decode gq) (Z l) (S l) (Nm l)).
  Proof.
    intros HP Hz Hs Hzrel Hsrel.
    assert (Hne : forall m, [Δ |-[de] m : tNat] -> [Δ |-[de] tNatElim gp gq P hz hs m : P[m..]])
      by (intros; now econstructor).
    induction 1 as [m vm tr Nm Hr Hv HN|m vm m1 vm1 tr Nm Nm1 Hr Hv Hrec IH HN]; intros Hm Q HQ.
    - assert (Hc : [Δ |-[de] P[m..] ≅ P[tZero..]]).
      { eapply ty_conv_subst1; [now eapply tm_conv_red|now eapply TypeRefl]. }
      eapply C_exp with (t' := hz); [exact HQ|now apply Hne|..].
      { etransitivity; [exact (redalg_natElim Hr)|]. apply redalg_one_step. constructor. }
      eapply C_back; [eapply C_conv; [exact HQ|exact Hc]|exact Hz|..].
      { eapply csteps_snoc; [exact (csteps_nr _ _ _ _ _ _ Hv)|apply c_nrZ]. }
      { apply Hzrel. eapply C_conv; [exact HQ|exact Hc]. }
      intros l. apply (nrZ_budget R CL), HN.
    - assert (Hsucc : [Δ |-[de] tSucc m1 : tNat]) by (eapply subject_reduction_raw; eassumption).
      assert (Hm1 : [Δ |-[de] m1 : tNat]).
      { apply termGen' in Hsucc as (? & [_ ?] & _). assumption. }
      assert (Hc : [Δ |-[de] P[m..] ≅ P[(tSucc m1)..]]).
      { eapply ty_conv_subst1; [now eapply tm_conv_red|now eapply TypeRefl]. }
      pose proof (C_conv _ _ _ HQ Hc) as HQ'.
      assert (Happ : [Δ |-[de] tApp gq (tApp gp hs m1) (tNatElim gp gq P hz hs m1) : P[(tSucc m1)..]]).
      { pose proof (Hne _ Hsucc) as Hs1. eapply subject_reduction_raw; [|exact Hs1].
        apply redalg_one_step. constructor. }
      eapply C_exp with (t' := tApp gq (tApp gp hs m1) (tNatElim gp gq P hz hs m1));
        [exact HQ|now apply Hne|..].
      { etransitivity; [exact (redalg_natElim Hr)|]. apply redalg_one_step. constructor. }
      destruct (C_total (elimSuccHypTy gp gq P)) as [PH HPH]; [boundary|].
      pose proof (Hsrel PH HPH) as Hh.
      unfold elimSuccHypTy in HPH.
      apply cinterp_pi_inv in HPH as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in Hh.
      destruct (Htot m1 Hm1) as [PB HPB].
      specialize (Hh m1 vm1 Nm1 PB Hm1 HPB).
      assert (H1 : PB (tApp gp hs m1) (tapp s (arg gp vm1)) (vadd S (vmul (decode gp) Nm1))).
      { apply Hh. intros _. apply (cinterp_nat_inv R decode Δ ρ true _ _ HA). exact Hrec. }
      pose proof (Hfam m1 PB Hm1 HPB) as HB.
      rewrite subst_arr in HB.
      apply cinterp_pi_inv in HB as (PA2 & PF2 & HA2 & Htot2 & Hfam2 & Hiff2).
      apply Hiff2 in H1.
      destruct (Htot2 _ (Hne m1 Hm1)) as [PB2 HPB2].
      specialize (H1 _ (tnatrec z (natrec_body gp gq s) vm1)
        (fun l => nr R (decode gp) (decode gq) (Z l) (S l) (Nm1 l)) PB2 (Hne m1 Hm1) HPB2).
      pose proof (Hfam2 _ PB2 (Hne m1 Hm1) HPB2) as HB2.
      replace (_[_][_]) with P[(tSucc m1)..] in HB2 by (now bsimpl).
      eapply C_back; [exact HQ'|exact Happ|..].
      { eapply csteps_snoc; [exact (csteps_nr _ _ _ _ _ _ Hv)|apply c_nrS]. }
      { rewrite natrec_body_step. eapply C_det; [exact HB2|exact HQ'|exact Happ|]. apply H1. intros _. apply IH; [exact Hm1|exact HA2]. }
      intros l. unfold vadd, vmul. apply (nrS_budget R CL), HN.
  Qed.

  (** ** The fundamental lemma *)
  (** The grades [prodrec] may carry ([prA]) must charge the scrutinee enough ([PRgood]). *)
  Theorem cfundamental (prA : grade -> Prop)
    (HPR : forall r, prA r -> inE R (decode r) = false -> PRgood (decode r)) Γ t A :
    [Γ |-[de] t : A] -> forall γ, usage prA γ t -> CValid Γ γ t A.
  Proof.
    induction 1; intros γ Hu σ s gs Hσ Hg PP HP.
    - (* var *)
      apply gen_var in Hu. cbn.
      assert (Hn : inE R (γ n) = false).
      { pose proof (Hu n) as Hn. unfold unitv in Hn. rewrite Nat.eqb_refl in Hn.
        eapply nE_le; [exact Hn|]. apply inE_one. }
      eapply C_sub; [exact HP|now eapply well_subst_in_ctx|exact (Hg n decl i Hn PP HP)|].
      eapply (sub_trans R CL); [apply (sumv_vle R _ _ _ _ Hu)|].
      apply sub_le. intros l. rewrite sumv_unit by (eapply in_ctx_lt; eassumption). apply le_refl.
    - (* Π code *)
      apply C_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* λ *)
      apply gen_lam in Hu as (g & Hle & Hb).
      cbn in HP |- *.
      apply cinterp_pi_inv in HP as (PA & PF & HA & Htot & Hfam & HP).
      apply HP. intros ea ew ga PB Ha HPB Hw.
      pose proof (Hfam ea PB Ha HPB) as HB.
      assert (Happ : [Δ |-[de] tApp gr (tLambda gr A[σ] t[up_term_term σ]) ea : B[up_term_term σ][ea..]]).
      { econstructor; [|exact Ha]. change (tLambda gr A[σ] t[up_term_term σ]) with (tLambda gr A t)[σ].
        tysubst ltac:(now econstructor). }
      eapply C_exp; [exact HB|exact Happ|eapply redalg_one_step; constructor|].
      assert (Hbody : [Δ |-[de] t[ea .: σ] : B[ea .: σ]]).
      { eapply tm_subst; [exact wfΔ| |eassumption]. now apply (ws_cons R decode Δ). }
      replace (t[up_term_term σ][ea..]) with t[ea .: σ] by (now asimpl).
      replace (B[up_term_term σ][ea..]) with B[ea .: σ] in HB by (now asimpl).
      eapply C_back; [exact HB|exact Hbody|apply csteps1, c_beta| |].
      2: apply (bud_lam _ _ _ _ _ _ Hle).
      rewrite tbeta1.
      eapply IHTypingDecl; [exact Hb|now apply (ws_cons R decode Δ)| |exact HB].
      eapply cgood_cons; [|exact HA|exact Ha|].
      + eapply cgood_vle; [exact Hle|exact Hg].
      + intros Hp. rewrite arg_nE by exact Hp. now apply Hw.
    - (* application *)
      apply gen_app in Hu as (g & d & Hle & Hf & Ha).
      assert (Hf' : [Δ |-[de] f[σ] : (tProd gr A B)[σ]]) by (tysubst eassumption).
      assert (Ha' : [Δ |-[de] a[σ] : A[σ]]) by (tysubst eassumption).
      destruct (C_total (tProd gr A B)[σ]) as [Pf HPf]; [boundary|].
      assert (Hgf : CGood Γ g σ s gs).
      { eapply cgood_mono; [|eapply cgood_vle; [exact Hle|exact Hg]].
        intros x Hx. now apply nE_add_l. }
      pose proof (IHTypingDecl1 g Hf σ s gs Hσ Hgf Pf HPf) as IHf.
      cbn in HPf. apply cinterp_pi_inv in HPf as (PA & PF & HA & Htot & Hfam & HPf).
      apply HPf in IHf.
      destruct (Htot _ Ha') as [PB HPB].
      pose proof (IHf a[σ] (tsubst s (ext a)) (sumv (length Γ) d gs) PB Ha' HPB) as Hres.
      cbn. rewrite tsubst_arg.
      assert (HB : I B[up_term_term σ][a[σ]..] PB) by (now apply Hfam).
      replace (B[a..][σ]) with (B[up_term_term σ][a[σ]..]) in HP by (now asimpl).
      assert (Happ : [Δ |-[de] tApp gr f[σ] a[σ] : B[up_term_term σ][a[σ]..]]) by (econstructor; eassumption).
      eapply C_sub; [exact HP|exact Happ| |apply (bud_app _ _ _ _ _ _ Hle)].
      eapply C_det; [exact HB|exact HP|exact Happ|].
      apply Hres. intros Hp.
      eapply IHTypingDecl2; [exact Ha|exact Hσ| |exact HA].
      eapply cgood_mono; [|eapply cgood_vle; [exact Hle|exact Hg]].
      intros x Hx. apply nE_add_r. now apply nE_mul.
    - (* ℕ code *)
      apply C_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* zero *)
      apply gen_zero in Hu.
      cbn in HP |- *. apply (cinterp_nat_inv R decode Δ ρ true _ _ HP).
      eapply nc_z; [reflexivity|apply cs_refl|now apply bud_zero].
    - (* succ *)
      apply gen_succ in Hu.
      cbn in HP |- *. apply (cinterp_nat_inv R decode Δ ρ true _ _ HP).
      eapply nc_s; [reflexivity|apply cs_refl| |apply sub_vadd_nil].
      eapply IHTypingDecl; [exact Hu|exact Hσ|exact Hg|now constructor].
    - (* natrec *)
      apply gen_natelim in Hu as (g & d & e & Hle & Hz & Hs & Hn).
      assert (Hall : [Δ |-[de] (tNatElim gp gq P hz hs n)[σ] : P[n..][σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall. pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HP' Hz' Hs' Hn'] & _).
      rewrite ext_natrec_subst.
      change ((tNatElim gp gq P hz hs n)[σ]) with
        (tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] n[σ]).
      assert (EP : P[n..][σ] = P[up_term_term σ][n[σ]..]) by (now bsimpl).
      rewrite EP in HP, Hall.
      eapply C_sub; [exact HP|exact Hall| |apply (bud_nr _ _ _ _ _ _ _ _ Hle)].
      eapply cnatrec_rel; [exact HP'|exact Hz'|exact Hs'|..|exact Hn'|exact HP].
      + intros Q HQ. eapply IHTypingDecl1; [exact Hz|exact Hσ| |].
        * eapply cgood_mono; [|exact Hg]. intros x Hx.
          eapply nE_le; [apply Hle|]. now apply nE_nr_z.
        * replace (P[tZero..][σ]) with (P[up_term_term σ][tZero..]) by (now bsimpl). exact HQ.
      + intros PH HPH. eapply IHTypingDecl2; [exact Hs|exact Hσ| |].
        * eapply cgood_mono; [|exact Hg]. intros x Hx.
          eapply nE_le; [apply Hle|]. now apply nE_nr_s.
        * rewrite (elimSuccHypTy_subst' R decode). exact HPH.
      + eapply IHTypingDecl3; [exact Hn|exact Hσ| |constructor].
        eapply cgood_mono; [|exact Hg]. intros x Hx.
        eapply nE_le; [apply Hle|]. now apply nE_nr_n.
    - (* Empty code *)
      apply C_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* emptyrec *)
      apply gen_emptyelim in Hu. exfalso.
      eapply (IHTypingDecl γ Hu σ s gs Hσ Hg (fun _ _ _ => False)). cbn. constructor.
    - (* Σ code *)
      apply C_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* pair *)
      apply gen_pair in Hu as (g & d & Hle & Ha & Hb).
      assert (Hall : [Δ |-[de] (tPair gr A B a b)[σ] : (tSig gr A B)[σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall, HP |- *. rewrite tsubst_arg.
      pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HA' HB' Ha' Hb'] & _).
      apply cinterp_sig_inv in HP as (PA & PF & HA & Htot & Hfam & HP). apply HP.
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
        eapply C_exp with (t' := b[σ]); [exact HB|exact Hsnd|apply redalg_one_step; constructor|].
        eapply C_back; [eapply C_conv; [exact HB|exact Hc]|exact Hb'|apply csteps1, c_sndP| |].
        2: apply (bud_snd _ _ _ _ _ _ Hle).
        eapply IHTypingDecl2; [exact Hb|exact Hσ| |].
        2:{ replace (B[a..][σ]) with (B[up_term_term σ][a[σ]..]) by (now bsimpl).
            eapply C_conv; [exact HB|exact Hc]. }
        eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_meet_r.
      + intros Hp Hp1.
        eapply C_exp with (t' := a[σ]); [exact HA|exact Hfst|apply redalg_one_step; constructor|].
        eapply C_back; [exact HA|exact Ha'|apply csteps1, c_fstP| |].
        2: apply (bud_fst _ _ _ _ _ _ Hp1 Hle).
        rewrite arg_nE by exact Hp.
        eapply IHTypingDecl1; [exact Ha|exact Hσ| |exact HA].
        eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. apply nE_meet_l. now apply nE_mul.
    - (* fst *)
      apply gen_fst in Hu as [Hg1 Hu].
      assert (Hgr : inE R (decode gr) = false) by (eapply nE_le; [exact Hg1|apply inE_one]).
      assert (Hp' : [Δ |-[de] p[σ] : (tSig gr A B)[σ]]) by (tysubst eassumption).
      destruct (C_total (tSig gr A B)[σ]) as [PS HPS]; [boundary|].
      pose proof (IHTypingDecl γ Hu σ s gs Hσ Hg PS HPS) as Hrel.
      cbn in HPS, Hp' |- *. apply cinterp_sig_inv in HPS as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in Hrel as (PB & HPB & Hb & Ha).
      eapply C_det; [exact HA|exact HP|econstructor; exact Hp'|exact (Ha Hgr Hg1)].
    - (* snd *)
      apply gen_snd in Hu.
      assert (Hp' : [Δ |-[de] p[σ] : (tSig gr A B)[σ]]) by (tysubst eassumption).
      destruct (C_total (tSig gr A B)[σ]) as [PS HPS]; [boundary|].
      pose proof (IHTypingDecl γ Hu σ s gs Hσ Hg PS HPS) as Hrel.
      cbn in HPS, Hp' |- *. apply cinterp_sig_inv in HPS as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in Hrel as (PB & HPB & Hb & _).
      assert (Hfst : [Δ |-[de] tFst gr p[σ] : A[σ]]) by (econstructor; exact Hp').
      pose proof (Hfam _ _ Hfst HPB) as HB.
      replace (B[(tFst gr p)..][σ]) with (B[up_term_term σ][(tFst gr p[σ])..]) in HP by (now bsimpl).
      eapply C_det; [exact HB|exact HP|econstructor; exact Hp'|exact Hb].
    - (* Id code *)
      apply C_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* refl *)
      apply gen_refl in Hu.
      cbn in HP |- *. apply (cinterp_id_inv R decode Δ ρ true _ _ _ _ _ HP).
      split; [exists A[σ], x[σ]; constructor; reflexivity|].
      exists nil. split; [apply cs_refl|now apply bud_zero].
    - (* J *)
      apply gen_idelim in Hu as (g & d & Hle & Hr & He).
      assert (Hall : [Δ |-[de] (tIdElim A x P hr y e)[σ] : P[e .: y..][σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall |- *. pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HA' Hx' HP' Hhr' Hy' He'] & _).
      destruct (IHTypingDecl4 d He σ s gs Hσ) with (P := IdC R ρ) as [(A1 & x1 & [Hred]) (tr & Hve & Hd)].
      { eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_l. }
      { cbn. constructor. }
      assert (EP : P[e .: y..][σ] = P[up_term_term (up_term_term σ)][e[σ] .: y[σ]..]) by (now bsimpl).
      rewrite EP in HP, Hall.
      pose proof (J_motive_conv _ wfΔ _ _ _ _ _ _ _ HA' Hx' HP' Hy' He' Hred) as Hc.
      eapply C_back; [exact HP|exact Hall|..].
      { eapply csteps_snoc; [exact (csteps_nr _ _ _ _ _ _ Hve)|apply c_nrZ]. }
      2: apply (bud_J _ _ _ _ _ _ Hle Hd).
      eapply C_exp with (t' := hr[σ]); [exact HP|exact Hall|..].
      { etransitivity; [exact (redalg_idElim Hred)|]. apply redalg_one_step. constructor. }
      eapply IHTypingDecl2; [exact Hr|exact Hσ| |].
      + eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r.
      + replace (P[tRefl A x .: x..][σ]) with
          (P[up_term_term (up_term_term σ)][tRefl A[σ] x[σ] .: x[σ]..]) by (now bsimpl).
        eapply C_conv; [exact HP|exact Hc].
    - (* Σʷ code *)
      apply C_univ_rel; [exact HP|]. tysubst ltac:(now econstructor).
    - (* weak pair: already a value; the budget pays [p] times the first component *)
      apply gen_pairW in Hu as (g & d & Hle & Ha & Hb).
      assert (Hall : [Δ |-[de] (tPairW gr A B a b)[σ] : (tSigW gr A B)[σ]])
        by (tysubst ltac:(now econstructor)).
      cbn in Hall, HP |- *. rewrite tsubst_arg.
      pose proof Hall as Hall'.
      apply termGen' in Hall' as (? & [_ HA' HB' Ha' Hb'] & _).
      apply cinterp_sigW_inv in HP as (PA & PF & HA & Htot & Hfam & HP). apply HP.
      destruct (Htot _ Ha') as [PB HPB].
      exists gr, A[σ], B[up_term_term σ], a[σ], b[σ], (arg gr (tsubst s (ext a))),
        (tsubst s (ext b)), nil, (sumv (length Γ) g gs), (sumv (length Γ) d gs), PB.
      split; [constructor; reflexivity|].
      split; [apply cs_refl|split; [exact HPB|split; [|split]]].
      + pose proof (Hfam _ _ Ha' HPB) as HB.
        eapply IHTypingDecl2; [exact Hb|exact Hσ| |].
        2:{ replace (B[a..][σ]) with (B[up_term_term σ][a[σ]..]) by (now bsimpl). exact HB. }
        eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r.
      + intros Hp. rewrite arg_nE by exact Hp.
        eapply IHTypingDecl1; [exact Ha|exact Hσ| |exact HA].
        eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. apply nE_add_l. now apply nE_mul.
      + apply (bud_pairW _ _ _ _ _ _ Hle).
    - (* prodrec: the scrutinee is forced once, to a pair; [PRgood r] pays for it *)
      apply gen_prodrec in Hu as (g & d & Hle & Hpr & Hr & Hgn & Hdu).
      match goal with HC : WfTypeDecl (Γ,, tSigW gr A B) C |- _ => rename HC into HCΓ end.
      assert (Hall : [Δ |-[de] (tProdRec r gr C t u)[σ] : C[t..][σ]])
        by (eapply (tm_subst_eq' Γ); [eapply wfTermProdRec; eassumption|eassumption|reflexivity]).
      assert (Ht' : [Δ |-[de] t[σ] : (tSigW gr A B)[σ]]) by (tysubst eassumption).
      destruct (C_total (tSigW gr A B)[σ]) as [PS HPS]; [boundary|].
      assert (Hgd : CGood Γ d σ s gs).
      { eapply cgood_mono; [|exact Hg]. intros z Hz.
        eapply nE_le; [apply Hle|]. now apply nE_add_r. }
      pose proof (IHTypingDecl1 g Hgn σ s gs Hσ) as IHn.
      specialize (IHn ltac:(eapply cgood_mono; [|exact Hg]; intros z Hz;
        eapply nE_le; [apply Hle|]; apply nE_add_l; now apply nE_mul) PS HPS).
      cbn in HPS, Ht'. apply cinterp_sigW_inv in HPS as (PA & PF & HA & Htot & Hfam & Hiff).
      apply Hiff in IHn as (g' & A' & B' & a & b & va & vb & tr & ga & gb & PB & [Hred] & Hv & HPB & Hb & Ha & Hgb).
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
      eapply C_exp with (t' := u[b .: (a .: σ)]); [exact HP|exact Hall|exact Hred2|].
      eapply C_back with (v' := tsubst (tcons vb (tcons va s)) (ext u)) (tr := tr)
        (g' := sumv (length ((Γ,, A),, B)) (scons (decode r) (scons (mul R (decode r) (decode gr)) d))
                 (scons gb (scons ga gs)));
        [exact HP|exact Hbody|..].
      { eapply csteps_snoc; [exact (csteps_pr _ _ _ _ _ Hv)|].
        rewrite <- tbeta2. apply c_prP. }
      { pose proof (IHTypingDecl2 _ Hdu (b .: (a .: σ)) (tcons vb (tcons va s)) (scons gb (scons ga gs))) as IHu.
        unfold CValid in IHu. apply IHu.
        - apply (ws_cons R decode Δ); [apply (ws_cons R decode Δ); [exact Hσ|exact Hta]|]. exact Htb'.
        - eapply cgood_cons; [eapply cgood_cons; [exact Hgd|exact HA|exact Hta|]| |exact Htb'|].
          + intros Hp. apply Ha. eapply nE_mul_r; exact Hp.
          + exact HB.
          + intros _. exact Hb.
        - rewrite prodRecMotive_scons2'. eapply C_conv; [exact HP|now eapply TypeSym]. }
      cbn [length]. eapply bud_prodrec; [now apply HPR|exact Hle|exact Hgb].
    - (* conversion *)
      eapply IHTypingDecl; [exact Hu|exact Hσ|exact Hg|].
      eapply C_conv; [exact HP|]. eapply TypeSym.
      eapply ty_conv_subst; [exact wfΔ|now apply subst_refl|eassumption].
  Qed.

  (** ** From the relation at ℕ to evaluations *)
  Lemma natc_eval t v g : NatC R ρ t v g ->
    exists k tr, sevaln t k /\ cevaln ρ v k tr /\ sub g (embt tr).
  Proof.
    induction 1 as [t v tr g Hr Hv Hg|t v t' v' tr g g' Hr Hv _ IH Hg].
    - exists 0, tr. split; [now constructor|split; [now constructor|exact Hg]].
    - destruct IH as (k & tr' & Hs & Hc & Hg').
      exists (S k), (tr ++ tr').
      split; [econstructor; eassumption|split; [econstructor; eassumption|]].
      eapply (sub_trans R CL); [exact Hg|]. intros l. unfold vadd. rewrite embt_app.
      apply (ub_add_l R CL), Hg'.
  Qed.

  (** Labels: the free variable [x] of the program stands for [σ x]; looking it up
      ([c_var]) costs one use of [x]. *)
  Lemma cgood_labels Γ γ σ : [Δ |-[de]s σ : Γ] ->
    (forall x A P, in_ctx Γ x A -> inE R (γ x) = false -> I A[σ] P ->
       P (σ x) (ρ x) (fun _ => zero R)) ->
    CGood Γ γ σ tvar (fun y => @unitv R y).
  Proof.
    intros Hσ H x A Hin Hx P HP.
    eapply C_back; [exact HP|now eapply well_subst_in_ctx|apply csteps1, c_var|exact (H x A P Hin Hx HP)|].
    intros l. apply ub_le. unfold vadd, embt, cnt, unitv. cbn.
    rewrite (add_0_r R). destruct (Nat.eq_dec x l) as [->|Hne].
    - rewrite Nat.eqb_refl. cbn. rewrite (add_0_r R). apply le_refl.
    - destruct (Nat.eqb_spec l x); [congruence|]. cbn. apply le_refl.
  Qed.

  (** Quantitative soundness over [Δ], with labels for the variables of [Γ]. *)
  Lemma count_sound_gen (prA : grade -> Prop)
    (HPR : forall r, prA r -> inE R (decode r) = false -> PRgood (decode r))
    Γ γ t σ : [Γ |-[de] t : tNat] -> usage prA γ t -> [Δ |-[de]s σ : Γ] ->
    CGood Γ γ σ tvar (fun y => @unitv R y) ->
    exists k tr, sevaln t[σ] k /\ cevaln ρ (ext t) k tr /\
      forall x, x < length Γ -> ub (γ x) (emb1 (cnt tr x)).
  Proof.
    intros Ht Hu Hσ Hg.
    destruct (C_total tNat) as [P HP]; [now constructor|].
    pose proof (cfundamental prA HPR Γ t tNat Ht γ Hu σ tvar _ Hσ Hg P HP) as H.
    rewrite tsubst_tvar in H. cbn in HP.
    apply (cinterp_nat_inv R decode Δ ρ true _ _ HP) in H.
    destruct (natc_eval _ _ _ H) as (k & tr & Hs & Hc & Hb).
    exists k, tr. split; [exact Hs|split; [exact Hc|]].
    intros x Hx. specialize (Hb x). rewrite sumv_pick in Hb by exact Hx. exact Hb.
  Qed.

End CFund.

Section CountSound.
  Variable R : Modality.
  Hypothesis CL : CountLaws R.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.
  Hypothesis HPR : forall r, prA r -> inE R (decode r) = false -> PRgood (decode r).

  (** Quantitative soundness.  [t : ℕ] in [Γ] with usage [γ]; [σ] closes [Γ], and every
      [σ x] has some usage.  The free variables of [ext t] are labels: [c_var x] looks
      [x] up in [ρ x := ext (σ x)] and records [x] in the trace.  Then [t[σ]] evaluates
      to a numeral [k], the labelled evaluation of [ext t] reaches the same numeral with
      a trace [tr], and every variable [x] of [Γ] is looked up at least [γ x] times, up
      to an element of [E]: [γ x ≤ cnt tr x + e] with [e ∈ E].  Read with an interval
      instance this gives lower and upper bounds (stage R5c). *)
  Theorem count_sound Γ γ t σ :
    [Γ |-[de] t : tNat] -> usage R decode prA γ t -> [ε |-[de]s σ : Γ] ->
    (forall x, exists δ, usage R decode prA δ (σ x)) ->
    exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext R decode (σ x)) (ext R decode t) k tr /\
      forall x, x < length Γ -> ub (γ x) (emb1 (cnt tr x)).
  Proof.
    intros Ht Hu Hσ Hus.
    eapply (count_sound_gen R CL decode ε wfc_nil _ prA HPR); [exact Ht|exact Hu|exact Hσ|].
    apply (cgood_labels R CL decode ε); [exact Hσ|].
    intros x A P Hin _ HP.
    destruct (Hus x) as [δ Hδ].
    pose proof (well_subst_in_ctx _ _ _ _ Hin _ Hσ) as Hx.
    pose proof (cfundamental R CL decode ε wfc_nil (fun x => ext R decode (σ x)) prA HPR
      ε (σ x) A[σ] Hx δ Hδ tRel tvar (fun _ _ => zero R)) as H.
    assert (E1 : (σ x)[tRel] = σ x) by (now asimpl).
    assert (E2 : A[σ][tRel] = A[σ]) by (now asimpl).
    specialize (H ltac:(constructor) ltac:(intros ? ? Hin'; inversion Hin') P).
    rewrite E2, E1, tsubst_tvar in H. exact (H HP).
  Qed.
End CountSound.

Print Assumptions count_sound.
