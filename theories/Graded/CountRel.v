(** * LogRel.Graded.CountRel: the counting relation (stage R5).

    For a fixed context [Δ] and label environment [ρ], [CInterpExt hasU IU A P] says that
    the source type [A] relates a source term, a target term and a budget (a label vector)
    by [P].  It is the erasure relation of [ErasureRel.v] with a budget: [P t v g] says
    that [v] is related to [t] and that the counting evaluation of [v] (which forces the
    labels it meets, [Count.v]) is paid for by [g], up to a slack in E.

    - [ℕ]: both sides evaluate to the same numeral, and [g] pays for the trace of the
      target's evaluation ([NatC]).
    - [Π^p A B]: for every [a : A] and target [w] related to it at budget [ga] (when
      [p ∉ E]), [t ·^p a] is related to [v] applied to [w] at budget [g + p·ga].
    - [Σ^p A B]: the second projection is related at budget [g]; so is the first when
      [p ∉ E] and [p ≤ 1] (the condition of the usage rule of [fst]).
    - [Σʷ^p A B] (stage R2): the source evaluates to a weak pair, the target (with a
      trace [tr]) to a target pair; [g] pays for [tr], for the second component and for
      [p] times the first.
    - [Id A x y]: the source evaluates to [refl]; the target evaluates to [tzero], paid
      for by [g].
    - [U]: the source is a small type; neutral types relate everything; [Empty] nothing.
    - [List A] (stage I4): both sides evaluate to lists of the same length ([ListC]); at
      each [cons] the budget pays for the trace that reached it, for the head (in full:
      [cons] uses its head once) and for the tail.
    - [Prop] and [Prf P] (stage J): everything is related at every budget; propositions
      and proofs are erased and never evaluated.

    Properties as for the erasure relation; closure under expansion of the target now
    costs the trace of the expansion ([crel_back]), and [crel_sub] weakens a budget. *)
From Stdlib Require Import List.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences
  TypeInjectivityConsequences NeutralConvProperties LogRelConsequences.
From LogRel.Graded Require Import Modality Usage Target Erasure ErasureRel Count.

Import DeclarativeTypingData DeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel.

Section CRel.
  Variable R : Modality.
  Hypothesis CL : CountLaws R.
  Variable decode : grade -> M R.
  Variable Δ : context.
  Variable ρ : nat -> ttm.

  Local Notation arg := (arg R decode).
  Local Notation nE := (nE R decode).
  Local Notation lv := (lv R).

  Definition CRel := term -> ttm -> lv -> Prop.

  Inductive NatC : CRel :=
  | nc_z (t : term) (v : ttm) (tr : list nat) (g : lv) :
      [t ⤳* tZero] -> csteps ρ v tzero tr -> sub g (embt tr) -> NatC t v g
  | nc_s (t : term) (v : ttm) (t' : term) (v' : ttm) (tr : list nat) (g g' : lv) :
      [t ⤳* tSucc t'] -> csteps ρ v (tsucc v') tr -> NatC t' v' g' ->
      sub g (vadd (embt tr) g') -> NatC t v g.

  Definition PiC (p : grade) (A : term) (PA : CRel) (PF : term -> CRel -> Prop) : CRel :=
    fun t v g => forall a w ga PB, [Δ |-[de] a : A] -> PF a PB -> (nE p -> PA a w ga) ->
      PB (tApp p t a) (tapp v (arg p w)) (vadd g (vmul (decode p) ga)).

  Definition SigC (p : grade) (PA : CRel) (PF : term -> CRel -> Prop) : CRel :=
    fun t v g => exists PB, PF (tFst p t) PB /\ PB (tSnd p t) (tsnd v) g /\
      (nE p -> Modality.le R (decode p) (one R) -> PA (tFst p t) (tfst v) g).

  (** Weak Σ: the target evaluates (with trace [tr]) to a target pair; the budget pays
      for [tr], for the second component and for [p] times the first. *)
  Definition SigWC (p : grade) (PA : CRel) (PF : term -> CRel -> Prop) : CRel :=
    fun t v g => exists g' A' B' a b va vb tr ga gb PB,
      inhabited (RedClosureAlg t (tPairW g' A' B' a b)) /\ csteps ρ v (tprod va vb) tr /\
      PF a PB /\ PB b vb gb /\ (nE p -> PA a va ga) /\
      sub g (vadd (embt tr) (vadd (vmul (decode p) ga) gb)).

  Definition IdC : CRel := fun t v g =>
    (exists A' x', inhabited (RedClosureAlg t (tRefl A' x'))) /\
    exists tr, csteps ρ v tzero tr /\ sub g (embt tr).

  (** Lists: the target evaluates (with trace [tr]) to [tlnil] or to [tlcons vh vtl]; the
      budget pays for [tr], the head and the tail. *)
  Inductive ListC (PA : CRel) : CRel :=
  | lc_nil t v A' tr g : [t ⤳* tNil A'] -> csteps ρ v tlnil tr -> sub g (embt tr) -> ListC PA t v g
  | lc_cons t v A' h tl vh vtl tr g gh gtl : [t ⤳* tCons A' h tl] ->
      csteps ρ v (tlcons vh vtl) tr -> PA h vh gh -> ListC PA tl vtl gtl ->
      sub g (vadd (embt tr) (vadd gh gtl)) -> ListC PA t v g.

  Inductive CInterpExt (hasU : bool) (IU : term -> Prop) : term -> CRel -> Prop :=
  | CI_univ : hasU = true -> CInterpExt hasU IU U (fun A _ _ => IU A)
  | CI_nat : CInterpExt hasU IU tNat NatC
  | CI_empty : CInterpExt hasU IU tEmpty (fun _ _ _ => False)
  | CI_ne A : whne A -> CInterpExt hasU IU A (fun _ _ _ => True)
  | CI_pi p A B PA (PF : term -> CRel -> Prop) :
      CInterpExt hasU IU A PA ->
      (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) ->
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> CInterpExt hasU IU B[a..] PB) ->
      CInterpExt hasU IU (tProd p A B) (PiC p A PA PF)
  | CI_sig p A B PA (PF : term -> CRel -> Prop) :
      CInterpExt hasU IU A PA ->
      (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) ->
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> CInterpExt hasU IU B[a..] PB) ->
      CInterpExt hasU IU (tSig p A B) (SigC p PA PF)
  | CI_id A x y : CInterpExt hasU IU (tId A x y) IdC
  | CI_red A A' P : [A ⤳ A'] -> CInterpExt hasU IU A' P -> CInterpExt hasU IU A P
  | CI_iff A P P' : CInterpExt hasU IU A P -> (forall t v g, P t v g <-> P' t v g) ->
      CInterpExt hasU IU A P'
  | CI_sigW p A B PA (PF : term -> CRel -> Prop) :
      CInterpExt hasU IU A PA ->
      (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) ->
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> CInterpExt hasU IU B[a..] PB) ->
      CInterpExt hasU IU (tSigW p A B) (SigWC p PA PF)
  | CI_list A PA : CInterpExt hasU IU A PA -> CInterpExt hasU IU (tList A) (ListC PA)
  | CI_prop : CInterpExt hasU IU tProp (fun _ _ _ => True)
  | CI_prf P : CInterpExt hasU IU (tPrf P) (fun _ _ _ => True).

  Definition CInterp0 : term -> CRel -> Prop := CInterpExt false (fun _ => False).
  Definition CIU1 : term -> Prop := fun A => exists P, CInterp0 A P.
  Definition CInterp1 : term -> CRel -> Prop := CInterpExt true CIU1.

  Lemma natc_exp t t' v g : [t ⤳* t'] -> NatC t' v g -> NatC t v g.
  Proof.
    intros Hr H. destruct H as [t' v tr g H1 H2 H3|t' v t'' v' tr g g' H1 H2 H3 H4].
    - eapply nc_z; [etransitivity; eassumption|exact H2|exact H3].
    - eapply nc_s; [etransitivity; eassumption|exact H2|exact H3|exact H4].
  Qed.

  Lemma natc_back t v v' tr g' g : csteps ρ v v' tr -> NatC t v' g' -> sub g (vadd (embt tr) g') ->
    NatC t v g.
  Proof.
    intros Hs H Hg. destruct H as [t v' tr2 g' H1 H2 H3|t v' t'' v'' tr2 g' g'' H1 H2 H3 H4].
    - eapply nc_z; [exact H1|eapply csteps_trans; eassumption|].
      intros l. eapply (ub_trans R CL); [apply Hg|]. unfold vadd. rewrite embt_app.
      apply (ub_add_l R CL), H3.
    - eapply nc_s; [exact H1|eapply csteps_trans; eassumption|exact H3|].
      eapply sub_back; eassumption.
  Qed.

  Lemma listc_exp PA t t' v g : [t ⤳* t'] -> ListC PA t' v g -> ListC PA t v g.
  Proof.
    intros Hr H. destruct H.
    - eapply lc_nil; [etransitivity; eassumption|eassumption..].
    - eapply lc_cons; [etransitivity; eassumption|eassumption..].
  Qed.

  Lemma listc_back PA t v v' tr g' g : csteps ρ v v' tr -> ListC PA t v' g' ->
    sub g (vadd (embt tr) g') -> ListC PA t v g.
  Proof.
    intros Hs H Hg. destruct H as [t v' A' tr2 g' H1 H2 H3|t v' A' h tl vh vtl tr2 g' gh gtl H1 H2 H3 H4 H5].
    - eapply lc_nil; [exact H1|eapply csteps_trans; eassumption|].
      intros l. eapply (ub_trans R CL); [apply Hg|]. unfold vadd. rewrite embt_app.
      apply (ub_add_l R CL), H3.
    - eapply lc_cons; [exact H1|eapply csteps_trans; eassumption|exact H3|exact H4|].
      eapply sub_back; eassumption.
  Qed.

  (** [ListC] is monotone in the element relation, on well-typed lists. *)
  Lemma listc_mono A PA PA' :
    (forall h w g, [Δ |-[de] h : A] -> PA h w g -> PA' h w g) ->
    forall t v g, [Δ |-[de] t : tList A] -> ListC PA t v g -> ListC PA' t v g.
  Proof.
    intros Hmono t v g Ht H. induction H.
    - eapply lc_nil; eassumption.
    - pose proof (subject_reduction_raw _ _ _ _ H Ht) as Hc.
      destruct (cons_tm_inv _ _ _ _ _ Hc) as [Hh Htl].
      eapply lc_cons; eauto.
  Qed.

  Section Props.
  Variable hasU : bool.
  Variable IU : term -> Prop.
  Local Notation I := (CInterpExt hasU IU).

  Lemma cinterp_reds A A' P : [A ⤳* A'] -> I A' P -> I A P.
  Proof. induction 1; eauto using CInterpExt. Qed.

  Ltac nored := solve [exfalso; eapply whnf_nored; [|eassumption]; now constructor].

  Lemma cinterp_fwd1 A A' P : I A P -> [A ⤳ A'] -> I A' P.
  Proof.
    induction 1; intros Hr; try nored.
    - revert Hr. match goal with Ho : [_ ⤳ _] |- _ => intros Hr; rewrite <- (ored_det Ho Hr) end.
      assumption.
    - eapply CI_iff; eauto.
  Qed.

  Lemma cinterp_fwd A A' P : I A P -> [A ⤳* A'] -> I A' P.
  Proof. intros H Hr; induction Hr; eauto using cinterp_fwd1. Qed.

  (** *** Inversion on whnfs *)
  Lemma cinterp_univ_inv P : I U P -> hasU = true /\ forall t v g, P t v g <-> IU t.
  Proof.
    intros H. remember U as T eqn:E. induction H; try discriminate.
    - split; [assumption|tauto].
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - destruct (IHCInterpExt E) as [? H1]. split; [assumption|]. intros. rewrite <- H0. apply H1.
  Qed.

  Lemma cinterp_nat_inv P : I tNat P -> forall t v g, P t v g <-> NatC t v g.
  Proof.
    intros H. remember tNat as T eqn:E. induction H; try discriminate.
    - tauto.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHCInterpExt.
  Qed.

  Lemma cinterp_empty_inv P : I tEmpty P -> forall t v g, P t v g <-> False.
  Proof.
    intros H. remember tEmpty as T eqn:E. induction H; try discriminate.
    - tauto.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHCInterpExt.
  Qed.

  Lemma cinterp_id_inv A x y P : I (tId A x y) P -> forall t v g, P t v g <-> IdC t v g.
  Proof.
    intros H. remember (tId A x y) as T eqn:E. induction H; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - tauto.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHCInterpExt.
  Qed.

  Lemma cinterp_prop_inv P : I tProp P -> forall t v g, P t v g <-> True.
  Proof.
    intros H. remember tProp as T eqn:E. induction H; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHCInterpExt.
    - tauto.
  Qed.

  Lemma cinterp_prf_inv Q P : I (tPrf Q) P -> forall t v g, P t v g <-> True.
  Proof.
    intros H. remember (tPrf Q) as T eqn:E. induction H; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHCInterpExt.
    - tauto.
  Qed.

  Lemma cinterp_ne_inv A P : whne A -> I A P -> forall t v g, P t v g <-> True.
  Proof.
    intros Hne H. induction H.
    all: try solve [inversion Hne].
    - tauto.
    - exfalso. eapply whnf_nored; [|eassumption]. now apply whnf_whne.
    - intros. rewrite <- H0. now apply IHCInterpExt.
  Qed.

  Definition CPiData p A B P :=
    exists PA PF, I A PA /\ (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) /\
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> I B[a..] PB) /\
      (forall t v g, P t v g <-> PiC p A PA PF t v g).

  Definition CSigData p A B P :=
    exists PA PF, I A PA /\ (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) /\
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> I B[a..] PB) /\
      (forall t v g, P t v g <-> SigC p PA PF t v g).

  Definition CSigWData p A B P :=
    exists PA PF, I A PA /\ (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) /\
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> I B[a..] PB) /\
      (forall t v g, P t v g <-> SigWC p PA PF t v g).

  Lemma cinterp_sigW_inv p A B P : I (tSigW p A B) P -> CSigWData p A B P.
  Proof.
    intros H. remember (tSigW p A B) as T eqn:E. revert p A B E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - destruct (IHCInterpExt _ _ _ E) as (PA & PF & H1 & H2 & H3 & H4).
      exists PA, PF. repeat split; auto; intros; [apply H4, H0|apply H0, H4]; auto.
    - injection E as -> -> ->. exists PA, PF. repeat split; auto.
  Qed.

  Lemma cinterp_list_inv A P : I (tList A) P ->
    exists PA, I A PA /\ (forall t v g, P t v g <-> ListC PA t v g).
  Proof.
    intros H. remember (tList A) as T eqn:E. revert A E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - destruct (IHCInterpExt _ E) as (PA & H1 & H2).
      exists PA. split; auto. intros. rewrite <- H0. apply H2.
    - injection E as ->. exists PA. split; auto. tauto.
  Qed.

  Lemma cinterp_pi_inv p A B P : I (tProd p A B) P -> CPiData p A B P.
  Proof.
    intros H. remember (tProd p A B) as T eqn:E. revert p A B E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - injection E as -> -> ->. exists PA, PF. repeat split; auto.
    - subst. nored.
    - destruct (IHCInterpExt _ _ _ E) as (PA & PF & H1 & H2 & H3 & H4).
      exists PA, PF. repeat split; auto; intros; [apply H4, H0|apply H0, H4]; auto.
  Qed.

  Lemma cinterp_sig_inv p A B P : I (tSig p A B) P -> CSigData p A B P.
  Proof.
    intros H. remember (tSig p A B) as T eqn:E. revert p A B E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - injection E as -> -> ->. exists PA, PF. repeat split; auto.
    - subst. nored.
    - destruct (IHCInterpExt _ _ _ E) as (PA & PF & H1 & H2 & H3 & H4).
      exists PA, PF. repeat split; auto; intros; [apply H4, H0|apply H0, H4]; auto.
  Qed.

  (** *** Determinism, on well-typed terms *)
  Lemma cinterp_det A P : I A P -> forall Q, I A Q ->
    forall t v g, [Δ |-[de] t : A] -> (P t v g <-> Q t v g).
  Proof.
    induction 1; intros Q HQ t v g Ht.
    - apply cinterp_univ_inv in HQ as [_ HQ]. now rewrite HQ.
    - now rewrite (cinterp_nat_inv _ HQ).
    - now rewrite (cinterp_empty_inv _ HQ).
    - match goal with Hw : whne _ |- _ => now rewrite (cinterp_ne_inv _ _ Hw HQ) end.
    - apply cinterp_pi_inv in HQ as (PA' & PF' & HA' & Htot' & Hfam' & HQ).
      rewrite HQ. unfold PiC. split.
      + intros Hrel a w ga PB' Ha HPB' Hw.
        destruct (H0 a Ha) as [PB HPB].
        assert (Hty : [Δ |-[de] tApp p t a : B[a..]]) by (econstructor; eassumption).
        apply (H2 a PB Ha HPB PB' (Hfam' a PB' Ha HPB') _ _ _ Hty).
        apply Hrel; auto. intros Hp. apply (IHCInterpExt PA' HA' a w ga Ha), Hw, Hp.
      + intros Hrel a w ga PB Ha HPB Hw.
        destruct (Htot' a Ha) as [PB' HPB'].
        assert (Hty : [Δ |-[de] tApp p t a : B[a..]]) by (econstructor; eassumption).
        apply (H2 a PB Ha HPB PB' (Hfam' a PB' Ha HPB') _ _ _ Hty).
        apply Hrel; auto. intros Hp. apply (IHCInterpExt PA' HA' a w ga Ha), Hw, Hp.
    - apply cinterp_sig_inv in HQ as (PA' & PF' & HA' & Htot' & Hfam' & HQ).
      rewrite HQ. unfold SigC.
      assert (Hfst : [Δ |-[de] tFst p t : A]) by (econstructor; eassumption).
      assert (Hsnd : [Δ |-[de] tSnd p t : B[(tFst p t)..]]) by (econstructor; eassumption).
      split.
      + intros (PB & HPB & Hb & Ha).
        destruct (Htot' _ Hfst) as [PB' HPB']. exists PB'. repeat split; auto.
        * apply (H2 _ PB Hfst HPB PB' (Hfam' _ _ Hfst HPB') _ _ _ Hsnd), Hb.
        * intros Hp Hle. apply (IHCInterpExt PA' HA' _ _ _ Hfst), Ha; assumption.
      + intros (PB' & HPB' & Hb & Ha).
        destruct (H0 _ Hfst) as [PB HPB]. exists PB. repeat split; auto.
        * apply (H2 _ PB Hfst HPB PB' (Hfam' _ _ Hfst HPB') _ _ _ Hsnd), Hb.
        * intros Hp Hle. apply (IHCInterpExt PA' HA' _ _ _ Hfst), Ha; assumption.
    - now rewrite (cinterp_id_inv _ _ _ _ HQ).
    - apply IHCInterpExt; [now eapply cinterp_fwd1|]. eapply typed_red_conv; eassumption.
    - rewrite <- H0. now apply IHCInterpExt.
    - apply cinterp_sigW_inv in HQ as (PA' & PF' & HA' & Htot' & Hfam' & HQ).
      rewrite HQ. unfold SigWC. split.
      + intros (g' & A' & B' & a & b & va & vb & tr & ga & gb & PB & [Hr] & Hv & HPB & Hb & Ha & Hg).
        destruct (pairW_tm_inv _ _ _ _ _ _ _ _ _ (subject_reduction_raw _ _ _ _ Hr Ht)) as [Hta Htb].
        destruct (Htot' a Hta) as [PB' HPB'].
        exists g', A', B', a, b, va, vb, tr, ga, gb, PB'. repeat split; auto.
        * apply (H2 a PB Hta HPB PB' (Hfam' a PB' Hta HPB') _ _ _ Htb), Hb.
        * intros Hp. apply (IHCInterpExt PA' HA' a va ga Hta), Ha, Hp.
      + intros (g' & A' & B' & a & b & va & vb & tr & ga & gb & PB' & [Hr] & Hv & HPB' & Hb & Ha & Hg).
        destruct (pairW_tm_inv _ _ _ _ _ _ _ _ _ (subject_reduction_raw _ _ _ _ Hr Ht)) as [Hta Htb].
        destruct (H0 a Hta) as [PB HPB].
        exists g', A', B', a, b, va, vb, tr, ga, gb, PB. repeat split; auto.
        * apply (H2 a PB Hta HPB PB' (Hfam' a PB' Hta HPB') _ _ _ Htb), Hb.
        * intros Hp. apply (IHCInterpExt PA' HA' a va ga Hta), Ha, Hp.
    - apply cinterp_list_inv in HQ as (PA' & HA' & HQ).
      rewrite HQ. split; eapply listc_mono; try eassumption; intros h w g' Hh.
      + apply (IHCInterpExt PA' HA' h w g' Hh).
      + apply (IHCInterpExt PA' HA' h w g' Hh).
    - now rewrite (cinterp_prop_inv _ HQ).
    - now rewrite (cinterp_prf_inv _ _ HQ).
  Qed.

  (** *** Invariance under type conversion *)
  Lemma cinterp_conv A P : I A P -> forall B, [Δ |-[de] A ≅ B] -> I B P.
  Proof.
    induction 1; intros C HC.
    - apply red_compl_univ_l, redty_red in HC. eapply cinterp_reds; [eassumption|].
      now constructor.
    - apply red_compl_nat_l, redty_red in HC. eapply cinterp_reds; [eassumption|].
      now constructor.
    - apply red_compl_empty_l, redty_red in HC. eapply cinterp_reds; [eassumption|].
      now constructor.
    - match goal with Hw : whne _ |- _ => rename Hw into w end.
      destruct (red_ty_complete_l _ _ _ (NeType w) HC) as [C' [HrC HC']].
      assert (Hc : [Δ |-[de] A ≅ C']) by (etransitivity; [eassumption|now eapply RedConvTyC]).
      pose proof (ty_conv_inj _ _ _ (NeType w) HC' Hc) as Hv.
      destruct HC'; cbn in Hv; try easy.
      eapply cinterp_reds; [eapply redty_red; eassumption|]. now constructor.
    - apply red_compl_prod_l in HC as (A' & B' & [HrC HA' HB']).
      eapply cinterp_reds; [eapply redty_red; eassumption|].
      eapply CI_iff.
      + eapply CI_pi.
        * eapply IHCInterpExt. now symmetry.
        * intros a Ha. apply H0. eapply wfTermConv; eassumption.
        * intros a PB Ha HPB. eapply H2; [eapply wfTermConv; eassumption|eassumption|].
          eapply ty_conv_subst1; [now eapply TermRefl|eassumption].
      + intros t v g. unfold PiC. split; intros Hr a w ga PB Ha HPB Hw; apply Hr; try assumption.
        * eapply wfTermConv; [eassumption|now eapply TypeSym].
        * eapply wfTermConv; eassumption.
    - apply red_compl_sig_l in HC as (A' & B' & [HrC HA' HB']).
      eapply cinterp_reds; [eapply redty_red; eassumption|].
      eapply CI_sig.
      + now eapply IHCInterpExt.
      + intros a Ha. apply H0. eapply wfTermConv; [eassumption|now eapply TypeSym].
      + intros a PB Ha HPB.
        assert (Ha' : [Δ |-[de] a : A]) by (eapply wfTermConv; [eassumption|now eapply TypeSym]).
        eapply H2; [exact Ha'|eassumption|].
        eapply ty_conv_subst1; [now eapply TermRefl|eassumption].
    - apply red_compl_id_l in HC as (A' & x' & y' & [HrC _ _ _]).
      eapply cinterp_reds; [eapply redty_red; eassumption|]. now constructor.
    - apply IHCInterpExt. etransitivity; [|eassumption]. symmetry.
      eapply ty_conv_red; [boundary|]. now apply redalg_one_step.
    - eapply CI_iff; eauto.
    - apply red_compl_sigW_l in HC as (A' & B' & [HrC HA' HB']).
      eapply cinterp_reds; [eapply redty_red; eassumption|].
      eapply CI_sigW.
      + now eapply IHCInterpExt.
      + intros a Ha. apply H0. eapply wfTermConv; [eassumption|now eapply TypeSym].
      + intros a PB Ha HPB.
        assert (Ha' : [Δ |-[de] a : A]) by (eapply wfTermConv; [eassumption|now eapply TypeSym]).
        eapply H2; [exact Ha'|eassumption|].
        eapply ty_conv_subst1; [now eapply TermRefl|eassumption].
    - apply red_compl_list_l in HC as (A' & [HrC HA']).
      eapply cinterp_reds; [eapply redty_red; eassumption|].
      constructor. now eapply IHCInterpExt.
    - apply red_compl_prop_l, redty_red in HC. eapply cinterp_reds; [eassumption|].
      now constructor.
    - apply red_compl_prf_l in HC as (P' & HrC & _).
      eapply cinterp_reds; [eapply redty_red; eassumption|]. now constructor.
  Qed.

  Corollary cinterp_conv_det A B P Q : I A P -> I B Q -> [Δ |-[de] A ≅ B] ->
    forall t v g, [Δ |-[de] t : A] -> (P t v g <-> Q t v g).
  Proof.
    intros HA HB HAB t v g Ht. eapply (cinterp_det _ _ HA); [|exact Ht].
    eapply cinterp_conv; [exact HB|now eapply TypeSym].
  Qed.

  (** *** Expansion of the target, paying for the trace *)
  Lemma crel_back A P : I A P ->
    forall t v v' tr g' g, [Δ |-[de] t : A] -> csteps ρ v v' tr -> P t v' g' ->
      sub g (vadd (embt tr) g') -> P t v g.
  Proof.
    induction 1; intros t v v' tr g' g Ht Hr Hv Hg; auto.
    - eapply natc_back; eassumption.
    - intros a w ga PB Ha HPB Hw.
      eapply (H2 a PB Ha HPB _ _ _ _ (vadd g' (vmul (decode p) ga))); [eapply wfTermApp; eassumption|apply csteps_app, Hr|apply Hv; eassumption|].
      intros l. unfold vadd, vmul. rewrite <- (add_assoc R).
      apply (ub_add_r R CL), Hg.
    - assert (Hfst : [Δ |-[de] tFst p t : A]) by (econstructor; eassumption).
      assert (Hsnd : [Δ |-[de] tSnd p t : B[(tFst p t)..]]) by (econstructor; eassumption).
      destruct Hv as (PB & HPB & Hb & Ha). exists PB. repeat split; auto.
      + eapply (H2 _ PB Hfst HPB); [exact Hsnd|apply csteps_snd, Hr|exact Hb|exact Hg].
      + intros Hp Hle. eapply IHCInterpExt; [exact Hfst|apply csteps_fst, Hr|auto|exact Hg].
    - destruct Hv as [Hv1 (tr2 & Hv2 & Hv3)]. split; [exact Hv1|].
      exists (tr ++ tr2). split; [eapply csteps_trans; eassumption|].
      intros l. eapply (ub_trans R CL); [apply Hg|]. unfold vadd. rewrite embt_app.
      apply (ub_add_l R CL), Hv3.
    - eapply IHCInterpExt; [eapply typed_red_conv|..]; eassumption.
    - apply H0. eapply IHCInterpExt; [eassumption|eassumption| |eassumption]. apply H0, Hv.
    - destruct Hv as (g'' & A' & B' & a & b & va & vb & tr2 & ga & gb & PB & Hr' & Hv & HPB & Hb & Ha & Hg2).
      exists g'', A', B', a, b, va, vb, (tr ++ tr2), ga, gb, PB.
      split; [exact Hr'|]. split; [eapply csteps_trans; eassumption|].
      repeat split; auto. eapply sub_back; eassumption.
    - eapply listc_back; eassumption.
  Qed.

  Corollary crel_sub A P : I A P -> forall t v g' g, [Δ |-[de] t : A] -> P t v g' -> sub g g' -> P t v g.
  Proof.
    intros HA t v g' g Ht Hv Hg. eapply crel_back; [exact HA|exact Ht|apply cs_refl|exact Hv|].
    eapply (sub_trans R CL); [exact Hg|apply sub_vadd_nil].
  Qed.

  (** *** Expansion of the source *)
  Hypothesis IU_exp : forall A A', [A ⤳* A'] -> IU A' -> IU A.

  Lemma cinterp_exp A P : I A P ->
    forall t t' v g, [Δ |-[de] t : A] -> [t ⤳* t'] -> P t' v g -> P t v g.
  Proof.
    induction 1; intros t t' v g Ht Hr Hv.
    - eapply IU_exp; eassumption.
    - eapply natc_exp; eassumption.
    - exact Hv.
    - exact Hv.
    - intros a w ga PB Ha HPB Hw.
      eapply (H2 a PB Ha HPB _ (tApp p t' a)); [eapply wfTermApp; eassumption|now apply redalg_app|].
      apply Hv; assumption.
    - assert (Hfst : [Δ |-[de] tFst p t : A]) by (econstructor; eassumption).
      assert (Hsnd : [Δ |-[de] tSnd p t : B[(tFst p t)..]]) by (econstructor; eassumption).
      assert (Ht' : [Δ |-[de] t' : tSig p A B]) by (eapply subject_reduction_raw; eassumption).
      assert (Hfst' : [Δ |-[de] tFst p t' : A]) by (econstructor; eassumption).
      assert (Hsnd' : [Δ |-[de] tSnd p t' : B[(tFst p t')..]]) by (econstructor; eassumption).
      destruct Hv as (PB' & HPB' & Hb & Ha).
      destruct (H0 _ Hfst) as [PB HPB]. exists PB. repeat split; auto.
      + eapply (H2 _ PB Hfst HPB _ (tSnd p t')); [exact Hsnd|now apply redalg_snd|].
        assert (HB : [Δ,, A |-[de] B]) by (eapply sig_ty_inv; boundary).
        assert (Hconv : [Δ |-[de] B[(tFst p t')..] ≅ B[(tFst p t)..]]).
        { eapply ty_conv_subst1; [|now eapply TypeRefl].
          symmetry. eapply TermFstCong. now eapply tm_conv_red. }
        apply (cinterp_conv_det _ _ _ _ (H1 _ _ Hfst' HPB') (H1 _ _ Hfst HPB) Hconv _ _ _ Hsnd').
        exact Hb.
      + intros Hp Hle. eapply (IHCInterpExt _ (tFst p t')); [exact Hfst|now apply redalg_fst|auto].
    - destruct Hv as [(A' & x' & [Hr']) Hv]. split; [|exact Hv]. exists A', x'. constructor. etransitivity; eassumption.
    - eapply IHCInterpExt; [eapply typed_red_conv|..]; eassumption.
    - apply H0. eapply IHCInterpExt; [eassumption|eassumption|]. apply H0, Hv.
    - destruct Hv as (g'' & A' & B' & a & b & va & vb & tr & ga & gb & PB & [Hr'] & Hrest).
      exists g'', A', B', a, b, va, vb, tr, ga, gb, PB. split; [|exact Hrest].
      constructor. etransitivity; eassumption.
    - eapply listc_exp; eassumption.
    - exact Hv.
    - exact Hv.
  Qed.

  End Props.

  (** ** The two levels *)
  Lemma cinterp0_exp A A' : [A ⤳* A'] -> CIU1 A' -> CIU1 A.
  Proof. intros Hr [P HP]. exists P. eapply cinterp_reds; eassumption. Qed.

  Lemma cinterp_cumul A P : CInterp0 A P -> CInterp1 A P.
  Proof.
    induction 1; try discriminate; try (now constructor).
    all: first [solve [eapply CI_red; eauto] | solve [eapply CI_iff; eauto]].
  Qed.

End CRel.
