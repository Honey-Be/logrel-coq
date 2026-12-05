(** * LogRel.Graded.ErasureRel: the erasure relation (graded fork, stage R4).

    For a fixed context [Δ], [InterpExt hasU IU A P] says that the source type [A] (a type
    in [Δ]) relates source terms to target terms by [P].  It is an inductive relation
    (as in the earlier [DTT.v]), closed under weak-head reduction of the type and under
    logical equivalence.  Terms are open (in [Δ]); a neutral type relates everything,
    since no eliminator ever looks at a term of a neutral type.

    - [ℕ]: both sides evaluate to the same numeral ([RNat]).
    - [Π^p A B]: for every [a : A] (and a target [w] related to it when [p ∉ E]),
      [t ·^p a] is related to [v] applied to [w] (or to [terased] when [p ∈ E]).
    - [Σ^p A B]: the projections are related ([fst] only when [p ∉ E]).
    - [Σʷ^p A B] (stage R2): the source evaluates to a weak pair and the target to a
      target pair, with related components ([fst] only when [p ∉ E]).
    - [Id A x y]: the source evaluates to [refl]; the target is not looked at.
    - [U]: the source is a small type ([IU]); the target is not looked at.
    - [Empty]: nothing is related.
    - [List A] (stage I4): both sides evaluate to lists of the same length ([RList]):
      [nil] to [tlnil], and [cons h tl] to [tlcons vh vtl] with [h] related to [vh] at [A]
      and [tl] to [vtl] at [List A].
    - [Prop] and [Prf P] (stage J): everything is related; propositions and proofs are
      erased, and no eliminator looks at them ([absurd] is handled by the consistency of
      [Δ] in the fundamental lemma).

    Properties: determinism ([interp_det], on well-typed terms), invariance under type
    conversion ([interp_conv]), closure under expansion of the source ([interp_exp]) and
    of the target ([interp_texp]). *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties SubstConsequences
  TypeInjectivityConsequences NeutralConvProperties LogRelConsequences.
From LogRel.Graded Require Import Modality Target Erasure.

Import DeclarativeTypingData DeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel.

Section TypingHelpers.
  Lemma ty_subst1 Γ T t A : [Γ |-[de] t : T] -> [Γ,, T |-[de] A] -> [Γ |-[de] A[t..]].
  Proof. intros; now apply (fst (typing_subst1 Γ T)). Qed.

  Lemma tm_subst1 Γ T t A u : [Γ |-[de] t : T] -> [Γ,, T |-[de] u : A] -> [Γ |-[de] u[t..] : A[t..]].
  Proof. intros; now apply (fst (snd (typing_subst1 Γ T))). Qed.

  Lemma ty_conv_subst1 Γ T t t' A B :
    [Γ |-[de] t ≅ t' : T] -> [Γ,, T |-[de] A ≅ B] -> [Γ |-[de] A[t..] ≅ B[t'..]].
  Proof. intros; now apply (fst (snd (snd (typing_subst1 Γ T)))). Qed.

  Lemma ty_conv_red Γ A A' : [Γ |-[de] A] -> [A ⤳* A'] -> [Γ |-[de] A ≅ A'].
  Proof. intros; now eapply RedConvTyC, subject_reduction_type. Qed.

  Lemma tm_conv_red Γ t t' A : [Γ |-[de] t : A] -> [t ⤳* t'] -> [Γ |-[de] t ≅ t' : A].
  Proof. intros; now eapply RedConvTeC, subject_reduction. Qed.

  (** The head and tail of a [cons], at the list type it is checked against. *)
  Lemma cons_tm_inv Γ A' h tl A :
    [Γ |-[de] tCons A' h tl : tList A] -> [Γ |-[de] h : A] × [Γ |-[de] tl : tList A].
  Proof.
    intros (?&[-> ? Hh Htl]&Hconv)%termGen'.
    pose proof (list_ty_inj Hconv) as HA.
    split; eapply wfTermConv; tea.
  Qed.

  (** The components of a weak pair, at the type it is checked against. *)
  Lemma pairW_tm_inv Γ g p A' B' a b A B :
    [Γ |-[de] tPairW g A' B' a b : tSigW p A B] -> [Γ |-[de] a : A] × [Γ |-[de] b : B[a..]].
  Proof.
    intros (?&[-> ? ? Ha Hb]&Hconv)%termGen'.
    destruct (sigW_ty_inj _ _ _ _ _ Hconv) as [HA HB].
    split; [now eapply wfTermConv|].
    eapply wfTermConv; [exact Hb|].
    eapply ty_conv_subst1; [now eapply TermRefl|exact HB].
  Qed.
End TypingHelpers.

Section Rel.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable Δ : context.

  Local Notation arg := (arg R decode).
  Definition nE (p : grade) : Prop := inE R (decode p) = false.

  Definition Rel := term -> ttm -> Prop.

  Inductive RNat : Rel :=
  | rn_z t v : [t ⤳* tZero] -> treds v tzero -> RNat t v
  | rn_s t v t' v' : [t ⤳* tSucc t'] -> treds v (tsucc v') -> RNat t' v' -> RNat t v.

  Definition PiRel (p : grade) (A : term) (PA : Rel) (PF : term -> Rel -> Prop) : Rel :=
    fun t v => forall a w PB, [Δ |-[de] a : A] -> PF a PB -> (nE p -> PA a w) ->
      PB (tApp p t a) (tapp v (arg p w)).

  Definition SigRel (p : grade) (PA : Rel) (PF : term -> Rel -> Prop) : Rel :=
    fun t v => exists PB, PF (tFst p t) PB /\ PB (tSnd p t) (tsnd v) /\
      (nE p -> PA (tFst p t) (tfst v)).

  (** Weak Σ: the source evaluates to a weak pair, the target to a target pair; the
      second components are related, and the first ones when [p ∉ E]. *)
  Definition SigWRel (p : grade) (PA : Rel) (PF : term -> Rel -> Prop) : Rel :=
    fun t v => exists g' A' B' a b va vb PB,
      inhabited (RedClosureAlg t (tPairW g' A' B' a b)) /\ treds v (tprod va vb) /\
      PF a PB /\ PB b vb /\ (nE p -> PA a va).

  Definition IdRel : Rel := fun t v =>
    (exists A' x', inhabited (RedClosureAlg t (tRefl A' x'))) /\ treds v tzero.

  (** Lists: both sides evaluate to lists of the same length, elementwise related. *)
  Inductive RList (PA : Rel) : Rel :=
  | rl_nil t v A' : [t ⤳* tNil A'] -> treds v tlnil -> RList PA t v
  | rl_cons t v A' h tl vh vtl : [t ⤳* tCons A' h tl] -> treds v (tlcons vh vtl) ->
      PA h vh -> RList PA tl vtl -> RList PA t v.

  Inductive InterpExt (hasU : bool) (IU : term -> Prop) : term -> Rel -> Prop :=
  | I_univ : hasU = true -> InterpExt hasU IU U (fun A _ => IU A)
  | I_nat : InterpExt hasU IU tNat RNat
  | I_empty : InterpExt hasU IU tEmpty (fun _ _ => False)
  | I_ne A : whne A -> InterpExt hasU IU A (fun _ _ => True)
  | I_pi p A B PA (PF : term -> Rel -> Prop) :
      InterpExt hasU IU A PA ->
      (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) ->
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> InterpExt hasU IU B[a..] PB) ->
      InterpExt hasU IU (tProd p A B) (PiRel p A PA PF)
  | I_sig p A B PA (PF : term -> Rel -> Prop) :
      InterpExt hasU IU A PA ->
      (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) ->
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> InterpExt hasU IU B[a..] PB) ->
      InterpExt hasU IU (tSig p A B) (SigRel p PA PF)
  | I_id A x y : InterpExt hasU IU (tId A x y) IdRel
  | I_red A A' P : [A ⤳ A'] -> InterpExt hasU IU A' P -> InterpExt hasU IU A P
  | I_iff A P P' : InterpExt hasU IU A P -> (forall t v, P t v <-> P' t v) ->
      InterpExt hasU IU A P'
  | I_sigW p A B PA (PF : term -> Rel -> Prop) :
      InterpExt hasU IU A PA ->
      (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) ->
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> InterpExt hasU IU B[a..] PB) ->
      InterpExt hasU IU (tSigW p A B) (SigWRel p PA PF)
  | I_list A PA : InterpExt hasU IU A PA -> InterpExt hasU IU (tList A) (RList PA)
  | I_prop : InterpExt hasU IU tProp (fun _ _ => True)
  | I_prf P : InterpExt hasU IU (tPrf P) (fun _ _ => True).

  Definition Interp0 : term -> Rel -> Prop := InterpExt false (fun _ => False).
  Definition IU1 : term -> Prop := fun A => exists P, Interp0 A P.
  Definition Interp1 : term -> Rel -> Prop := InterpExt true IU1.

  Lemma rnat_exp t t' v : [t ⤳* t'] -> RNat t' v -> RNat t v.
  Proof.
    intros Hr H. destruct H as [t' v H1 H2|t' v t'' v' H1 H2 H3].
    - eapply rn_z; [etransitivity; eassumption|exact H2].
    - eapply rn_s; [etransitivity; eassumption|exact H2|exact H3].
  Qed.

  Lemma rnat_texp t v v' : treds v v' -> RNat t v' -> RNat t v.
  Proof.
    intros Hr H. destruct H as [t v' H1 H2|t v' t'' v'' H1 H2 H3].
    - eapply rn_z; [exact H1|eapply treds_trans; eassumption].
    - eapply rn_s; [exact H1|eapply treds_trans; eassumption|exact H3].
  Qed.

  Lemma rlist_exp PA t t' v : [t ⤳* t'] -> RList PA t' v -> RList PA t v.
  Proof.
    intros Hr H. destruct H.
    - eapply rl_nil; [etransitivity; eassumption|eassumption].
    - eapply rl_cons; [etransitivity; eassumption|eassumption..].
  Qed.

  Lemma rlist_texp PA t v v' : treds v v' -> RList PA t v' -> RList PA t v.
  Proof.
    intros Hr H. destruct H.
    - eapply rl_nil; [eassumption|eapply treds_trans; eassumption].
    - eapply rl_cons; [eassumption|eapply treds_trans; eassumption|eassumption..].
  Qed.

  (** [RList] is monotone in the element relation, on well-typed lists. *)
  Lemma rlist_mono A PA PA' :
    (forall h w, [Δ |-[de] h : A] -> PA h w -> PA' h w) ->
    forall t v, [Δ |-[de] t : tList A] -> RList PA t v -> RList PA' t v.
  Proof.
    intros Hmono t v Ht H. induction H.
    - eapply rl_nil; eassumption.
    - pose proof (subject_reduction_raw _ _ _ _ H Ht) as Hc.
      destruct (cons_tm_inv _ _ _ _ _ Hc) as [Hh Htl].
      eapply rl_cons; eauto.
  Qed.

  Section Props.
  Variable hasU : bool.
  Variable IU : term -> Prop.
  Local Notation I := (InterpExt hasU IU).

  Lemma interp_reds A A' P : [A ⤳* A'] -> I A' P -> I A P.
  Proof. induction 1; eauto using InterpExt. Qed.

  Ltac nored := solve [exfalso; eapply whnf_nored; [|eassumption]; now constructor].

  Lemma interp_fwd1 A A' P : I A P -> [A ⤳ A'] -> I A' P.
  Proof.
    induction 1; intros Hr; try nored.
    - revert Hr. match goal with Ho : [_ ⤳ _] |- _ => intros Hr; rewrite <- (ored_det Ho Hr) end.
      assumption.
    - eapply I_iff; eauto.
  Qed.

  Lemma interp_fwd A A' P : I A P -> [A ⤳* A'] -> I A' P.
  Proof. intros H Hr; induction Hr; eauto using interp_fwd1. Qed.

  (** *** Inversion on whnfs *)
  Lemma interp_univ_inv P : I U P -> hasU = true /\ forall t v, P t v <-> IU t.
  Proof.
    intros H. remember U as T eqn:E. induction H; try discriminate.
    - split; [assumption|tauto].
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - destruct (IHInterpExt E) as [? H1]. split; [assumption|]. intros. rewrite <- H0. apply H1.
  Qed.

  Lemma interp_nat_inv P : I tNat P -> forall t v, P t v <-> RNat t v.
  Proof.
    intros H. remember tNat as T eqn:E. induction H; try discriminate.
    - tauto.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHInterpExt.
  Qed.

  Lemma interp_empty_inv P : I tEmpty P -> forall t v, P t v <-> False.
  Proof.
    intros H. remember tEmpty as T eqn:E. induction H; try discriminate.
    - tauto.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHInterpExt.
  Qed.

  Lemma interp_id_inv A x y P : I (tId A x y) P -> forall t v, P t v <-> IdRel t v.
  Proof.
    intros H. remember (tId A x y) as T eqn:E. induction H; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - tauto.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHInterpExt.
  Qed.

  Lemma interp_prop_inv P : I tProp P -> forall t v, P t v <-> True.
  Proof.
    intros H. remember tProp as T eqn:E. induction H; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHInterpExt.
    - tauto.
  Qed.

  Lemma interp_prf_inv Q P : I (tPrf Q) P -> forall t v, P t v <-> True.
  Proof.
    intros H. remember (tPrf Q) as T eqn:E. induction H; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - intros. rewrite <- H0. now apply IHInterpExt.
    - tauto.
  Qed.

  Lemma interp_ne_inv A P : whne A -> I A P -> forall t v, P t v <-> True.
  Proof.
    intros Hne H. induction H.
    all: try solve [inversion Hne].
    - tauto.
    - exfalso. eapply whnf_nored; [|eassumption]. now apply whnf_whne.
    - intros. rewrite <- H0. now apply IHInterpExt.
  Qed.

  Definition PiData p A B P :=
    exists PA PF, I A PA /\ (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) /\
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> I B[a..] PB) /\
      (forall t v, P t v <-> PiRel p A PA PF t v).

  Definition SigData p A B P :=
    exists PA PF, I A PA /\ (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) /\
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> I B[a..] PB) /\
      (forall t v, P t v <-> SigRel p PA PF t v).

  Definition SigWData p A B P :=
    exists PA PF, I A PA /\ (forall a, [Δ |-[de] a : A] -> exists PB, PF a PB) /\
      (forall a PB, [Δ |-[de] a : A] -> PF a PB -> I B[a..] PB) /\
      (forall t v, P t v <-> SigWRel p PA PF t v).

  Lemma interp_sigW_inv p A B P : I (tSigW p A B) P -> SigWData p A B P.
  Proof.
    intros H. remember (tSigW p A B) as T eqn:E. revert p A B E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - destruct (IHInterpExt _ _ _ E) as (PA & PF & H1 & H2 & H3 & H4).
      exists PA, PF. repeat split; auto; intros; [apply H4, H0|apply H0, H4]; auto.
    - injection E as -> -> ->. exists PA, PF. repeat split; auto.
  Qed.

  Lemma interp_list_inv A P : I (tList A) P ->
    exists PA, I A PA /\ (forall t v, P t v <-> RList PA t v).
  Proof.
    intros H. remember (tList A) as T eqn:E. revert A E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - subst. nored.
    - destruct (IHInterpExt _ E) as (PA & H1 & H2).
      exists PA. split; auto. intros. rewrite <- H0. apply H2.
    - injection E as ->. exists PA. split; auto. tauto.
  Qed.

  Lemma interp_pi_inv p A B P : I (tProd p A B) P -> PiData p A B P.
  Proof.
    intros H. remember (tProd p A B) as T eqn:E. revert p A B E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - injection E as -> -> ->. exists PA, PF. repeat split; auto.
    - subst. nored.
    - destruct (IHInterpExt _ _ _ E) as (PA & PF & H1 & H2 & H3 & H4).
      exists PA, PF. repeat split; auto; intros; [apply H4, H0|apply H0, H4]; auto.
  Qed.

  Lemma interp_sig_inv p A B P : I (tSig p A B) P -> SigData p A B P.
  Proof.
    intros H. remember (tSig p A B) as T eqn:E. revert p A B E.
    induction H; intros; try discriminate.
    - subst; match goal with Hw : whne _ |- _ => inversion Hw end.
    - injection E as -> -> ->. exists PA, PF. repeat split; auto.
    - subst. nored.
    - destruct (IHInterpExt _ _ _ E) as (PA & PF & H1 & H2 & H3 & H4).
      exists PA, PF. repeat split; auto; intros; [apply H4, H0|apply H0, H4]; auto.
  Qed.

  Lemma typed_red_conv t A A' : [Δ |-[de] t : A] -> [A ⤳ A'] -> [Δ |-[de] t : A'].
  Proof.
    intros Ht Hr. eapply wfTermConv; [eassumption|]. eapply ty_conv_red; [boundary|].
    now apply redalg_one_step.
  Qed.

  (** *** Determinism, on well-typed terms *)
  Lemma interp_det A P : I A P -> forall Q, I A Q ->
    forall t v, [Δ |-[de] t : A] -> (P t v <-> Q t v).
  Proof.
    induction 1; intros Q HQ t v Ht.
    - apply interp_univ_inv in HQ as [_ HQ]. now rewrite HQ.
    - now rewrite (interp_nat_inv _ HQ).
    - now rewrite (interp_empty_inv _ HQ).
    - match goal with Hw : whne _ |- _ => now rewrite (interp_ne_inv _ _ Hw HQ) end.
    - apply interp_pi_inv in HQ as (PA' & PF' & HA' & Htot' & Hfam' & HQ).
      rewrite HQ. unfold PiRel. split.
      + intros Hrel a w PB' Ha HPB' Hw.
        destruct (H0 a Ha) as [PB HPB].
        assert (Hty : [Δ |-[de] tApp p t a : B[a..]]) by (econstructor; eassumption).
        apply (H2 a PB Ha HPB PB' (Hfam' a PB' Ha HPB') _ _ Hty).
        apply Hrel; auto. intros Hp. apply (IHInterpExt PA' HA' a w Ha), Hw, Hp.
      + intros Hrel a w PB Ha HPB Hw.
        destruct (Htot' a Ha) as [PB' HPB'].
        assert (Hty : [Δ |-[de] tApp p t a : B[a..]]) by (econstructor; eassumption).
        apply (H2 a PB Ha HPB PB' (Hfam' a PB' Ha HPB') _ _ Hty).
        apply Hrel; auto. intros Hp. apply (IHInterpExt PA' HA' a w Ha), Hw, Hp.
    - apply interp_sig_inv in HQ as (PA' & PF' & HA' & Htot' & Hfam' & HQ).
      rewrite HQ. unfold SigRel.
      assert (Hfst : [Δ |-[de] tFst p t : A]) by (econstructor; eassumption).
      assert (Hsnd : [Δ |-[de] tSnd p t : B[(tFst p t)..]]) by (econstructor; eassumption).
      split.
      + intros (PB & HPB & Hb & Ha).
        destruct (Htot' _ Hfst) as [PB' HPB']. exists PB'. repeat split; auto.
        * apply (H2 _ PB Hfst HPB PB' (Hfam' _ _ Hfst HPB') _ _ Hsnd), Hb.
        * intros Hp. apply (IHInterpExt PA' HA' _ _ Hfst), Ha, Hp.
      + intros (PB' & HPB' & Hb & Ha).
        destruct (H0 _ Hfst) as [PB HPB]. exists PB. repeat split; auto.
        * apply (H2 _ PB Hfst HPB PB' (Hfam' _ _ Hfst HPB') _ _ Hsnd), Hb.
        * intros Hp. apply (IHInterpExt PA' HA' _ _ Hfst), Ha, Hp.
    - now rewrite (interp_id_inv _ _ _ _ HQ).
    - apply IHInterpExt; [now eapply interp_fwd1|]. eapply typed_red_conv; eassumption.
    - rewrite <- H0. now apply IHInterpExt.
    - apply interp_sigW_inv in HQ as (PA' & PF' & HA' & Htot' & Hfam' & HQ).
      rewrite HQ. unfold SigWRel. split.
      + intros (g' & A' & B' & a & b & va & vb & PB & [Hr] & Hv & HPB & Hb & Ha).
        destruct (pairW_tm_inv _ _ _ _ _ _ _ _ _ (subject_reduction_raw _ _ _ _ Hr Ht)) as [Hta Htb].
        destruct (Htot' a Hta) as [PB' HPB'].
        exists g', A', B', a, b, va, vb, PB'. repeat split; auto.
        * apply (H2 a PB Hta HPB PB' (Hfam' a PB' Hta HPB') _ _ Htb), Hb.
        * intros Hp. apply (IHInterpExt PA' HA' a va Hta), Ha, Hp.
      + intros (g' & A' & B' & a & b & va & vb & PB' & [Hr] & Hv & HPB' & Hb & Ha).
        destruct (pairW_tm_inv _ _ _ _ _ _ _ _ _ (subject_reduction_raw _ _ _ _ Hr Ht)) as [Hta Htb].
        destruct (H0 a Hta) as [PB HPB].
        exists g', A', B', a, b, va, vb, PB. repeat split; auto.
        * apply (H2 a PB Hta HPB PB' (Hfam' a PB' Hta HPB') _ _ Htb), Hb.
        * intros Hp. apply (IHInterpExt PA' HA' a va Hta), Ha, Hp.
    - apply interp_list_inv in HQ as (PA' & HA' & HQ).
      rewrite HQ. split; eapply rlist_mono; try eassumption; intros h w Hh.
      + apply (IHInterpExt PA' HA' h w Hh).
      + apply (IHInterpExt PA' HA' h w Hh).
    - now rewrite (interp_prop_inv _ HQ).
    - now rewrite (interp_prf_inv _ _ HQ).
  Qed.

  (** *** Invariance under type conversion *)
  Lemma interp_conv A P : I A P -> forall B, [Δ |-[de] A ≅ B] -> I B P.
  Proof.
    induction 1; intros C HC.
    - apply red_compl_univ_l, redty_red in HC. eapply interp_reds; [eassumption|].
      now constructor.
    - apply red_compl_nat_l, redty_red in HC. eapply interp_reds; [eassumption|].
      now constructor.
    - apply red_compl_empty_l, redty_red in HC. eapply interp_reds; [eassumption|].
      now constructor.
    - match goal with Hw : whne _ |- _ => rename Hw into w end.
      destruct (red_ty_complete_l _ _ _ (NeType w) HC) as [C' [HrC HC']].
      assert (Hc : [Δ |-[de] A ≅ C']) by (etransitivity; [eassumption|now eapply RedConvTyC]).
      pose proof (ty_conv_inj _ _ _ (NeType w) HC' Hc) as Hv.
      destruct HC'; cbn in Hv; try easy.
      eapply interp_reds; [eapply redty_red; eassumption|]. now constructor.
    - apply red_compl_prod_l in HC as (A' & B' & [HrC HA' HB']).
      eapply interp_reds; [eapply redty_red; eassumption|].
      eapply I_iff.
      + eapply I_pi.
        * eapply IHInterpExt. now symmetry.
        * intros a Ha. apply H0. eapply wfTermConv; eassumption.
        * intros a PB Ha HPB. eapply H2; [eapply wfTermConv; eassumption|eassumption|].
          eapply ty_conv_subst1; [now eapply TermRefl|eassumption].
      + intros t v. unfold PiRel. split; intros Hr a w PB Ha HPB Hw; apply Hr; try assumption.
        * eapply wfTermConv; [eassumption|now eapply TypeSym].
        * eapply wfTermConv; eassumption.
    - apply red_compl_sig_l in HC as (A' & B' & [HrC HA' HB']).
      eapply interp_reds; [eapply redty_red; eassumption|].
      eapply I_sig.
      + now eapply IHInterpExt.
      + intros a Ha. apply H0. eapply wfTermConv; [eassumption|now eapply TypeSym].
      + intros a PB Ha HPB.
        assert (Ha' : [Δ |-[de] a : A]) by (eapply wfTermConv; [eassumption|now eapply TypeSym]).
        eapply H2; [exact Ha'|eassumption|].
        eapply ty_conv_subst1; [now eapply TermRefl|eassumption].
    - apply red_compl_id_l in HC as (A' & x' & y' & [HrC _ _ _]).
      eapply interp_reds; [eapply redty_red; eassumption|]. now constructor.
    - apply IHInterpExt. etransitivity; [|eassumption]. symmetry.
      eapply ty_conv_red; [boundary|]. now apply redalg_one_step.
    - eapply I_iff; eauto.
    - apply red_compl_sigW_l in HC as (A' & B' & [HrC HA' HB']).
      eapply interp_reds; [eapply redty_red; eassumption|].
      eapply I_sigW.
      + now eapply IHInterpExt.
      + intros a Ha. apply H0. eapply wfTermConv; [eassumption|now eapply TypeSym].
      + intros a PB Ha HPB.
        assert (Ha' : [Δ |-[de] a : A]) by (eapply wfTermConv; [eassumption|now eapply TypeSym]).
        eapply H2; [exact Ha'|eassumption|].
        eapply ty_conv_subst1; [now eapply TermRefl|eassumption].
    - apply red_compl_list_l in HC as (A' & [HrC HA']).
      eapply interp_reds; [eapply redty_red; eassumption|].
      constructor. now eapply IHInterpExt.
    - apply red_compl_prop_l, redty_red in HC. eapply interp_reds; [eassumption|].
      now constructor.
    - apply red_compl_prf_l in HC as (P' & HrC & _).
      eapply interp_reds; [eapply redty_red; eassumption|]. now constructor.
  Qed.

  Corollary interp_conv_det A B P Q : I A P -> I B Q -> [Δ |-[de] A ≅ B] ->
    forall t v, [Δ |-[de] t : A] -> (P t v <-> Q t v).
  Proof.
    intros HA HB HAB t v Ht. eapply (interp_det _ _ HA); [|exact Ht].
    eapply interp_conv; [exact HB|now eapply TypeSym].
  Qed.

  (** *** Expansion of the target *)
  Lemma interp_texp A P : I A P ->
    forall t v v', [Δ |-[de] t : A] -> treds v v' -> P t v' -> P t v.
  Proof.
    induction 1; intros t v v' Ht Hr Hv; auto.
    - eapply rnat_texp; eassumption.
    - intros a w PB Ha HPB Hw.
      eapply (H2 a PB Ha HPB); [econstructor; eassumption|apply treds_app, Hr|].
      apply Hv; assumption.
    - assert (Hfst : [Δ |-[de] tFst p t : A]) by (econstructor; eassumption).
      assert (Hsnd : [Δ |-[de] tSnd p t : B[(tFst p t)..]]) by (econstructor; eassumption).
      destruct Hv as (PB & HPB & Hb & Ha). exists PB. repeat split; auto.
      + eapply (H2 _ PB Hfst HPB); [exact Hsnd|apply treds_snd, Hr|exact Hb].
      + intros Hp. eapply IHInterpExt; [exact Hfst|apply treds_fst, Hr|auto].
    - destruct Hv as [Hv1 Hv2]. split; [exact Hv1|eapply treds_trans; eassumption].
    - eapply IHInterpExt; [eapply typed_red_conv|..]; eassumption.
    - apply H0. eapply IHInterpExt; [eassumption|eassumption|]. apply H0, Hv.
    - destruct Hv as (g' & A' & B' & a & b & va & vb & PB & Hr' & Hv & Hrest).
      exists g', A', B', a, b, va, vb, PB. split; [exact Hr'|split; [|exact Hrest]].
      eapply treds_trans; eassumption.
    - eapply rlist_texp; eassumption.
  Qed.

  (** *** Expansion of the source *)
  Hypothesis IU_exp : forall A A', [A ⤳* A'] -> IU A' -> IU A.

  Lemma interp_exp A P : I A P ->
    forall t t' v, [Δ |-[de] t : A] -> [t ⤳* t'] -> P t' v -> P t v.
  Proof.
    induction 1; intros t t' v Ht Hr Hv.
    - eapply IU_exp; eassumption.
    - eapply rnat_exp; eassumption.
    - exact Hv.
    - exact Hv.
    - intros a w PB Ha HPB Hw.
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
        apply (interp_conv_det _ _ _ _ (H1 _ _ Hfst' HPB') (H1 _ _ Hfst HPB) Hconv _ _ Hsnd').
        exact Hb.
      + intros Hp. eapply (IHInterpExt _ (tFst p t')); [exact Hfst|now apply redalg_fst|auto].
    - destruct Hv as [(A' & x' & [Hr']) Hv]. split; [|exact Hv]. exists A', x'. constructor. etransitivity; eassumption.
    - eapply IHInterpExt; [eapply typed_red_conv|..]; eassumption.
    - apply H0. eapply IHInterpExt; [eassumption|eassumption|]. apply H0, Hv.
    - destruct Hv as (g' & A' & B' & a & b & va & vb & PB & [Hr'] & Hrest).
      exists g', A', B', a, b, va, vb, PB. split; [|exact Hrest].
      constructor. etransitivity; eassumption.
    - eapply rlist_exp; eassumption.
    - exact Hv.
    - exact Hv.
  Qed.

  End Props.

  (** ** The two levels *)
  Lemma interp0_exp A A' : [A ⤳* A'] -> IU1 A' -> IU1 A.
  Proof. intros Hr [P HP]. exists P. eapply interp_reds; eassumption. Qed.

  Lemma interp_cumul A P : Interp0 A P -> Interp1 A P.
  Proof.
    induction 1; try discriminate; try (now constructor).
    all: first [solve [eapply I_red; eauto] | solve [eapply I_iff; eauto]].
  Qed.

End Rel.
