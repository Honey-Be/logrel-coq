(** * LogRel.Graded.UsageSR: subject reduction for usage (graded fork, stage R3).

    [usage_sr]: if [Γ ⊢ t : A], [γ ▸ t] and [t ⤳* u], then [γ ▸ u].

    Typing is needed only to know that the grade of an application (resp. a first
    projection) is the grade of the λ (resp. pair) it meets; untyped reduction does
    not look at grades.  The other cases use the modality laws: [nr_base] and
    [nr_step] for the two ι rules of [natrec], and "constants have usage 0" for the
    zero case and for [J] on [refl].  The β rule of [prodrec] (stage R2) needs only the
    semiring laws: [r·(p·γa + γb) + δ = (δ + (r·p)·γa) + r·γb]. *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import DeclarativeProperties SubstConsequences
  TypeInjectivityConsequences NeutralConvProperties LogRelConsequences.
From LogRel.Graded Require Import Modality Usage.

Import DeclarativeTypingData DeclarativeTypingProperties.
#[local] Existing Instances TypingSubstLogRel RedCompleteLogRel TypeConstructorsInjLogRel.

Section UsageSR.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.

  Local Notation usage := (usage R decode prA).

  Lemma vle_le g d x : vle g d -> Modality.le R (g x) (d x).
  Proof. intros H; apply H. Qed.

  Lemma add_swap a b c : add R a (add R b c) = add R b (add R a c).
  Proof. now rewrite <- add_assoc, (add_comm R a b), add_assoc. Qed.

  Lemma add_perm5 a b c d e :
    add R (add R a (add R b c)) (add R d e) = add R (add R (add R d a) b) (add R c e).
  Proof.
    rewrite !add_assoc.
    rewrite (add_swap c d e), (add_swap b d), (add_swap a d).
    reflexivity.
  Qed.

  Theorem usage_sr_one Γ A t u γ :
    [Γ |-[de] t : A] -> usage γ t -> [t ⤳ u] -> usage γ u.
  Proof.
    intros Hty Hu Hred.
    induction Hred in Γ, A, γ, Hty, Hu |- *.
    - (* β *)
      apply termGen' in Hty as (?&(?&?&[-> Hf Ha])&_).
      pose proof (lam_ty_grade _ _ _ _ _ Hf) as ->.
      apply gen_app in Hu as (g & d & Hle & Hg & Hd).
      apply gen_lam in Hg as (g' & Hle' & Hb).
      eapply u_sub; [eapply usage_subst1; [exact Hb|exact Hd]|].
      intros x. eapply le_trans; [apply Hle|].
      unfold vadd, vmul. apply add_mono; [apply Hle'|apply le_refl].
    - (* app, head *)
      apply termGen' in Hty as (?&(?&?&[-> Hf Ha])&_).
      apply gen_app in Hu as (g & d & Hle & Hg & Hd).
      eapply u_sub; [eapply u_app; [eapply IHHred; [exact Hf|exact Hg]|exact Hd]|exact Hle].
    - (* natrec, scrutinee *)
      apply termGen' in Hty as (?&[-> ? ? ? Hn]&_).
      apply gen_natelim in Hu as (g & d & e & Hle & Hz & Hs & He).
      eapply u_sub; [eapply u_natelim; [exact Hz|exact Hs|eapply IHHred; [exact Hn|exact He]]|exact Hle].
    - (* natrec, zero *)
      apply gen_natelim in Hu as (g & d & e & Hle & Hz & Hs & He).
      apply gen_zero in He.
      eapply u_sub; [exact Hz|].
      intros x. eapply le_trans; [apply Hle|]. unfold vnr.
      unfold Modality.le. apply nr_base. apply He.
    - (* natrec, successor *)
      apply gen_natelim in Hu as (g & d & e & Hle & Hz & Hs & He).
      apply gen_succ in He.
      eapply u_sub; [eapply u_app; [eapply u_app; [exact Hs|exact He]|eapply u_natelim; [exact Hz|exact Hs|exact He]]|].
      intros x. eapply le_trans; [apply Hle|]. unfold vnr, vadd, vmul.
      unfold Modality.le. apply nr_step.
    - (* emptyrec *)
      apply termGen' in Hty as (?&[-> ? He]&_).
      apply gen_emptyelim in Hu.
      apply u_emptyelim. eapply IHHred; [exact He|exact Hu].
    - (* fst, argument *)
      apply termGen' in Hty as (?&(?&?&[-> Hp])&_).
      apply gen_fst in Hu as [Hg Hu].
      apply u_fst; [exact Hg|]. eapply IHHred; [exact Hp|exact Hu].
    - (* fst of a pair *)
      apply termGen' in Hty as (?&(?&?&[-> Hp])&_).
      pose proof (pair_ty_grade _ _ _ _ _ _ _ Hp) as ->.
      apply gen_fst in Hu as [Hg Hu].
      apply gen_pair in Hu as (g & d & Hle & Ha & Hb).
      eapply u_sub; [exact Ha|].
      intros x. eapply le_trans; [apply Hle|]. unfold vmeet, vmul.
      eapply le_trans; [apply meet_le_l|].
      eapply le_trans; [apply mul_mono_r, Hg|]. rewrite mul_1_l. apply le_refl.
    - (* snd, argument *)
      apply termGen' in Hty as (?&(?&?&[-> Hp])&_).
      apply gen_snd in Hu.
      apply u_snd. eapply IHHred; [exact Hp|exact Hu].
    - (* snd of a pair *)
      apply gen_snd in Hu.
      apply gen_pair in Hu as (g & d & Hle & Ha & Hb).
      eapply u_sub; [exact Hb|].
      intros x. eapply le_trans; [apply Hle|]. apply meet_le_r.
    - (* J on refl *)
      apply gen_idelim in Hu as (g & d & Hle & Hr & He).
      apply gen_refl in He.
      eapply u_sub; [exact Hr|].
      intros w. eapply le_trans; [apply Hle|]. unfold vadd.
      eapply le_trans; [apply add_mono; [apply He|apply le_refl]|].
      unfold vzero. rewrite add_0_l. apply le_refl.
    - (* J, scrutinee *)
      apply termGen' in Hty as (?&[-> ? ? ? ? ? He]&_).
      apply gen_idelim in Hu as (g & d & Hle & Hr & Hd).
      eapply u_sub; [eapply u_idelim; [exact Hr|eapply IHHred; [exact He|exact Hd]]|exact Hle].
    - (* prodrec, scrutinee *)
      apply termGen' in Hty as (?&(?&?&[-> ? ? ? Hn ?])&_).
      apply gen_prodrec in Hu as (g & d & Hle & Hpr & Hr & Hg & Hd).
      eapply u_sub; [eapply u_prodrec; [exact Hpr|exact Hr|eapply IHHred; [exact Hn|exact Hg]|exact Hd]|exact Hle].
    - (* prodrec of a weak pair *)
      apply termGen' in Hty as (?&(?&?&[-> ? ? ? Hp ?])&_).
      pose proof (pairW_ty_grade _ _ _ _ _ _ _ Hp) as ->.
      apply gen_prodrec in Hu as (g & d & Hle & Hpr & Hr & Hg & Hd).
      apply gen_pairW in Hg as (ga & gb & Hle' & Ha & Hb).
      eapply u_sub; [eapply usage_subst2; [exact Hd|exact Ha|exact Hb]|].
      intros x. eapply le_trans; [apply Hle|]. unfold vadd, vmul.
      eapply le_trans; [apply add_mono; [apply mul_mono_l, Hle'|apply le_refl]|].
      unfold vadd, vmul.
      match goal with |- Modality.le _ ?a ?b => assert (a = b) as ->; [|apply le_refl] end.
      rewrite mul_add_l, mul_assoc, (add_comm _ (d x)), !add_assoc.
      now rewrite (add_comm _ (mul _ _ (gb x)) (d x)).
    - (* listrec, scrutinee *)
      apply termGen' in Hty as (?&[-> ? ? ? ? Hl]&_).
      apply gen_listelim in Hu as (g & d & e & c & xx & Hle & Hx & Hc & Hn & Hh & He).
      eapply u_sub; [eapply u_listelim; [exact Hn|exact Hh|eapply IHHred; [exact Hl|exact He]|exact Hx|exact Hc]|exact Hle].
    - (* listrec, nil: [χ ≤ γ_nil] *)
      apply gen_listelim in Hu as (g & d & e & c & xx & Hle & _ & [Hc1 _] & Hn & _ & He).
      apply gen_nil in He.
      eapply u_sub; [exact Hn|].
      intros y. eapply le_trans; [apply Hle|]. unfold vadd, vmul.
      eapply le_trans; [apply add_mono; [apply mul_mono_l, He|apply Hc1]|].
      unfold vzero. rewrite mul_0_r, add_0_l. apply le_refl.
    - (* listrec, cons: [x ≤ p], [x ≤ q + r·x] and [χ ≤ γ_cons + r·χ] *)
      apply gen_listelim in Hu as (g & d & e & c & xx & Hle & [Hx1 [Hxp Hxq]] & [Hc1 Hc2] & Hn & Hh & He).
      apply gen_cons in He as (eh & et & Hle' & Hhd & Htl).
      eapply u_sub.
      1: eapply u_app; [eapply u_app; [eapply u_app; [exact Hh|exact Hhd]|exact Htl]|].
      1: eapply u_listelim with (c := c) (x := xx); [exact Hn|exact Hh|exact Htl|split; [exact Hx1|split; assumption]|split; assumption].
      intros y. eapply le_trans; [apply Hle|]. unfold vadd, vmul.
      eapply le_trans; [apply add_mono; [apply mul_mono_l, Hle'|apply Hc2]|].
      unfold vadd, vmul. rewrite mul_add_l.
      eapply le_trans.
      1: apply add_mono; [apply add_mono; [apply mul_mono_r, Hxp|apply mul_mono_r, Hxq]|apply le_refl].
      rewrite (mul_add_r R (et y)), (mul_add_l R (decode gr)), !(mul_assoc R (decode gr) xx (et y)).
      rewrite add_perm5. apply le_refl.
  Qed.

  Theorem usage_sr Γ A t u γ :
    [Γ |-[de] t : A] -> usage γ t -> [t ⤳* u] -> usage γ u.
  Proof.
    intros Hty Hu Hred.
    induction Hred in A, Hty, Hu |- *; [exact Hu|].
    eapply IHHred.
    - eapply subject_reduction_one in Hty; [|eassumption]. boundary.
    - eapply usage_sr_one; eassumption.
  Qed.

End UsageSR.
