(** * LogRel.Graded.ErasureTotal: every well-formed type has an erasure relation (stage R4).

    [interp1_total]: if [Δ ⊢ A] then [Interp1 A P] for some [P]; [interp0_total]: if
    [Δ ⊢ A : U] then [Interp0 A P] for some [P].  The proof is by induction on the
    reducibility of [A] (logrel-coq's logical relation), which exists by the fundamental
    lemma of that relation.  A typed argument of a Π or Σ domain is reducible (again by the
    fundamental lemma), which is what the family case of the induction needs. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.
From LogRel.Graded Require Import Modality Target Erasure ErasureRel.
From LogRel.TypingProperties Require Import NormalisationDefinition PropertiesDefinition
  DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties
  NormalisationConsequences LogRelConsequences.
From LogRel Require Import LogicalRelation Fundamental.
From LogRel.LogicalRelation Require Import Induction Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.

Import DeclarativeTypingData.

Section Total.
  Import WeakDeclarativeTypingProperties WeakDeclarativeTypingData.

  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable Δ : context.
  Variable wfΔ : [|-[de] Δ].

  Definition lvl_hasU (l : TypeLevel) : bool := match l with zero => false | one => true end.
  Definition lvl_IU (l : TypeLevel) : term -> Prop :=
    match l with zero => fun _ => False | one => IU1 R decode Δ end.

  Local Notation IL l := (InterpExt R decode Δ (lvl_hasU l) (lvl_IU l)).

  Lemma subst_wk_id_scons a t : t[a .: (@wk_id Δ) >> tRel] = t[a..].
  Proof.
    apply ext_term. intros [|x]; cbn; [reflexivity|].
    unfold funcomp. now rewrite wk_to_ren_id.
  Qed.

  (** A well-typed term of a reducible type is reducible. *)
  Lemma typed_reducible {l A B} (RA : [Δ ||-<l> A ≅ B]) a :
    [Δ |-[de] a : A] -> [Δ ||-<l> a ≅ a : A | RA].
  Proof.
    intros Ha. apply Fundamental in Ha as [VΓ VA Va].
    pose proof (redValidTm Va) as Ra.
    eapply irrLREqCum; [|exact Ra]. reflexivity.
  Qed.

  Lemma interp_total_lr l Γ A B (lr : [Γ ||-<l> A ≅ B]) :
    Γ = Δ -> exists P, IL l A P.
  Proof.
    indLR lr.
    - intros h ->. destruct h as [lvl lt redL redR].
      destruct l; [inversion lt|].
      exists (fun A _ => IU1 R decode Δ A).
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros neA ->. destruct neA as [tyL redL tyR redR eq].
      exists (fun _ _ => True).
      eapply interp_reds; [eapply redtywf_red; exact redL|].
      constructor. now eapply convneu_whne.
    - intros ΠA IHdom IHcod ->.
      destruct ΠA as [domL domR codL codR grd [redL domTy codTy] redR eqdom eq [shpRed posRed]].
      cbn in *.
      destruct (IHdom Δ wk_id wfΔ eq_refl) as [PA HA].
      rewrite wk_id_ren_on in HA.
      exists (PiRel R decode Δ grd domL PA (fun a PB => IL l codL[a..] PB)).
      eapply interp_reds; [eapply redtywf_red; exact redL|].
      eapply I_pi; [exact HA| |now intros].
      intros a Ha.
      assert (ha : [shpRed Δ wk_id wfΔ | Δ ||- a ≅ a : domL⟨@wk_id Δ⟩]).
      { eapply irrLREqCum; [|eapply (typed_reducible (shpRed Δ wk_id wfΔ))].
        - reflexivity.
        - now rewrite wk_id_ren_on. }
      destruct (IHcod Δ a a wk_id wfΔ ha eq_refl) as [PB HB].
      rewrite subst_wk_id_scons in HB. now exists PB.
    - intros NA ->. destruct NA as [redL redR]. exists RNat.
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros NA ->. destruct NA as [redL redR]. exists (fun _ _ => False).
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros ΣA IHdom IHcod ->.
      destruct ΣA as [domL domR codL codR grd [redL domTy codTy] redR eqdom eq [shpRed posRed]].
      cbn in *.
      destruct (IHdom Δ wk_id wfΔ eq_refl) as [PA HA].
      rewrite wk_id_ren_on in HA.
      exists (SigRel R decode grd PA (fun a PB => IL l codL[a..] PB)).
      eapply interp_reds; [eapply redtywf_red; exact redL|].
      eapply I_sig; [exact HA| |now intros].
      intros a Ha.
      assert (ha : [shpRed Δ wk_id wfΔ | Δ ||- a ≅ a : domL⟨@wk_id Δ⟩]).
      { eapply irrLREqCum; [|eapply (typed_reducible (shpRed Δ wk_id wfΔ))].
        - reflexivity.
        - now rewrite wk_id_ren_on. }
      destruct (IHcod Δ a a wk_id wfΔ ha eq_refl) as [PB HB].
      rewrite subst_wk_id_scons in HB. now exists PB.
    - intros IA _ ->. destruct IA as [tyL tyR lhsL lhsR rhsL rhsR redL].
      exists IdRel.
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros ΣA IHdom IHcod ->.
      destruct ΣA as [domL domR codL codR grd [redL domTy codTy] redR eqdom eq [shpRed posRed]].
      cbn in *.
      destruct (IHdom Δ wk_id wfΔ eq_refl) as [PA HA].
      rewrite wk_id_ren_on in HA.
      exists (SigWRel R decode grd PA (fun a PB => IL l codL[a..] PB)).
      eapply interp_reds; [eapply redtywf_red; exact redL|].
      eapply I_sigW; [exact HA| |now intros].
      intros a Ha.
      assert (ha : [shpRed Δ wk_id wfΔ | Δ ||- a ≅ a : domL⟨@wk_id Δ⟩]).
      { eapply irrLREqCum; [|eapply (typed_reducible (shpRed Δ wk_id wfΔ))].
        - reflexivity.
        - now rewrite wk_id_ren_on. }
      destruct (IHcod Δ a a wk_id wfΔ ha eq_refl) as [PB HB].
      rewrite subst_wk_id_scons in HB. now exists PB.
    - intros LA IHpar ->. destruct LA as [parL parR redL redR eq parRed parPER]. cbn in *.
      destruct (IHpar eq_refl) as [PA HA]. exists (RList PA).
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros PA ->. destruct PA as [redL redR]. exists (fun _ _ => True).
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros PA ->. destruct PA as [propL propR redL redR]. exists (fun _ _ => True).
      eapply interp_reds; [eapply redtywf_red; exact redL|]. now constructor.
  Qed.

  Theorem interp1_total A : [Δ |-[de] A] -> exists P, Interp1 R decode Δ A P.
  Proof.
    intros HA. apply Fundamental in HA as [VΓ VA].
    exact (interp_total_lr one Δ A A (redValidTy VA) eq_refl).
  Qed.

  Theorem interp0_total A : [Δ |-[de] A : U] -> exists P, Interp0 R decode Δ A P.
  Proof.
    intros HA. apply Fundamental in HA as [VΓ VU VA].
    pose proof (redValidTm VA) as RA.
    exact (interp_total_lr zero Δ A A (UnivEq' _ RA) eq_refl).
  Qed.

End Total.
