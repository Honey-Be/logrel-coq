(** * LogRel.Graded.CountTotal: every well-formed type has a counting relation (stage R5).

    The proof of [ErasureTotal.v], for the relation of [CountRel.v]:
    [cinterp1_total]: if [Δ ⊢ A] then [CInterp1 A P] for some [P]; [cinterp0_total]: if
    [Δ ⊢ A : U] then [CInterp0 A P] for some [P].  The proof is by induction on the
    reducibility of [A] (logrel-coq's logical relation), which exists by the fundamental
    lemma of that relation.  A typed argument of a Π or Σ domain is reducible (again by the
    fundamental lemma), which is what the family case of the induction needs. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping.
From LogRel.Graded Require Import Modality Target Erasure ErasureRel ErasureTotal Count CountRel.
From LogRel.TypingProperties Require Import NormalisationDefinition PropertiesDefinition
  DeclarativeProperties SubstConsequences TypeInjectivityConsequences NeutralConvProperties
  NormalisationConsequences LogRelConsequences.
From LogRel Require Import LogicalRelation Fundamental.
From LogRel.LogicalRelation Require Import Induction Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.

Import DeclarativeTypingData.

Section CTotal.
  Import WeakDeclarativeTypingProperties WeakDeclarativeTypingData.

  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable Δ : context.
  Variable ρ : nat -> ttm.
  Variable wfΔ : [|-[de] Δ].

  Definition clvl_IU (l : TypeLevel) : term -> Prop :=
    match l with zero => fun _ => False | one => CIU1 R decode Δ ρ end.

  Local Notation IL l := (CInterpExt R decode Δ ρ (lvl_hasU l) (clvl_IU l)).

  Lemma cinterp_total_lr l Γ A B (lr : [Γ ||-<l> A ≅ B]) :
    Γ = Δ -> exists P, IL l A P.
  Proof.
    indLR lr.
    - intros h ->. destruct h as [lvl lt redL redR].
      destruct l; [inversion lt|].
      exists (fun A _ _ => CIU1 R decode Δ ρ A).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros neA ->. destruct neA as [tyL redL tyR redR eq].
      exists (fun _ _ _ => True).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|].
      constructor. now eapply convneu_whne.
    - intros ΠA IHdom IHcod ->.
      destruct ΠA as [domL domR codL codR grd [redL domTy codTy] redR eqdom eq [shpRed posRed]].
      cbn in *.
      destruct (IHdom Δ wk_id wfΔ eq_refl) as [PA HA].
      rewrite wk_id_ren_on in HA.
      exists (PiC R decode Δ grd domL PA (fun a PB => IL l codL[a..] PB)).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|].
      eapply CI_pi; [exact HA| |now intros].
      intros a Ha.
      assert (ha : [shpRed Δ wk_id wfΔ | Δ ||- a ≅ a : domL⟨@wk_id Δ⟩]).
      { eapply irrLREqCum; [|eapply (typed_reducible Δ (shpRed Δ wk_id wfΔ))].
        - reflexivity.
        - now rewrite wk_id_ren_on. }
      destruct (IHcod Δ a a wk_id wfΔ ha eq_refl) as [PB HB].
      rewrite (subst_wk_id_scons R decode) in HB. now exists PB.
    - intros NA ->. destruct NA as [redL redR]. exists (NatC R ρ).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros NA ->. destruct NA as [redL redR]. exists (fun _ _ _ => False).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros ΣA IHdom IHcod ->.
      destruct ΣA as [domL domR codL codR grd [redL domTy codTy] redR eqdom eq [shpRed posRed]].
      cbn in *.
      destruct (IHdom Δ wk_id wfΔ eq_refl) as [PA HA].
      rewrite wk_id_ren_on in HA.
      exists (SigC R decode grd PA (fun a PB => IL l codL[a..] PB)).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|].
      eapply CI_sig; [exact HA| |now intros].
      intros a Ha.
      assert (ha : [shpRed Δ wk_id wfΔ | Δ ||- a ≅ a : domL⟨@wk_id Δ⟩]).
      { eapply irrLREqCum; [|eapply (typed_reducible Δ (shpRed Δ wk_id wfΔ))].
        - reflexivity.
        - now rewrite wk_id_ren_on. }
      destruct (IHcod Δ a a wk_id wfΔ ha eq_refl) as [PB HB].
      rewrite (subst_wk_id_scons R decode) in HB. now exists PB.
    - intros IA _ ->. destruct IA as [tyL tyR lhsL lhsR rhsL rhsR redL].
      exists (IdC R ρ).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros ΣA IHdom IHcod ->.
      destruct ΣA as [domL domR codL codR grd [redL domTy codTy] redR eqdom eq [shpRed posRed]].
      cbn in *.
      destruct (IHdom Δ wk_id wfΔ eq_refl) as [PA HA].
      rewrite wk_id_ren_on in HA.
      exists (SigWC R decode ρ grd PA (fun a PB => IL l codL[a..] PB)).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|].
      eapply CI_sigW; [exact HA| |now intros].
      intros a Ha.
      assert (ha : [shpRed Δ wk_id wfΔ | Δ ||- a ≅ a : domL⟨@wk_id Δ⟩]).
      { eapply irrLREqCum; [|eapply (typed_reducible Δ (shpRed Δ wk_id wfΔ))].
        - reflexivity.
        - now rewrite wk_id_ren_on. }
      destruct (IHcod Δ a a wk_id wfΔ ha eq_refl) as [PB HB].
      rewrite (subst_wk_id_scons R decode) in HB. now exists PB.
    - intros LA IHpar ->. destruct LA as [parL parR redL redR eq parRed parPER]. cbn in *.
      destruct (IHpar eq_refl) as [PA HA]. exists (ListC R ρ PA).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros PA ->. destruct PA as [redL redR]. exists (fun _ _ _ => True).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
    - intros PA ->. destruct PA as [propL propR redL redR]. exists (fun _ _ _ => True).
      eapply cinterp_reds; [eapply redtywf_red; exact redL|]. now constructor.
  Qed.

  Theorem cinterp1_total A : [Δ |-[de] A] -> exists P, CInterp1 R decode Δ ρ A P.
  Proof.
    intros HA. apply Fundamental in HA as [VΓ VA].
    exact (cinterp_total_lr one Δ A A (redValidTy VA) eq_refl).
  Qed.

  Theorem cinterp0_total A : [Δ |-[de] A : U] -> exists P, CInterp0 R decode Δ ρ A P.
  Proof.
    intros HA. apply Fundamental in HA as [VΓ VU VA].
    pose proof (redValidTm VA) as RA.
    exact (cinterp_total_lr zero Δ A A (UnivEq' _ RA) eq_refl).
  Qed.

End CTotal.
