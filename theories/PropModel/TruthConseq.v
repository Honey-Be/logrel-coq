(** * Stage J7: the truth model, part 7: consequences

    From [truth_fundamental]:
    - [truth_consistent]: J is consistent, [Consistent ε] (no closed proof of [pFalse]), and
      [truth_empty]: [Empty] has no closed inhabitant.
    - [truth_canonicity]: a closed term of type ℕ evaluates to a numeral.
    - More generally, for a context with an instance in the model ([ModelCtx]) J is
      consistent, and for a context whose every instance has one ([TrueCtx], e.g. proof
      hypotheses of propositions true in the model) canonicity holds.
    - Propositions are interpreted as ¬¬-stable Rocq propositions, so excluded middle
      [pLEM] is true in the model ([truth_pLEM]): J with a hypothesis of [pLEM] is
      consistent and canonical ([lem_consistent], [lem_canonicity]).  Proofs never
      compute in J, so an axiom of [pLEM] cannot block evaluation.
    - The erasure and counting theorems of stage J6 assumed [Consistent ε] or the absence
      of [absurd]; the corollaries [*_J7] drop that premise. *)
From Stdlib Require Import Arith QArith ZArith.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.PropModel Require Import TruthModel TruthPER TruthSk TruthValid TruthRules TruthFund.
From LogRel.PropLogic Require Import Connectives.
From LogRel.Graded Require Import Modality Five IntExt IntRT Frac Usage Target Erasure ErasureFund
  Count CountFund CountInst CountRT.
Import DeclarativeTypingData.
Local Open Scope nat_scope.

Definition tmFund {Γ A t} (H : [Γ |- t : A]) : VTmEq Γ A t t := fst (snd (snd truth_fundamental)) Γ A t H.

Lemma good_dN : GoodEnv (fun _ => dN).
Proof. intros x; exact dN_DE. Qed.

Lemma ER_nil σ ξ : GoodEnv ξ -> ER ε σ ξ σ ξ.
Proof. intros h; exact (conj h (conj h Logic.I)). Qed.

(** ** Contexts with instances in the model *)

(** [Γ] has an instance in the model. *)
Definition ModelCtx (Γ : context) : Prop := exists σ ξ, ER Γ σ ξ σ ξ.

(** Every substitution for [Γ] has information making it an instance of [Γ]: for
    instance [Γ] consists of proof hypotheses of propositions true in the model. *)
Definition TrueCtx (Γ : context) : Prop := forall σ, exists ξ, ER Γ σ ξ σ ξ.

Lemma TrueCtx_ModelCtx Γ : TrueCtx Γ -> ModelCtx Γ.
Proof. intros h; destruct (h tRel) as [ξ H]; exists tRel, ξ; exact H. Qed.

Lemma TrueCtx_nil : TrueCtx ε.
Proof. intros σ; exists (fun _ => dN); exact (ER_nil σ _ good_dN). Qed.

Lemma TrueCtx_prf Γ P : TrueCtx Γ -> (forall σ ξ, ER Γ σ ξ σ ξ -> as_ kP (ev P σ ξ)) ->
  TrueCtx (Γ,, tPrf P).
Proof.
  intros hΓ hP σ; destruct (hΓ (↑ >> σ)) as [ξ HE]; exists (dN .: ξ).
  assert (H : ER (Γ,, tPrf P) (σ 0 .: (↑ >> σ)) (dN .: ξ) (σ 0 .: (↑ >> σ)) (dN .: ξ)).
  { apply ER_cons; [exact HE|exact dN_DE|exact dN_DE|reflexivity|reflexivity|].
    apply RD_Prf, hP, HE. }
  assert (hs : forall x, (σ 0 .: (↑ >> σ)) x = σ x) by (intros [|x]; reflexivity).
  assert (hg : GoodEnv (dN .: ξ)) by exact (proj1 (ER_good _ _ _ _ _ H)).
  exact (ER_ext _ _ _ _ _ _ _ _ _ hs (fun x => hg x) hs (fun x => hg x) H).
Qed.

(** ** Consistency and canonicity *)

Lemma NatR_sevaln t u : NatR t u -> exists k, sevaln t k.
Proof.
  induction 1 as [t u r _|t u t1 u1 r _ _ [k IH]].
  - destruct r as [r]; exists 0; now constructor.
  - destruct r as [r]; exists (S k); econstructor; eassumption.
Qed.

Theorem model_consistent Γ : ModelCtx Γ -> Consistent Γ.
Proof.
  intros (σ & ξ & HE) e He.
  exact (pFalse_false σ ξ (TmR_prf_truth _ _ _ _ _ _ _ _ (tmR (tmFund He)) HE)).
Qed.

Theorem model_empty Γ t : ModelCtx Γ -> [Γ |- t : tEmpty] -> False.
Proof. intros (σ & ξ & HE) H; exact (RD_Empty _ _ _ _ _ _ (tmR (tmFund H) _ _ _ _ HE)). Qed.

Theorem true_canonicity Γ t : TrueCtx Γ -> [Γ |- t : tNat] -> exists k, sevaln t k.
Proof.
  intros hΓ H; destruct (hΓ tRel) as [ξ HE].
  pose proof (proj1 (RD_Nat _ _ _ _ _ _) (tmR (tmFund H) _ _ _ _ HE)) as h.
  rewrite instId'_term in h; exact (NatR_sevaln _ _ h).
Qed.

Theorem truth_consistent : Consistent ε.
Proof. exact (model_consistent ε (TrueCtx_ModelCtx _ TrueCtx_nil)). Qed.

Theorem truth_empty t : [ε |- t : tEmpty] -> False.
Proof. exact (model_empty ε t (TrueCtx_ModelCtx _ TrueCtx_nil)). Qed.

Theorem truth_canonicity t : [ε |- t : tNat] -> exists k, sevaln t k.
Proof. exact (true_canonicity ε t TrueCtx_nil). Qed.

(** ** Truth of the connectives *)

Lemma DE_prop (C : Prop) : DE (existT Sem kP C) (existT Sem kP C).
Proof. apply DE_existT; cbn; tauto. Qed.

Lemma truth_rel0 a σ (C : Prop) ξ : as_ kP (ev (tRel 0) (a .: σ) (existT Sem kP C .: ξ)) = C.
Proof. change (as_ kP (existT Sem kP C) = C); apply as_self. Qed.

Lemma truth_wk1 P a d σ ξ : GoodEnv ξ -> (as_ kP (ev P⟨↑⟩ (a .: σ) (d .: ξ)) <-> as_ kP (ev P σ ξ)).
Proof. intros hg; exact (DE_as kP _ _ (ev_wk1 P a σ ξ d hg)). Qed.

Lemma truth_pall_prop B σ ξ :
  as_ kP (ev (tPall tProp B) σ ξ) <->
  forall a (C : Prop), Stable C -> as_ kP (ev B (a .: σ) (existT Sem kP C .: ξ)).
Proof.
  cbn [ev esk]; unfold dty; rewrite !as_self; unfold PallP, PropRel; split.
  - intros h a C hC; apply h; [cbn; tauto|tauto].
  - intros h a va _ (hs & _ & _); apply h, hs.
Qed.

Lemma truth_pimp P Q σ ξ : GoodEnv ξ ->
  as_ kP (ev (pImp P Q) σ ξ) <-> (as_ kP (ev P σ ξ) -> as_ kP (ev Q σ ξ)).
Proof.
  intros hg; unfold pImp; cbn [ev esk]; unfold dty; rewrite !as_self; unfold PallP, PrfRel; split.
  - intros h hp; exact (proj1 (truth_wk1 Q (tRel 0) (existT Sem kN tt) σ ξ hg) (h (tRel 0) tt Logic.I hp)).
  - intros h a va _ hp; exact (proj2 (truth_wk1 Q a (existT Sem kN va) σ ξ hg) (h hp)).
Qed.

Lemma truth_pnot P σ ξ : GoodEnv ξ -> as_ kP (ev (pNot P) σ ξ) <-> ~ as_ kP (ev P σ ξ).
Proof.
  intros hg; unfold pNot; split.
  - intros h hp; exact (pFalse_false σ ξ (proj1 (truth_pimp _ _ _ _ hg) h hp)).
  - intros h; apply (proj2 (truth_pimp _ _ _ _ hg)); intros hp; destruct (h hp).
Qed.

Lemma good_prop ξ (C : Prop) : GoodEnv ξ -> GoodEnv (existT Sem kP C .: ξ).
Proof. intros hg; exact (good_scons _ _ hg (DE_prop C)). Qed.

Lemma truth_por P Q σ ξ : GoodEnv ξ ->
  as_ kP (ev (pOr P Q) σ ξ) <->
  forall X : Prop, Stable X -> (as_ kP (ev P σ ξ) -> X) -> (as_ kP (ev Q σ ξ) -> X) -> X.
Proof.
  intros hg; unfold pOr; split.
  - intros h X hX hp hq.
    pose proof (good_prop ξ X hg) as hg1.
    pose proof (proj1 (truth_pall_prop _ _ _) h (tRel 0) X hX) as h1.
    assert (i1 : as_ kP (ev (pImp P⟨↑⟩ (tRel 0)) (tRel 0 .: σ) (existT Sem kP X .: ξ))).
    { apply (proj2 (truth_pimp _ _ _ _ hg1)); intros hp'; rewrite truth_rel0.
      exact (hp (proj1 (truth_wk1 _ _ _ _ _ hg) hp')). }
    assert (i2 : as_ kP (ev (pImp Q⟨↑⟩ (tRel 0)) (tRel 0 .: σ) (existT Sem kP X .: ξ))).
    { apply (proj2 (truth_pimp _ _ _ _ hg1)); intros hq'; rewrite truth_rel0.
      exact (hq (proj1 (truth_wk1 _ _ _ _ _ hg) hq')). }
    pose proof (proj1 (truth_pimp _ _ _ _ hg1) (proj1 (truth_pimp _ _ _ _ hg1) h1 i1) i2) as h4.
    rewrite truth_rel0 in h4; exact h4.
  - intros h; apply (proj2 (truth_pall_prop _ _ _)); intros a X hX.
    pose proof (good_prop ξ X hg) as hg1.
    apply (proj2 (truth_pimp _ _ _ _ hg1)); intros i1.
    apply (proj2 (truth_pimp _ _ _ _ hg1)); intros i2.
    rewrite truth_rel0; apply (h X hX).
    + intros hp; pose proof (proj1 (truth_pimp _ _ _ _ hg1) i1 (proj2 (truth_wk1 _ _ _ _ _ hg) hp)) as r.
      rewrite truth_rel0 in r; exact r.
    + intros hq; pose proof (proj1 (truth_pimp _ _ _ _ hg1) i2 (proj2 (truth_wk1 _ _ _ _ _ hg) hq)) as r.
      rewrite truth_rel0 in r; exact r.
Qed.

(** Excluded middle is true in the model: [X ∨ ¬X] is [¬¬(X ∨ ¬X)] for a stable [X]. *)
Lemma truth_pLEM σ ξ : GoodEnv ξ -> as_ kP (ev pLEM σ ξ).
Proof.
  intros hg; unfold pLEM; apply (proj2 (truth_pall_prop _ _ _)); intros a C hC.
  pose proof (good_prop ξ C hg) as hg1.
  apply (proj2 (truth_por _ _ _ _ hg1)); intros X hX f g.
  rewrite truth_rel0 in f.
  apply hX; intros nX; apply nX, g, (proj2 (truth_pnot _ _ _ hg1)).
  rewrite truth_rel0; intros c; exact (nX (f c)).
Qed.

Lemma TrueCtx_lem : TrueCtx (ε,, tPrf pLEM).
Proof.
  apply TrueCtx_prf; [exact TrueCtx_nil|].
  intros σ ξ HE; exact (truth_pLEM σ ξ (proj1 (ER_good _ _ _ _ _ HE))).
Qed.

(** J with excluded middle as a hypothesis is consistent and canonical. *)
Theorem lem_consistent : Consistent (ε,, tPrf pLEM).
Proof. exact (model_consistent _ (TrueCtx_ModelCtx _ TrueCtx_lem)). Qed.

Theorem lem_canonicity t : [ε,, tPrf pLEM |- t : tNat] -> exists k, sevaln t k.
Proof. exact (true_canonicity _ t TrueCtx_lem). Qed.

(** ** Erasure and counting without the consistency premise *)

Section Erasure.
  Variable R : Modality.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.

  Corollary erasure_sound_closed_J7 γ t :
    [ε |-[de] t : tNat] -> usage R decode prA γ t ->
    exists k, sevaln t k /\ tevaln (ext R decode t) k.
  Proof. exact (erasure_sound_closed R decode prA γ t (or_introl truth_consistent)). Qed.

  (** Open terms: a context with an instance in the model is consistent. *)
  Corollary erasure_sound_open_J7 Γ γ t : ModelCtx Γ ->
    [Γ |-[de] t : tNat] -> usage R decode prA γ t -> (forall x, inE R (γ x) = true) ->
    exists k, sevaln t k /\ tevaln (tsubst (fun _ => terased) (ext R decode t)) k.
  Proof. intros hΓ Ht Hu HE; exact (erasure_sound_open R decode prA Γ γ t Ht Hu HE (or_introl (model_consistent _ hΓ))). Qed.
End Erasure.

Section Counting.
  Variable R : Modality.
  Hypothesis CL : CountLaws R.
  Variable decode : grade -> M R.
  Variable prA : grade -> Prop.
  Hypothesis HPR : forall r, prA r -> inE R (decode r) = false -> PRgood (decode r).

  Corollary count_sound_J7 Γ γ t σ :
    [Γ |-[de] t : tNat] -> usage R decode prA γ t -> [ε |-[de]s σ : Γ] ->
    (forall x, exists δ, usage R decode prA δ (σ x)) ->
    exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext R decode (σ x)) (ext R decode t) k tr /\
      forall x, x < length Γ -> ub (γ x) (emb1 (cnt tr x)).
  Proof. exact (count_sound R CL decode prA HPR Γ γ t σ (or_introl truth_consistent)). Qed.

  Corollary count_sound_read_J7 (Q : M R -> nat -> Prop)
    (HQ : forall g c e, inE R e = true -> le R g (add R (emb1 c) e) -> Q g c) Γ γ t σ :
    [Γ |-[de] t : tNat] -> usage R decode prA γ t -> [ε |-[de]s σ : Γ] ->
    (forall x, exists δ, usage R decode prA δ (σ x)) ->
    exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext R decode (σ x)) (ext R decode t) k tr /\
      forall x, x < length Γ -> Q (γ x) (cnt tr x).
  Proof. exact (count_sound_read R CL decode prA HPR Q HQ Γ γ t σ (or_introl truth_consistent)). Qed.
End Counting.

Corollary count_sound_five_J7 decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage Five decode (fun _ => True) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage Five decode (fun _ => True) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext Five decode (σ x)) (ext Five decode t) k tr /\
    forall x, x < length Γ ->
      (inE Five (γ x) = true -> cnt tr x = 0) /\ (γ x = Five.I -> cnt tr x <= 1).
Proof. exact (FiveCount.count_sound_five decode Γ γ t σ (or_introl truth_consistent)). Qed.

Corollary count_sound_int_J7 decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage IntMod decode (fun _ => True) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage IntMod decode (fun _ => True) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext IntMod decode (σ x)) (ext IntMod decode t) k tr /\
    forall x, x < length Γ ->
      (inE IntMod (γ x) = true -> cnt tr x = 0) /\ (forall b, IntCount.hi_of (γ x) = Some b -> cnt tr x <= b).
Proof. exact (IntCount.count_sound_int decode Γ γ t σ (or_introl truth_consistent)). Qed.

Corollary count_sound_frac_J7 decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage FracMod decode (fun r => PRgood (decode r)) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage FracMod decode (fun r => PRgood (decode r)) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext FracMod decode (σ x)) (ext FracMod decode t) k tr /\
    forall x, (x < length Γ)%nat ->
      (inE FracMod (γ x) = true -> cnt tr x = 0%nat) /\
      (forall f, FracCount.frac_of (γ x) = Some f -> (inject_Z (Z.of_nat (cnt tr x)) <= f)%Q).
Proof. exact (FracCount.count_sound_frac decode Γ γ t σ (or_introl truth_consistent)). Qed.

Corollary count_sound_rt_J7 decode Γ γ t σ :
  [Γ |-[de] t : tNat] -> usage RT decode (fun r => le RT (decode r) (one RT)) γ t -> [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage RT decode (fun r => le RT (decode r) (one RT)) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext RT decode (σ x)) (ext RT decode t) k tr /\
    forall x, x < length Γ ->
      lo (Datatypes.fst (γ x)) <= cnt tr x /\ forall b, hi (Datatypes.fst (γ x)) = Some b -> cnt tr x <= b.
Proof. exact (count_sound_rt decode Γ γ t σ (or_introl truth_consistent)). Qed.

Print Assumptions truth_consistent.
Print Assumptions truth_canonicity.
Print Assumptions lem_consistent.
Print Assumptions lem_canonicity.
Print Assumptions erasure_sound_closed_J7.
Print Assumptions erasure_sound_open_J7.
Print Assumptions count_sound_J7.
Print Assumptions count_sound_read_J7.
Print Assumptions count_sound_five_J7.
Print Assumptions count_sound_int_J7.
Print Assumptions count_sound_frac_J7.
Print Assumptions count_sound_rt_J7.
