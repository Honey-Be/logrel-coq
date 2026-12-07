(** * LogRel.Graded.RhoCount: quantitative soundness for the interval grades (stage O0)

    [count_sound_rho]: the instance of [CountInst.count_sound_read] for the modality
    [RhoMod.Rho_mod] and its reading [RhoMod.read]: the runtime count of every variable
    lies in the interval of its grade, both ends, and a variable of grade [0] or [ε] is
    never forced ([read_names]).  As for [IntRT.v] ([CountRT.count_sound_rt]) every
    [prodrec r] needs [r ≤ 1] (which gives [PRgood r]).  The decoding of grade codes is
    any [decode]; [count_sound_rho_codes] is the instance at the code table [rdecode]. *)
From Stdlib Require Import Bool List Arith Lia.
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.Graded Require Import Modality IntRT Usage Target Erasure ErasureFund Count CountFund
  CountInst RhoMod.
Import DeclarativeTypingData.

Theorem count_sound_rho decode Γ γ t σ :
  Consistent ε \/ (absurd_free t /\ forall x, x < length Γ -> absurd_free (σ x)) ->
  [Γ |-[de] t : tNat] -> usage Rho_mod decode (fun r => le Rho_mod (decode r) rone) γ t ->
  [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage Rho_mod decode (fun r => le Rho_mod (decode r) rone) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext Rho_mod decode (σ x)) (ext Rho_mod decode t) k tr /\
    forall x, x < length Γ -> read (γ x) (cnt tr x).
Proof.
  apply (count_sound_read Rho_mod rho_laws decode (fun r => le Rho_mod (decode r) rone)
    (fun r H _ => PRgood_rho (decode r) H) read).
  intros g c e. apply rho_reading.
Qed.

(** At the code table of [RhoMod.v]: a variable of grade [0] (code [0]) or [ε] is never
    forced, one of grade [1] is forced exactly once, one of grade [ρ_{a,b}] between [a]
    and [b] times. *)
Corollary count_sound_rho_codes Γ γ t σ :
  Consistent ε \/ (absurd_free t /\ forall x, x < length Γ -> absurd_free (σ x)) ->
  [Γ |-[de] t : tNat] -> usage Rho_mod rdecode (fun r => le Rho_mod (rdecode r) rone) γ t ->
  [ε |-[de]s σ : Γ] ->
  (forall x, exists δ, usage Rho_mod rdecode (fun r => le Rho_mod (rdecode r) rone) δ (σ x)) ->
  exists k tr, sevaln t[σ] k /\ cevaln (fun x => ext Rho_mod rdecode (σ x)) (ext Rho_mod rdecode t) k tr /\
    forall x, x < length Γ ->
      read (γ x) (cnt tr x) /\
      ((γ x = None \/ γ x = reps) -> cnt tr x = 0) /\ (γ x = rone -> cnt tr x = 1).
Proof.
  intros Hε Ht Hu Hσ Hus.
  destruct (count_sound_rho rdecode Γ γ t σ Hε Ht Hu Hσ Hus) as (k & tr & Hs & Hc & Hb).
  exists k, tr. split; [exact Hs|split; [exact Hc|]]. intros x Hx. specialize (Hb x Hx).
  split; [exact Hb|]. destruct (read_names (cnt tr x)) as (H0 & He & _ & H1 & _).
  split.
  - intros [E|E]; rewrite E in Hb; [exact (H0 Hb)|exact (He Hb)].
  - intros E. rewrite E in Hb. exact (H1 Hb).
Qed.

Print Assumptions count_sound_rho.
Print Assumptions count_sound_rho_codes.
