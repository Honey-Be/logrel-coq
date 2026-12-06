(** * LogRel.LogicalRelation.Introductions.CastRefl: a cast between reducibly related types is
  reducibly equal to its argument (stage OB, the conversion rule Cast-Refl).

  [castReflStmt RST] says that for [RST] relating [S] and [T], [tCast S T e t] is related to
  whatever [t] is related to.  It is proved by induction on a reducible type [A], for all [S]
  related to [A] and all [T] related to [S] ([castReflClass]).  When [S] and [T] reduce to sorts
  the cast reduces to its argument; between proof types any two proofs are related; between
  neutral types the cast is a neutral related to the argument's neutral by [convneu_castReflL];
  between type formers the cast computes, and the components are related by the induction
  hypotheses on the components of [A]. *)
From LogRel Require Import Utils Syntax.All GenericTyping GenericObsTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Cast CastPi CastSig CastRed Sigma SigmaW List.
From Stdlib Require Import PeanoNat.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section CastReflBasics.
Context `{GenericTypingProperties}.

Definition castReflStmt {Γ l S T} (RST : [Γ ||-<l> S ≅ T]) : Type :=
  forall e t u, [Γ |- e : tPrf (tEqTy S T)] -> [RST | Γ ||- t ≅ u : S] ->
    [RST | Γ ||- tCast S T e t ≅ u : S].

Lemma castReflStmt_irr {Γ l S T} (R1 R2 : [Γ ||-<l> S ≅ T]) : castReflStmt R1 -> castReflStmt R2.
Proof. intros c e t u he Rt; exact (fst (irrLR R1 R2 _ _) (c e t u he (fst (irrLR R2 R1 _ _) Rt))). Qed.

(** The cast itself is reducible ([castRed]). *)
Lemma castSelfRed {Γ l S T} (RST : [Γ ||-<l> S ≅ T]) {e t u} :
  [Γ |- e : tPrf (tEqTy S T)] -> [RST | Γ ||- t ≅ u : S] ->
  [RST | Γ ||- tCast S T e t ≅ tCast S T e t : S].
Proof.
  intros he Rt.
  pose proof (irrLRConv (lrefl RST) RST (lrefl RST) (lrefl Rt)) as Rt'.
  pose proof (castRed (lrefl RST) (urefl RST) e e t t he he Rt') as Rc.
  exact (irrLRConv (symmetry RST) (urefl RST) RST Rc).
Qed.

(** From the weak-head normal forms of the two types. *)
Lemma castReflFwd {Γ l S T SL TL} (RST : [Γ ||-<l> S ≅ T]) (R0 : [Γ ||-<l> SL ≅ TL]) :
  [Γ |- S :⤳*: SL] -> [Γ |- T :⤳*: TL] -> isHeadType SL ->
  castReflStmt R0 -> castReflStmt RST.
Proof.
  intros hS hT wS c e t u he Rt.
  pose proof (redwfSubst (lrefl R0) hS) as RSL.
  pose proof (irrLRConv RSL RST R0 Rt) as Rt0.
  pose proof (ty_eqTy_whnf_head hS hT wS he) as he0.
  pose proof (c e t u he0 Rt0) as r.
  pose proof (escapeTm _ Rt) as (ht & _ & _).
  eapply redSubstLeftTmEq; [exact (irrLRConv (symmetry RSL) R0 RST r)|].
  eapply redtm_conv; [eapply redtm_cast_whnf; [exact hS|exact (escapeEq RSL)|exact hT
    |now apply isHeadType_isType|exact he|exact ht]|].
  symmetry; exact (escapeEq RST).
Qed.

(** ** Sorts: the cast reduces to its argument *)
Lemma castReflSort {Γ l S T Srt} (RST : [Γ ||-<l> S ≅ T]) :
  isHeadType Srt -> [Γ |- S :⤳*: Srt] -> [Γ |- T :⤳*: Srt] -> [Γ |- S ≅ Srt] ->
  (forall e t, [Γ |- e : tPrf (tEqTy Srt Srt)] -> [Γ |- t : Srt] -> [Γ |- tCast Srt Srt e t ⤳* t : Srt]) ->
  castReflStmt RST.
Proof.
  intros wS hS hT cS hred e t u he Rt.
  pose proof (escapeTm _ Rt) as (ht & _ & _).
  eapply redSubstLeftTmEq; [exact Rt|].
  etransitivity.
  - eapply redtm_conv; [eapply redtm_cast_whnf; tea; now apply isHeadType_isType|].
    symmetry; exact (escapeEq RST).
  - eapply (redtm_conv (A := Srt)); [|now symmetry].
    eapply hred; [exact (ty_eqTy_whnf_head hS hT wS he)|now eapply ty_conv].
Qed.

(** ** Proof types: any two proofs are related *)
Lemma castReflPrf {Γ l S T} (hST : [Γ ||-Prf S ≅ T]) : castReflStmt (LRPrf_ l hST).
Proof.
  intros e t u he Rt.
  pose proof (castSelfRed (LRPrf_ l hST) he Rt) as Rc.
  destruct Rc as [nt nt' rt rt' wt wt' et et'], Rt as [nu nu' ru ru' wu wu' eu eu'].
  exists nt nu'; tea.
Qed.

(** ** Neutral types: the cast is a neutral, related to the argument by [convneu_castReflL] *)
Lemma castReflNe {Γ l S T} (neST : [Γ ||-ne S ≅ T]) : castReflStmt (LRne_ l neST).
Proof.
  intros e t u he Rt.
  pose proof (whredL_conv (LRne_ l neST)) as cS; cbn in cS.
  pose proof (escapeEq (LRne_ l neST)) as cST.
  destruct neST as [N rS N' rT eqN]; cbn in * |-.
  destruct Rt as [nt nu rt ru eqt]; cbn in * |-.
  assert (wN : whne N) by now eapply convneu_whne.
  assert (wN' : whne N') by (eapply convneu_whne; now symmetry).
  assert (cNN' : [Γ |- N ≅ N']) by now eapply neu_conv_ty.
  assert (cT : [Γ |- T ≅ N']) by (etransitivity; [symmetry; exact cST|]; etransitivity; [exact cS|exact cNN']).
  assert (heN : [Γ |- e : tPrf (tEqTy N N')])
    by (eapply ty_eqTy_whnf_ne; tea; now eapply neu_refl_l).
  assert (wtN : [Γ |- N]) by exact (tyr_wf_r rS).
  assert (wtN' : [Γ |- N']) by exact (tyr_wf_r rT).
  assert (ht : [Γ |- t : S]) by (eapply ty_conv; [exact (tmr_wf_l rt)|now symmetry]).
  assert (wnt : whne nt) by now eapply convneu_whne.
  assert (hnt : [Γ |- nt : N]) by exact (tmr_wf_r rt).
  assert (rL : [Γ |- tCast S T e t ⤳* tCast N N' e nt : S]).
  { eapply redtm_conv; [|symmetry; exact cST].
    etransitivity; [eapply redtm_cast_whnf; tea; now constructor|].
    eapply (redtm_conv (A := N')); [|now symmetry].
    eapply redtm_castNe; tea; [now constructor|exact (tmr_wf_red rt)]. }
  assert (wc : whne (tCast N N' e nt)) by (eapply whne_cast_ne_src; tea; now constructor).
  assert (hc : [Γ |- tCast N N' e nt : N]) by (eapply ty_conv; [eapply ty_cast; tea|now symmetry]).
  eapply redSubstLeftTmEq; [|exact rL].
  exists (tCast N N' e nt) nu; cbn.
  - now eapply redtmwf_refl.
  - exact ru.
  - eapply convneu_conv; [|symmetry; exact cNN'].
    eapply convneu_castReflL; tea.
Qed.

End CastReflBasics.

(** ** Π types: extensionality, then the cast's application computes to a cast of an application *)
(** [castPi] also names the reducibility lemma of [CastPi]; the reduct is [castPiTm] here. *)
Notation castPiTm := LogRel.AutoSubst.Extra.castPi.

Section CastReflPi.
Context `{GenericTypingProperties}.

Lemma isLRFun_isWfFun0 {gr l Γ F F' G G' t} (RΠFG : [Γ ||-<l> tProd gr F G ≅ tProd gr F' G'])
  (Rt : isLRFun (normRedΠ RΠFG) t) : isWfFun Γ gr F G t.
Proof.
  assert (wfΓ: [|- Γ]) by (escape ; gen_typing).
  destruct Rt as [?? wtA convtyA eqt|]; cbn in *.
  2: now constructor.
  epose proof (instKripkeFamTm wfΓ eqt).
  escape; now constructor.
Qed.

(** Two reducible functions whose applications are related are related. *)
Lemma piRedTmEqOfApp {Γ l g F G F' G'} (RΠ : [Γ ||-<l> tProd g F G ≅ tProd g F' G']) {f f'}
  (Rf : PiRedTm (normRedΠ RΠ) f) (Rf' : PiRedTm (normRedΠ RΠ) f')
  (happ : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
     (hab : [PolyRed.shpRed (normRedΠ RΠ) ρ h | Δ ||- a ≅ b : _]),
     [PolyRed.posRed (normRedΠ RΠ) ρ h hab | Δ ||-
        tApp g (PiRedTmEq.nf Rf)⟨ρ⟩ a ≅ tApp g (PiRedTmEq.nf Rf')⟨ρ⟩ b : _]) :
  [LRPi' (normRedΠ RΠ) | Γ ||- f ≅ f' : tProd g F G].
Proof.
  exists Rf Rf'; [|exact happ].
  cbn.
  pose proof (ParamRedTyPack.domTy (ParamRedTy.redL (normRedΠ RΠ))) as hF; cbn in hF.
  pose proof (ParamRedTyPack.codTy (ParamRedTy.redL (normRedΠ RΠ))) as hG; cbn in hG.
  assert (wfΓ : [|- Γ]) by exact (wfc_wft hF).
  assert (hΓF : [|- Γ,, F]) by (apply wfc_cons; tea).
  eapply convtm_eta; [exact hF|exact hG| | | | |].
  - exact (tmr_wf_r (PiRedTmEq.red Rf)).
  - exact (isLRFun_isWfFun0 RΠ (PiRedTmEq.isfun Rf)).
  - exact (tmr_wf_r (PiRedTmEq.red Rf')).
  - exact (isLRFun_isWfFun0 RΠ (PiRedTmEq.isfun Rf')).
  - assert (hvar : [PolyRed.shpRed (normRedΠ RΠ) (wk1 F) hΓF | Γ,, F ||- tRel 0 ≅ tRel 0 : _]).
    { eapply var0; [now rewrite wk1_ren_on|exact hF]. }
    pose proof (escapeTm _ (happ _ _ _ (wk1 F) hΓF hvar)) as (_ & _ & hc).
    rewrite var0_wk1_id, !wk1_ren_on in hc; exact hc.
Qed.

Context {Γ : context} {l : TypeLevel} {g : grade} {FS GS FT GT : term}
  (RS0 : [Γ ||-<l> tProd g FS GS ≅ tProd g FT GT]).

Notation ΠST := (normRedΠ RS0).
Notation ΠSS := (normRedΠ (lrefl RS0)).
Notation ΠTT := (normRedΠ (urefl RS0)).

Context (hdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) (R : [Δ ||-<l> FT⟨ρ⟩ ≅ FS⟨ρ⟩]), castReflStmt R).
Context (hcod : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) c a
    (hca : [PolyRed.shpRed ΠST ρ h | Δ ||- c ≅ a : _])
    (R : [Δ ||-<l> GS[c .: ρ >> tRel] ≅ GT[a .: ρ >> tRel]]), castReflStmt R).

Definition crDomPi : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> forall Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> (ParamRedTy.domL ΠSS)⟨ρ⟩ ≅ Z] -> [Δ ||-<l> (ParamRedTy.domL ΠTT)⟨ρ⟩ ≅ Y] ->
    castRedStmt RY RZ :=
  fun Δ ρ h Z Z2 Y Y2 RZ RY _ _ => castRed RY RZ.

Definition crCodPi : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b a' b',
    [PolyRed.shpRed ΠSS ρ h | Δ ||- a ≅ b : _] -> [PolyRed.shpRed ΠTT ρ h | Δ ||- a' ≅ b' : _] ->
    forall Z Z2 Y Y2 (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> (ParamRedTy.codL ΠSS)[a .: ρ >> tRel] ≅ Z] ->
    [Δ ||-<l> (ParamRedTy.codL ΠTT)[a' .: ρ >> tRel] ≅ Y] -> castRedStmt RZ RY :=
  fun Δ ρ h a b a' b' _ _ Z Z2 Y Y2 RZ RY _ _ => castRed RZ RY.

Lemma pi_hFS : [Γ |- FS]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redL ΠST)). Qed.
Lemma pi_hGS : [Γ,, FS |- GS]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΠST)). Qed.
Lemma pi_hFT : [Γ |- FT]. Proof. exact (ParamRedTyPack.domTy (ParamRedTy.redR ΠST)). Qed.
Lemma pi_hGT : [Γ,, FT |- GT]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΠST)). Qed.

Section Terms.
Context {e t u : term} (he : [Γ |- e : tPrf (tEqTy (tProd g FS GS) (tProd g FT GT))])
  (Rt : [LRPi' ΠST | Γ ||- t ≅ u : tProd g FS GS]).

Lemma pi_Rtt : [LRPi' ΠSS | Γ ||- t ≅ t : tProd g FS GS].
Proof. exact (irrLRConv (lrefl RS0) (LRPi' ΠST) (LRPi' ΠSS) (lrefl Rt)). Qed.

Lemma pi_hdL : [Γ |- castPiDom FS GS FT GT e : tPrf (tEqTy FT FS)].
Proof. exact (CastPi.hdL ΠSS ΠTT eq_refl crDomPi he). Qed.

Lemma pi_hsL : [Γ |- castPiRestPf FS GS FT GT e : tPrf (eqTyPiRest FS GS FT GT)].
Proof. exact (CastPi.hsL ΠSS ΠTT eq_refl crDomPi he). Qed.

Lemma pi_body : [Γ,, FT |- castPiBody g FS GS FT GT e t : GT].
Proof. exact (fst (castPi_bodies ΠSS ΠTT eq_refl crDomPi crCodPi he he pi_Rtt)). Qed.

Lemma pi_red : [Γ |- tCast (tProd g FS GS) (tProd g FT GT) e t ⤳* castPiTm g FS GS FT GT e t : tProd g FS GS].
Proof.
  pose proof (escapeTm _ Rt) as (ht & _ & _).
  eapply redtm_conv; [exact (redtm_castPi pi_hFS pi_hGS pi_hFT pi_hGT he ht)|].
  symmetry; exact (escapeEq RS0).
Qed.

(** The reducible-function data of the cast, from [castRed], with its normal form identified. *)
Lemma pi_castTm : ∑ (Rc : PiRedTm ΠST (tCast (tProd g FS GS) (tProd g FT GT) e t)),
  PiRedTmEq.nf Rc = castPiTm g FS GS FT GT e t.
Proof.
  pose proof (castSelfRed RS0 he (fst (irrLR (LRPi' ΠST) RS0 _ _) Rt)) as Rc.
  pose proof (fst (irrLR RS0 (LRPi' ΠST) _ _) Rc) as [RcL _ _ _].
  exists RcL.
  eapply whred_det.
  - destruct (PiRedTmEq.isfun RcL) as [|f hf]; [constructor|].
    constructor; now eapply convneu_whne.
  - rewrite castPi_lam; constructor.
  - eapply redtm_sound, tmr_wf_red, PiRedTmEq.red.
  - eapply redtm_sound; exact pi_red.
Qed.

Lemma pi_app {Δ a b} (ρ : Δ ≤ Γ) (h : [|- Δ]) (hab : [PolyRed.shpRed ΠST ρ h | Δ ||- a ≅ b : _]) :
  [PolyRed.posRed ΠST ρ h hab | Δ ||-
    tApp g (castPiTm g FS GS FT GT e t)⟨ρ⟩ a ≅ tApp g (PiRedTmEq.nf (PiRedTmEq.redR Rt))⟨ρ⟩ b : _].
Proof.
  set (RF := PolyRed.shpRed ΠST ρ h).
  set (d := castPiDom FS GS FT GT e).
  set (s := castPiRestPf FS GS FT GT e).
  pose proof (escapeTm _ hab) as (haS & _ & _).
  assert (ha : [Δ |- a : FT⟨ρ⟩]) by (eapply ty_conv; [exact haS|exact (escapeEq RF)]).
  assert (hd : [Δ |- d⟨ρ⟩ : tPrf (tEqTy FT⟨ρ⟩ FS⟨ρ⟩)]) by exact (ty_wk ρ h pi_hdL).
  (* the argument cast back *)
  pose proof (irrLRConv RF RF (symmetry RF) hab) as hab'.
  pose proof (hdom Δ ρ h (symmetry RF) d⟨ρ⟩ a b hd hab') as hc1.
  pose proof (irrLRConv (symmetry RF) (symmetry RF) RF hc1) as hcab.
  set (ca := tCast FT⟨ρ⟩ FS⟨ρ⟩ d⟨ρ⟩ a) in *.
  pose proof (escapeTm _ hcab) as (hcaS & _ & _).
  (* the applications *)
  destruct Rt as [RtL RtR eqt appt].
  pose proof (appt _ _ _ ρ h hcab) as happ0.
  assert (happ1 : [PolyRed.posRed ΠST ρ h hcab | Δ ||- tApp g t⟨ρ⟩ ca ≅ tApp g (PiRedTmEq.nf RtR)⟨ρ⟩ b : _]).
  { eapply redSubstLeftTmEq; [exact happ0|].
    eapply redtm_meta_conv; [eapply redtm_app; [|exact hcaS]| |reflexivity].
    + exact (redtm_wk ρ h (tmr_wf_red (PiRedTmEq.red RtL))).
    + symmetry; apply upRen_subst1. }
  assert (hca_a : [RF | Δ ||- ca ≅ a : _]) by (etransitivity; [exact hcab|symmetry; exact hab]).
  set (R' := PolyRed.posRed ΠST ρ h hca_a).
  pose proof (irrLRConv (lrefl (PolyRed.posRed ΠST ρ h hcab)) _ R' happ1) as happ2.
  pose proof (ty_castPiE2 pi_hFS pi_hFT pi_hGT (CastPi.hGL ΠSS ΠTT crDomPi) ρ h pi_hsL pi_hdL ha) as he2.
  pose proof (hcod Δ ρ h ca a hca_a R' _ _ _ he2 happ2) as happ3.
  pose proof (irrLRConv (kripkeLRlrefl (PolyRed.posRed ΠST) ρ h hca_a) R'
    (PolyRed.posRed ΠST ρ h hab) happ3) as happ4.
  (* the β-reduction of the cast's λ *)
  eapply redSubstLeftTmEq; [exact happ4|].
  pose proof (wft_wk ρ h pi_hFT) as hFTρ.
  assert (hΔ1 : [|- Δ,, FT⟨ρ⟩]) by (apply wfc_cons; tea).
  pose proof (ty_wk (wk_up FT ρ) hΔ1 pi_body) as hbρ; rewrite !wk_up_ren_on in hbρ.
  eapply redtm_conv; [|symmetry; exact (escapeEq (PolyRed.posRed ΠST ρ h (lrefl hab)))].
  rewrite castPi_lam; cbn.
  eapply redtm_meta_conv; [exact (redtm_beta hFTρ hbρ ha)|symmetry; apply upRen_subst1|].
  rewrite upRen_subst1, castPiBody_subst; reflexivity.
Qed.

Lemma pi_castRefl : [LRPi' ΠST | Γ ||- tCast (tProd g FS GS) (tProd g FT GT) e t ≅ u : tProd g FS GS].
Proof.
  destruct pi_castTm as [Rc eRc].
  eapply (piRedTmEqOfApp RS0 Rc (PiRedTmEq.redR Rt)).
  intros Δ a b ρ h hab; rewrite eRc; exact (pi_app ρ h hab).
Qed.

End Terms.

Lemma castReflPiWh : castReflStmt RS0.
Proof.
  intros e t u he Rt.
  exact (fst (irrLR (LRPi' ΠST) RS0 _ _) (pi_castRefl he (fst (irrLR RS0 (LRPi' ΠST) _ _) Rt))).
Qed.

End CastReflPi.
