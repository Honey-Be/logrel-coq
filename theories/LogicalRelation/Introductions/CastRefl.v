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

(** ** Σ types: the cast computes to a pair; its projections compute to casts of the projections *)
Lemma castSig_unfold gr A B A' B' e t :
  castSig gr A B A' B' e t = tPair gr A' B' (castSigFst A B A' B' e (tFst gr t)) (castSigSnd A B A' B' e (tFst gr t) (tSnd gr t)).
Proof. reflexivity. Qed.
Lemma castSigFst_unfold A B A' B' e a : castSigFst A B A' B' e a = tCast A A' (castSigDom A B A' B' e) a.
Proof. reflexivity. Qed.
Lemma castSigSnd_unfold A B A' B' e a b :
  castSigSnd A B A' B' e a b = tCast B[a..] B'[(castSigFst A B A' B' e a)..]
    (tPapp (tPapp (pSnd (tEqTy A A') (eqTySigRest A B A' B') e) (castSigDom A B A' B' e)) a) b.
Proof. reflexivity. Qed.

Section CastReflSig.
Context `{GenericTypingProperties}.
Context {Γ : context} {l : TypeLevel} {g : grade} {FS GS FT GT : term}
  (RS0 : [Γ ||-<l> tSig g FS GS ≅ tSig g FT GT]).

Notation ΣST := (normRedΣ RS0).
Notation RA := (redΣdom RS0).

Context (hdom : forall (R : [Γ ||-<l> FS ≅ FT]), castReflStmt R).
Context (hcod : forall c a (RF : [Γ ||-<l> FS ≅ FT]) (hca : [RF | Γ ||- c ≅ a : _])
    (R : [Γ ||-<l> GS[c..] ≅ GT[a..]]), castReflStmt R).

Definition crDomSig : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> forall Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> FS⟨ρ⟩ ≅ Z] -> [Δ ||-<l> FT⟨ρ⟩ ≅ Y] -> castRedStmt RZ RY :=
  fun Δ ρ h Z Z2 Y Y2 RZ RY _ _ => castRed RZ RY.

Lemma sig_hFS : [Γ |- FS]. Proof. exact (escape RA). Qed.
Lemma sig_hFT : [Γ |- FT]. Proof. exact (escape (urefl RA)). Qed.
Lemma sig_hGS : [Γ,, FS |- GS]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΣST)). Qed.
Lemma sig_hGT : [Γ,, FT |- GT]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΣST)). Qed.

Section Terms.
Context {e t u : term} (he : [Γ |- e : tPrf (tEqTy (tSig g FS GS) (tSig g FT GT))])
  (Rt : [LRSig' ΣST | Γ ||- t ≅ u : tSig g FS GS]).

Lemma sig_castRefl : [LRSig' ΣST | Γ ||- tCast (tSig g FS GS) (tSig g FT GT) e t ≅ u : tSig g FS GS].
Proof.
  set (d := castSigDom FS GS FT GT e).
  set (s := pSnd (tEqTy FS FT) (eqTySigRest FS GS FT GT) e).
  set (p := tCast (tSig g FS GS) (tSig g FT GT) e t).
  pose proof (escapeTm _ Rt) as (ht & _ & _).
  pose proof (ty_fst ht) as hfst.
  pose proof (ty_snd ht) as hsnd.
  assert (hd : [Γ |- d : tPrf (tEqTy FS FT)]) by exact (CastSig.hdL (lrefl RS0) (urefl RS0) crDomSig he).
  assert (hs : [Γ |- s : tPrf (eqTySigRest FS GS FT GT)]) by exact (CastSig.hsL (lrefl RS0) (urefl RS0) crDomSig he).
  set (cfst := tCast FS FT d (tFst g t)).
  pose proof (ty_cast sig_hFS sig_hFT hd hfst) as hcfst; fold cfst in hcfst.
  (* the first projections *)
  pose proof (fstRed RS0 RA Rt) as Rtf.
  pose proof (hdom RA d (tFst g t) (tFst g u) hd Rtf) as hcf; fold cfst in hcf.
  assert (hft_cf : [RA | Γ ||- tFst g t ≅ cfst : _]) by (etransitivity; [exact Rtf|symmetry; exact hcf]).
  (* the second projections *)
  set (R' := redΣcodfst RS0 hft_cf).
  pose (RG1 := redΣcodfst RS0 Rtf).
  pose proof (sndRed RS0 Rt RG1) as Rts.
  pose proof (irrLRConv (lrefl RG1) RG1 R' Rts) as Rts'.
  pose proof (ty_castSigE2 sig_hFS sig_hGS sig_hFT (CastSig.hGL (lrefl RS0) (urefl RS0) crDomSig) hs hd hfst) as he2.
  change (castSigFst FS GS FT GT e (tFst g t)) with cfst in he2.
  set (e2 := tPapp (tPapp s d) (tFst g t)) in he2.
  pose proof (hcod (tFst g t) cfst RA hft_cf R' e2 (tSnd g t) (tSnd g u) he2 Rts') as hcs.
  set (csnd := tCast GS[(tFst g t)..] GT[cfst..] e2 (tSnd g t)) in hcs.
  assert (hcsnd : [Γ |- csnd : GT[cfst..]]).
  { exact (ty_cast (escape R') (escape (urefl R')) he2 hsnd). }
  set (P := tPair g FT GT cfst csnd).
  assert (eP : castSig g FS GS FT GT e t = P) by reflexivity.
  (* the cast reduces to the pair *)
  assert (rP : [Γ |- p ⤳* P : tSig g FS GS]).
  { rewrite <- eP; eapply redtm_conv; [exact (redtm_castSig sig_hFS sig_hGS sig_hFT sig_hGT he ht)|].
    symmetry; exact (escapeEq RS0). }
  pose proof (castSelfRed RS0 he (fst (irrLR (LRSig' ΣST) RS0 _ _) Rt)) as Rc.
  pose proof (redTmWhnfFwd Rc (redtm_sound rP) (whnf_tPair)) as RcP.
  assert (RP : [RS0 | Γ ||- P ≅ P : _]) by (etransitivity; [symmetry; exact RcP|exact RcP]).
  (* the projections of the pair *)
  assert (rfst : [Γ |- tFst g P ⤳* cfst : FS]).
  { eapply redtm_conv; [exact (redtm_fst_beta sig_hFT sig_hGT hcfst hcsnd)|symmetry; exact (escapeEq RA)]. }
  assert (Rfst : [RA | Γ ||- tFst g P ≅ tFst g u : _]) by exact (redSubstLeftTmEq _ hcf rfst).
  set (RBfst := redΣcodfst RS0 Rfst).
  assert (hm : [RA | Γ ||- tFst g t ≅ tFst g P : _]) by (etransitivity; [exact Rtf|symmetry; exact Rfst]).
  pose (RAB := (transLR (redΣcodfst RS0 hm) (symLR (redΣcodfst RS0 (lrefl Rfst))).(symRed)).(transRed)).
  pose proof (irrLRConv RAB R' RBfst hcs) as hcs'.
  assert (rsnd : [Γ |- tSnd g P ⤳* csnd : GS[(tFst g P)..]]).
  { eapply redtm_conv; [exact (redtm_snd_beta sig_hFT sig_hGT hcfst hcsnd)|].
    symmetry; exact (escapeEq (redΣcodfst RS0 (lrefl Rfst))). }
  pose proof (redSubstLeftTmEq _ hcs' rsnd) as Rsnd.
  pose proof (sigEtaRed RS0 RA RBfst (fst (irrLR RS0 (LRSig' ΣST) _ _) RP) (urefl Rt) Rfst Rsnd) as RPu.
  exact (redSubstLeftTmEq _ RPu rP).
Qed.

End Terms.

Lemma castReflSigWh : castReflStmt RS0.
Proof.
  intros e t u he Rt.
  exact (fst (irrLR (LRSig' ΣST) RS0 _ _) (sig_castRefl he (fst (irrLR RS0 (LRSig' ΣST) _ _) Rt))).
Qed.

End CastReflSig.

(** ** Strong Σ types: the cast computes on a pair, and is neutral on a neutral *)
Lemma castSigW_unfold gr A B A' B' e a b :
  castSigW gr A B A' B' e a b = tPairW gr A' B' (castSigFst A B A' B' e a) (castSigSnd A B A' B' e a b).
Proof. reflexivity. Qed.

Section CastReflSigW.
Context `{GenericTypingProperties}.
Context {Γ : context} {l : TypeLevel} {g : grade} {FS GS FT GT : term}
  (RS0 : [Γ ||-<l> tSigW g FS GS ≅ tSigW g FT GT]).

Notation ΣST := (normRedΣw RS0).
Notation RA := (redΣwdom RS0).

Context (hdom : forall (R : [Γ ||-<l> FS ≅ FT]), castReflStmt R).
Context (hcod : forall c a (RF : [Γ ||-<l> FS ≅ FT]) (hca : [RF | Γ ||- c ≅ a : _])
    (R : [Γ ||-<l> GS[c..] ≅ GT[a..]]), castReflStmt R).

Definition crDomSigW : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> forall Z Z2 Y Y2
    (RZ : [Δ ||-<l> Z ≅ Z2]) (RY : [Δ ||-<l> Y ≅ Y2]),
    [Δ ||-<l> FS⟨ρ⟩ ≅ Z] -> [Δ ||-<l> FT⟨ρ⟩ ≅ Y] -> castRedStmt RZ RY :=
  fun Δ ρ h Z Z2 Y Y2 RZ RY _ _ => castRed RZ RY.

Lemma sigw_hFS : [Γ |- FS]. Proof. exact (escape RA). Qed.
Lemma sigw_hFT : [Γ |- FT]. Proof. exact (escape (urefl RA)). Qed.
Lemma sigw_hGS : [Γ,, FS |- GS]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redL ΣST)). Qed.
Lemma sigw_hGT : [Γ,, FT |- GT]. Proof. exact (ParamRedTyPack.codTy (ParamRedTy.redR ΣST)). Qed.
Lemma sigw_wfΓ : [|- Γ]. Proof. exact (wfc_wft sigw_hFS). Qed.

Section Terms.
Context {e : term} (he : [Γ |- e : tPrf (tEqTy (tSigW g FS GS) (tSigW g FT GT))]).

Lemma sigw_castReflNf {nL nR} : SigWPropEq ΣST nL nR -> [Γ |- nL : tSigW g FS GS] ->
  [LRSigW' ΣST | Γ ||- tCast (tSigW g FS GS) (tSigW g FT GT) e nL ≅ nR : tSigW g FS GS].
Proof.
  intros prop hnL.
  pose proof (escapeEq RS0) as cST.
  set (d := castSigDom FS GS FT GT e).
  set (s := pSnd (tEqTy FS FT) (eqTySigRest FS GS FT GT) e).
  assert (hd : [Γ |- d : tPrf (tEqTy FS FT)]) by exact (CastSig.w_hdL (lrefl RS0) (urefl RS0) crDomSigW he).
  assert (hs : [Γ |- s : tPrf (eqTySigRest FS GS FT GT)]) by exact (CastSig.w_hsL (lrefl RS0) (urefl RS0) crDomSigW he).
  destruct prop as [A1 A1' B1 B1' a a' b b' hA1 hB1 ha1 hb1 hA1' hB1' ha1' hb1' c1 c1' rfst rsnd|n n' hn].
  - pose proof (instKripkeTm sigw_wfΓ rfst) as ha0.
    pose proof (fst (irrLR _ RA _ _) ha0) as ha.
    pose (RGS := redΣwcodfst RS0 ha).
    assert (hb : [RGS | Γ ||- b ≅ b' : _]).
    { pose proof (rsnd Γ wk_id sigw_wfΓ) as hb0.
      rewrite <- (wk_id_ren_on Γ b), <- (wk_id_ren_on Γ b').
      eapply (irrLREq _ RGS); [|exact hb0].
      rewrite wk_id_ren_on; now bsimpl. }
    pose proof (escapeTm _ ha) as (haS & _ & _).
    pose proof (escapeTm _ hb) as (hbS & _ & _).
    set (ca := tCast FS FT d a).
    pose proof (hdom RA d a a' hd ha) as hca'; fold ca in hca'.
    assert (ha_ca : [RA | Γ ||- a ≅ ca : _]) by (etransitivity; [exact ha|symmetry; exact hca']).
    set (R' := redΣwcodfst RS0 ha_ca).
    pose proof (irrLRConv (lrefl RGS) RGS R' hb) as hb'.
    pose proof (ty_castSigE2 sigw_hFS sigw_hGS sigw_hFT (CastSig.w_hGL (lrefl RS0) (urefl RS0) crDomSigW) hs hd haS) as he2.
    change (castSigFst FS GS FT GT e a) with ca in he2.
    set (e2 := tPapp (tPapp s d) a) in he2.
    pose proof (hcod a ca RA ha_ca R' e2 b b' he2 hb') as hcb.
    set (cb := tCast GS[a..] GT[ca..] e2 b) in hcb.
    pose (RBa := redΣwcodfst RS0 hca').
    pose (RAB := (transLR (redΣwcodfst RS0 ha_ca) (symLR (redΣwcodfst RS0 (lrefl hca'))).(symRed)).(transRed)).
    pose proof (irrLRConv RAB R' RBa hcb) as hcb'.
    assert (hcaT : [Γ |- ca : FT]) by exact (ty_cast sigw_hFS sigw_hFT hd haS).
    assert (hcbT : [Γ |- cb : GT[ca..]]) by exact (ty_cast (escape R') (escape (urefl R')) he2 hbS).
    pose proof (pairWCongRed' RS0 sigw_hFT sigw_hGT hA1' hB1' cST c1' hcaT hcbT ha1' hb1' RA RBa hca' hcb') as Rpair.
    eapply redSubstLeftTmEq; [exact Rpair|].
    eapply redtm_conv; [|symmetry; exact cST].
    change (tPairW g FT GT ca cb) with (castSigW g FS GS FT GT e a b).
    eapply redtm_castSigWPair; [exact sigw_hFS|exact sigw_hGS|exact sigw_hFT|exact sigw_hGT|exact hA1|exact hB1
      |exact c1|exact he|exact haS|exact hbS|exact ha1|exact hb1].
  - destruct hn as [hnL0 hnR hnc].
    assert (wn : whne n) by now eapply convneu_whne.
    assert (wc : whne (tCast (tSigW g FS GS) (tSigW g FT GT) e n))
      by (eapply whne_tCastSigW; [apply Nat.eqb_refl|exact wn]).
    assert (hc : [Γ |- tCast (tSigW g FS GS) (tSigW g FT GT) e n : tSigW g FS GS])
      by (eapply ty_conv; [exact (ty_cast (escape RS0) (escape (urefl RS0)) he hnL0)|symmetry; exact cST]).
    assert (hcc : [Γ |- tCast (tSigW g FS GS) (tSigW g FT GT) e n ~ n' : tSigW g FS GS]).
    { eapply convneu_conv; [|symmetry; exact cST].
      eapply convneu_castReflL; tea; [exact (escape RS0)|exact (escape (urefl RS0))]. }
    exists (tCast (tSigW g FS GS) (tSigW g FT GT) e n) n'; cbn.
    + now eapply redtmwf_refl.
    + now eapply redtmwf_refl.
    + eapply convtm_convneu; [constructor|exact hcc].
    + eapply SigWRedTmEq.neReq; split; [exact hc|exact hnR|exact hcc].
Qed.

Lemma sigw_castRefl {t u} (Rt : [LRSigW' ΣST | Γ ||- t ≅ u : tSigW g FS GS]) :
  [LRSigW' ΣST | Γ ||- tCast (tSigW g FS GS) (tSigW g FT GT) e t ≅ u : tSigW g FS GS].
Proof.
  pose proof (escapeEq RS0) as cST.
  destruct Rt as [nL nR rL rR eqn prop]; cbn in rL, rR.
  eapply redSubstTmEq; [exact (sigw_castReflNf prop (tmr_wf_r rL))| |].
  - eapply redtm_conv; [|symmetry; exact cST].
    exact (redtm_castSigWSubst sigw_hFS sigw_hGS sigw_hFT sigw_hGT he (tmr_wf_red rL)).
  - eapply redtm_conv; [exact (tmr_wf_red rR)|exact cST].
Qed.

End Terms.

Lemma castReflSigWWh : castReflStmt RS0.
Proof.
  intros e t u he Rt.
  exact (fst (irrLR (LRSigW' ΣST) RS0 _ _) (sigw_castRefl he (fst (irrLR RS0 (LRSigW' ΣST) _ _) Rt))).
Qed.

End CastReflSigW.

(** ** Lists: the cast computes on [tNil] and [tCons], by recursion on the relation *)
Section CastReflList.
Context `{GenericTypingProperties}.
Context {Γ : context} {l : TypeLevel} {AS AT : term} (RS0 : [Γ ||-<l> tList AS ≅ tList AT]).

Notation RP := (ListRedTy.parRed (normRedList RS0)).

Context (hpar : forall (R : [Γ ||-<l> AS ≅ AT]), castReflStmt R).

Section Terms.
Context {e : term} (he : [Γ |- e : tPrf (tEqTy (tList AS) (tList AT))]).

Lemma castReflListAux :
  (forall t u (Rtu : [ListRed RP | Γ ||- t ≅ u : _]),
     [ListRed RP | Γ ||- tCast (tList AS) (tList AT) e t ≅ u : _]) ×
  (forall t u (Rtu : ListPropEq (ListRed0 RP) t u),
     [ListRed RP | Γ ||- tCast (tList AS) (tList AT) e t ≅ u : _]).
Proof.
  pose proof (escape RP) as hAS; pose proof (escape (urefl RP)) as hAT.
  pose proof (escapeEq RP) as cP.
  assert (cL : [Γ |- tList AS ≅ tList AT]) by now eapply convty_list.
  pose proof (ty_eqTy_red_head (redtywf_refl (wft_list hAS)) (redtywf_refl (wft_list hAT))
    HeadList HeadList he) as heE; cbn in heE.
  apply ListRedEqInduction.
  - intros t u nfL nfR redL redR eqnf prop ih.
    eapply redSubstTmEq; [exact ih| |].
    + eapply redtm_conv; [exact (redtm_castListSubst hAS hAT he (tmr_wf_red redL))|symmetry; exact cL].
    + eapply redtm_conv; [exact (tmr_wf_red redR)|exact cL].
  - intros P0 P0' wfP0 wfP0' eqP0 eqP0'; cbn in * |-.
    eapply redSubstLeftTmEq; [exact (nilRed0 (ListRed0 RP) hAT wfP0' cP eqP0')|].
    eapply redtm_conv; [exact (redtm_castListNil hAS hAT he wfP0 eqP0)|symmetry; exact cL].
  - intros P0 P0' hd hd' tl tl' wfP0 wfP0' eqP0 eqP0' Rhd Rtl ih; cbn in * |-.
    change [RP | Γ ||- hd ≅ hd' : _] in Rhd.
    change [ListRed RP | Γ ||- tl ≅ tl' : _] in Rtl.
    pose proof (escapeTm _ Rhd) as (hh & _ & _).
    pose proof (escapeTm _ Rtl) as (htl & _ & _).
    pose proof (hpar RP e hd hd' heE Rhd) as Rc.
    eapply redSubstLeftTmEq; [exact (consRed0 (ListRed0 RP) hAT wfP0' cP eqP0' Rc ih)|].
    eapply redtm_conv; [exact (redtm_castListCons hAS hAT he wfP0 eqP0 hh htl)|symmetry; exact cL].
  - intros n n' Rn; cbn in * |-.
    destruct Rn as [hn hn0 hnc].
    assert (wn : whne n) by now eapply convneu_whne.
    eapply reflectLR.
    + eapply ty_conv; [exact (ty_cast (wft_list hAS) (wft_list hAT) he hn)|symmetry; exact cL].
    + exact hn0.
    + eapply convneu_conv; [|symmetry; exact cL].
      eapply convneu_castReflL; tea.
      * now eapply whne_tCastList.
      * exact (wft_list hAS).
      * exact (wft_list hAT).
Qed.

End Terms.

Lemma castReflListWh : castReflStmt RS0.
Proof.
  intros e t u he Rt.
  pose proof (fst (irrLR RS0 (ListRed RP) _ _) Rt) as Rt0.
  exact (fst (irrLR (ListRed RP) RS0 _ _) (fst (castReflListAux he) t u Rt0)).
Qed.

End CastReflList.

(** ** Identity types: the cast computes on a reflexivity proof, and is neutral on a neutral *)
Section CastReflId.
Context `{GenericTypingProperties}.
Context {Γ : context} {l : TypeLevel} {AS xS yS AT xT yT : term}
  (RS0 : [Γ ||-<l> tId AS xS yS ≅ tId AT xT yT]).

Notation IST := (normRedId RS0).
Notation RAS := (IdRedTy.tyRed IST).

Lemma castReflIdWh : castReflStmt RS0.
Proof.
  intros e t u he Rt.
  pose proof (escape RS0) as hIdS; pose proof (escape (urefl RS0)) as hIdT.
  pose proof (escapeEq RS0) as cId.
  pose proof (escape RAS) as hAS; pose proof (escape (urefl RAS)) as hAT.
  pose proof (escapeEq RAS) as cA.
  pose proof (IdRedTy.lhsRed IST : [RAS | Γ ||- xS ≅ xT : _]) as RxT.
  pose proof (IdRedTy.rhsRed IST : [RAS | Γ ||- yS ≅ yT : _]) as RyT.
  pose proof (escapeTm _ RxT) as (hxS & hxT0 & cxT).
  pose proof (escapeTm _ RyT) as (hyS & hyT0 & cyT).
  assert (hxT : [Γ |- xT : AT]) by (eapply ty_conv; [exact hxT0|exact cA]).
  assert (hyT : [Γ |- yT : AT]) by (eapply ty_conv; [exact hyT0|exact cA]).
  pose proof (ty_eqTyId_red he hIdS hIdT) as heE.
  pose proof (fst (irrLR RS0 (LRId' IST) _ _) Rt) as Rtn.
  enough (h : [LRId' IST | Γ ||- tCast (tId AS xS yS) (tId AT xT yT) e t ≅ u : _])
    by exact (fst (irrLR (LRId' IST) RS0 _ _) h).
  destruct Rtn as [nL nR rL rR eqn prop]; cbn in rL, rR.
  eapply redSubstTmEq; [| |eapply redtm_conv; [exact (tmr_wf_red rR)|exact cId]].
  2: eapply redtm_conv; [exact (redtm_castIdSubst hAS hxS hyS hAT hxT hyT he (tmr_wf_red rL))|symmetry; exact cId].
  destruct prop as [A A' x x' y y' p p' hA hA' hx hx' hy hy' hp hp' hpo hpo' cA0 cA' Rx Rx' Ry Ry'|n n' Rn].
  - cbn in * |-.
    change [RAS | Γ ||- xS ≅ x : _] in Rx; change [RAS | Γ ||- xS ≅ x' : _] in Rx'.
    change [RAS | Γ ||- yS ≅ y : _] in Ry; change [RAS | Γ ||- yS ≅ y' : _] in Ry'.
    pose proof (escapeTm _ Rx) as (_ & _ & cx).
    pose proof (escapeTm _ Ry) as (_ & _ & cy).
    pose proof (ty_castIdProof hAS hxS hyS hAT hxT hyT heE hp) as hq.
    set (q := castIdProof AS xS yS AT xT yT e p) in hq.
    assert (hqS : [Γ |- q : tPrf (tEq AS xS yS)])
      by (eapply ty_conv; [exact hq|symmetry; exact (IdRedTy.eqPrf IST)]).
    assert (RxTx' : [RAS | Γ ||- xT ≅ x' : _]) by (etransitivity; [symmetry; exact RxT|exact Rx']).
    assert (RyTy' : [RAS | Γ ||- yT ≅ y' : _]) by (etransitivity; [symmetry; exact RyT|exact Ry']).
    pose proof (escapeTm _ RxTx') as (_ & _ & cxx').
    pose proof (escapeTm _ RyTy') as (_ & _ & cyy').
    assert (hrL : [Γ |- tRefl AT xT yT q : tId AS xS yS])
      by (eapply ty_conv; [exact (ty_refl hAT hxT hyT hq)|symmetry; exact cId]).
    eapply redSubstLeftTmEq.
    + exists (tRefl AT xT yT q) (tRefl A' x' y' p'); cbn.
      * exact (redtmwf_refl hrL).
      * exact (redtmwf_refl (tmr_wf_r rR)).
      * eapply convtm_conv; [|symmetry; exact cId].
        eapply convtm_refl; [| | |exact hq|exact hpo'].
        -- etransitivity; [symmetry; exact cA|exact cA'].
        -- eapply convtm_conv; [exact cxx'|exact cA].
        -- eapply convtm_conv; [exact cyy'|exact cA].
      * eapply IdRedTmEq.reflReq; cbn; tea.
    + eapply redtm_conv; [|symmetry; exact cId].
      eapply redtm_castIdRefl; tea.
      * eapply ty_conv; [exact hx|symmetry; exact cA0].
      * eapply ty_conv; [exact hy|symmetry; exact cA0].
  - cbn in Rn; destruct Rn as [hn hn0 hnc].
    assert (wn : whne n) by now eapply convneu_whne.
    eapply reflectLR.
    + eapply ty_conv; [exact (ty_cast hIdS hIdT he hn)|symmetry; exact cId].
    + exact hn0.
    + eapply convneu_conv; [|symmetry; exact cId].
      eapply convneu_castReflL; tea.
      now eapply whne_tCastId.
Qed.

End CastReflId.

(** ** The class of a type, and the main theorem *)
Section CastReflAll.
Context `{GenericTypingProperties}.

Definition castReflClass Γ l A : Type :=
  forall S (RAS : [Γ ||-<l> A ≅ S]) T (RST : [Γ ||-<l> S ≅ T]), castReflStmt RST.

Lemma castReflClass_trans {Γ l A A2} : castReflClass Γ l A -> [Γ ||-<l> A ≅ A2] -> castReflClass Γ l A2.
Proof. intros c RAA2 S RAS; exact (c S (transLR RAA2 RAS).(transRed)). Qed.

Lemma castReflClass_at {Γ l A S T} : castReflClass Γ l A -> [Γ ||-<l> A ≅ S] ->
  forall (RST : [Γ ||-<l> S ≅ T]), castReflStmt RST.
Proof. intros c RAS RST; exact (c S RAS T RST). Qed.

Definition PolyReflClass Γ l F G : Type :=
  (forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), castReflClass Δ l F⟨ρ⟩) ×
  (forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) a b F3 (RF : [Δ ||-<l> F⟨ρ⟩ ≅ F3]),
     [RF | Δ ||- a ≅ b : _] -> castReflClass Δ l G[a .: ρ >> tRel]).

Lemma polyReflClassOfIH {Γ l F F' G G'} (P : PolyRed Γ l F F' G G')
  (ihd : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]), castReflClass Δ l F⟨ρ⟩)
  (ihc : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]), [PolyRed.shpRed P ρ h | Δ ||- a ≅ b : _] ->
     castReflClass Δ l G[a .: ρ >> tRel]) :
  PolyReflClass Γ l F G.
Proof.
  split; [exact ihd|].
  intros Δ ρ h a b F3 RF hab.
  exact (ihc Δ a b ρ h (fst (irrLR RF (PolyRed.shpRed P ρ h) _ _) hab)).
Qed.

Lemma polyReflClassTransfer {Γ l F1 F2 G1 G2} (P : PolyRed Γ l F1 F2 G1 G2) :
  PolyReflClass Γ l F1 G1 -> PolyReflClass Γ l F2 G2.
Proof.
  intros [cd cc]; split.
  - intros Δ ρ h; exact (castReflClass_trans (cd Δ ρ h) (PolyRed.shpRed P ρ h)).
  - intros Δ ρ h a b F3 RF hab.
    assert (haa : [PolyRed.shpRed P ρ h | Δ ||- a ≅ a : _]).
    { exact (irrLRConv (symmetry (PolyRed.shpRed P ρ h)) RF (PolyRed.shpRed P ρ h) (lreflRedTm hab)). }
    exact (castReflClass_trans (cc Δ ρ h a a _ (PolyRed.shpRed P ρ h) haa) (PolyRed.posRed P ρ h haa)).
Qed.

Lemma polyReflClassDom0 {Γ l F G} (wfΓ : [|- Γ]) (c : PolyReflClass Γ l F G) : castReflClass Γ l F.
Proof. pose proof (fst c Γ wk_id wfΓ) as h; rewrite wk_id_ren_on in h; exact h. Qed.

Lemma polyReflClassCod0 {Γ l F G} (wfΓ : [|- Γ]) (c : PolyReflClass Γ l F G) a b F3
  (RF : [Γ ||-<l> F ≅ F3]) : [RF | Γ ||- a ≅ b : _] -> castReflClass Γ l G[a..].
Proof.
  intros hab.
  assert (RF' : [Γ ||-<l> F⟨@wk_id Γ⟩ ≅ F3]) by (rewrite wk_id_ren_on; exact RF).
  assert (hab' : [RF' | Γ ||- a ≅ b : _]) by (eapply (irrLREq RF RF'); [now rewrite wk_id_ren_on|exact hab]).
  pose proof (snd c Γ wk_id wfΓ a b F3 RF' hab') as h.
  rewrite (eq_subst_scons (Γ := Γ) a G), wk_id_ren_on; exact h.
Qed.

(** *** Type formers, through the weak-head normal forms *)
Lemma castReflPiCls {Γ l S T} (ΠST : [Γ ||-Π<l> S ≅ T])
  (cls : PolyReflClass Γ l (ParamRedTy.domL ΠST) (ParamRedTy.codL ΠST)) : castReflStmt (LRPi' ΠST).
Proof.
  pose (RS0 := redFwd (LRPi' ΠST) : [Γ ||-<l> tProd (ParamRedTy.grd ΠST) (ParamRedTy.domL ΠST) (ParamRedTy.codL ΠST)
                  ≅ tProd (ParamRedTy.grd ΠST) (ParamRedTy.domR ΠST) (ParamRedTy.codR ΠST)]).
  eapply (castReflFwd (LRPi' ΠST) RS0).
  - exact (ParamRedTyPack.red (ParamRedTy.redL ΠST)).
  - exact (ParamRedTyPack.red (ParamRedTy.redR ΠST)).
  - constructor.
  - destruct cls as [cd cc].
    eapply (castReflPiWh RS0).
    + intros Δ ρ h R.
      exact (cd Δ ρ h _ (PolyRed.shpRed (normRedΠ RS0) ρ h) _ R).
    + intros Δ ρ h c a hca R.
      exact (cc Δ ρ h c a _ (PolyRed.shpRed (normRedΠ RS0) ρ h) hca _ (lrefl R) _ R).
Qed.

Lemma castReflSigCls {Γ l S T} (ΣST : [Γ ||-Σ<l> S ≅ T])
  (cls : PolyReflClass Γ l (ParamRedTy.domL ΣST) (ParamRedTy.codL ΣST)) : castReflStmt (LRSig' ΣST).
Proof.
  pose proof (wfc_wft (ParamRedTyPack.domTy (ParamRedTy.redL ΣST))) as wfΓ.
  pose (RS0 := redFwd (LRSig' ΣST) : [Γ ||-<l> tSig (ParamRedTy.grd ΣST) (ParamRedTy.domL ΣST) (ParamRedTy.codL ΣST)
                  ≅ tSig (ParamRedTy.grd ΣST) (ParamRedTy.domR ΣST) (ParamRedTy.codR ΣST)]).
  eapply (castReflFwd (LRSig' ΣST) RS0).
  - exact (ParamRedTyPack.red (ParamRedTy.redL ΣST)).
  - exact (ParamRedTyPack.red (ParamRedTy.redR ΣST)).
  - constructor.
  - eapply (castReflSigWh RS0).
    + intros R; exact (polyReflClassDom0 wfΓ cls _ (lrefl R) _ R).
    + intros c a RF hca R; exact (polyReflClassCod0 wfΓ cls c a _ RF hca _ (lrefl R) _ R).
Qed.

Lemma castReflSigWCls {Γ l S T} (ΣST : [Γ ||-Σw<l> S ≅ T])
  (cls : PolyReflClass Γ l (ParamRedTy.domL ΣST) (ParamRedTy.codL ΣST)) : castReflStmt (LRSigW' ΣST).
Proof.
  pose proof (wfc_wft (ParamRedTyPack.domTy (ParamRedTy.redL ΣST))) as wfΓ.
  pose (RS0 := redFwd (LRSigW' ΣST) : [Γ ||-<l> tSigW (ParamRedTy.grd ΣST) (ParamRedTy.domL ΣST) (ParamRedTy.codL ΣST)
                  ≅ tSigW (ParamRedTy.grd ΣST) (ParamRedTy.domR ΣST) (ParamRedTy.codR ΣST)]).
  eapply (castReflFwd (LRSigW' ΣST) RS0).
  - exact (ParamRedTyPack.red (ParamRedTy.redL ΣST)).
  - exact (ParamRedTyPack.red (ParamRedTy.redR ΣST)).
  - constructor.
  - eapply (castReflSigWWh RS0).
    + intros R; exact (polyReflClassDom0 wfΓ cls _ (lrefl R) _ R).
    + intros c a RF hca R; exact (polyReflClassCod0 wfΓ cls c a _ RF hca _ (lrefl R) _ R).
Qed.

Lemma castReflListCls {Γ l S T} (LST : [Γ ||-List<l> S ≅ T])
  (cls : castReflClass Γ l (ListRedTy.parL LST)) : castReflStmt (LRList' LST).
Proof.
  pose (RS0 := redFwd (LRList' LST) : [Γ ||-<l> tList (ListRedTy.parL LST) ≅ tList (ListRedTy.parR LST)]).
  eapply (castReflFwd (LRList' LST) RS0).
  - exact (ListRedTy.redL LST).
  - exact (ListRedTy.redR LST).
  - constructor.
  - eapply (castReflListWh RS0).
    intros R; exact (cls _ (lrefl R) _ R).
Qed.

Lemma castReflIdCls {Γ l S T} (IST : [Γ ||-Id<l> S ≅ T]) : castReflStmt (LRId' IST).
Proof.
  pose (RS0 := redFwd (LRId' IST) : [Γ ||-<l> tId (IdRedTy.tyL IST) (IdRedTy.lhsL IST) (IdRedTy.rhsL IST)
                  ≅ tId (IdRedTy.tyR IST) (IdRedTy.lhsR IST) (IdRedTy.rhsR IST)]).
  eapply (castReflFwd (LRId' IST) RS0).
  - exact (IdRedTy.redL IST).
  - exact (IdRedTy.redR IST).
  - constructor.
  - exact (castReflIdWh RS0).
Qed.

Theorem castReflClassAll {Γ l A A'} (RA : [Γ ||-<l> A ≅ A']) : castReflClass Γ l A.
Proof.
  indLR RA.
  - intros h S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (URedTy.redL h)) UnivType) as [hAS _].
    destruct (invLREqL RST (redtywf_red (URedTy.redR hAS)) UnivType) as [hST eRST]; subst RST.
    pose proof (whredL_conv (LRU_ hST)) as cS; cbn in cS.
    refine (castReflSort _ _ (URedTy.redL hST) (URedTy.redR hST) cS _); [constructor|].
    intros; now eapply redtm_castUniv.
  - intros neA S RAS T RST.
    destruct neA as [N rA N' rA' eqN].
    assert (wN : whne N) by now eapply convneu_whne.
    destruct (invLREqL RAS (redtywf_red rA) (NeType wN)) as [neAS [_ eN]].
    assert (wS : whne (neRedTy.tyR neAS)).
    { destruct neAS as [M rM M' rM' eqM]; cbn in *; eapply convneu_whne; now symmetry. }
    destruct (invLREqL RST (redtywf_red (neRedTy.redR neAS)) (NeType wS)) as [neST [eRST _]]; subst RST.
    exact (castReflNe neST).
  - intros ΠA ihd ihc S RAS T RST.
    pose proof (polyReflClassOfIH ΠA ihd ihc) as clsA.
    destruct (invLREqL RAS (redtywf_red (ParamRedTyPack.red (ParamRedTy.redL ΠA))) ProdType)
      as [ΠAS [_ eF eG _]]; cbn in eF, eG.
    destruct (invLREqL RST (redtywf_red (ParamRedTyPack.red (ParamRedTy.redR ΠAS))) ProdType)
      as [ΠST [eRST eF' eG' _]]; subst RST; cbn in eF', eG'.
    apply castReflPiCls.
    rewrite eF', eG'; apply (polyReflClassTransfer ΠAS); rewrite eF, eG; exact clsA.
  - intros h S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (NatRedTy.redL h)) NatType) as [hAS _].
    destruct (invLREqL RST (redtywf_red (NatRedTy.redR hAS)) NatType) as [hST eRST]; subst RST.
    pose proof (whredL_conv (LRNat_ l hST)) as cS; cbn in cS.
    refine (castReflSort _ _ (NatRedTy.redL hST) (NatRedTy.redR hST) cS _); [constructor|].
    intros; now eapply redtm_castNat.
  - intros h S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (EmptyRedTy.redL h)) EmptyType) as [hAS _].
    destruct (invLREqL RST (redtywf_red (EmptyRedTy.redR hAS)) EmptyType) as [hST eRST]; subst RST.
    pose proof (whredL_conv (LREmpty_ l hST)) as cS; cbn in cS.
    refine (castReflSort _ _ (EmptyRedTy.redL hST) (EmptyRedTy.redR hST) cS _); [constructor|].
    intros; now eapply redtm_castEmpty.
  - intros ΣA ihd ihc S RAS T RST.
    pose proof (polyReflClassOfIH ΣA ihd ihc) as clsA.
    destruct (invLREqL RAS (redtywf_red (ParamRedTyPack.red (ParamRedTy.redL ΣA))) SigType)
      as [ΣAS [_ eF eG _]]; cbn in eF, eG.
    destruct (invLREqL RST (redtywf_red (ParamRedTyPack.red (ParamRedTy.redR ΣAS))) SigType)
      as [ΣST [eRST eF' eG' _]]; subst RST; cbn in eF', eG'.
    apply castReflSigCls.
    rewrite eF', eG'; apply (polyReflClassTransfer ΣAS); rewrite eF, eG; exact clsA.
  - intros IA _ S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (IdRedTy.redL IA)) IdType) as [IAS _].
    destruct (invLREqL RST (redtywf_red (IdRedTy.redR IAS)) IdType) as [IST [eRST _ _ _]]; subst RST.
    exact (castReflIdCls IST).
  - intros ΣA ihd ihc S RAS T RST.
    pose proof (polyReflClassOfIH ΣA ihd ihc) as clsA.
    destruct (invLREqL RAS (redtywf_red (ParamRedTyPack.red (ParamRedTy.redL ΣA))) SigWType)
      as [ΣAS [_ eF eG _]]; cbn in eF, eG.
    destruct (invLREqL RST (redtywf_red (ParamRedTyPack.red (ParamRedTy.redR ΣAS))) SigWType)
      as [ΣST [eRST eF' eG' _]]; subst RST; cbn in eF', eG'.
    apply castReflSigWCls.
    rewrite eF', eG'; apply (polyReflClassTransfer ΣAS); rewrite eF, eG; exact clsA.
  - intros LA ihp S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (ListRedTy.redL LA)) ListType) as [LAS [_ eP]]; cbn in eP.
    destruct (invLREqL RST (redtywf_red (ListRedTy.redR LAS)) ListType) as [LST [eRST eP']];
      subst RST; cbn in eP'.
    apply castReflListCls.
    rewrite eP'; apply (castReflClass_trans (A := ListRedTy.parL LAS)).
    + rewrite eP; exact ihp.
    + exact (ListRedTy.parRed LAS).
  - intros h S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (PropRedTy.redL h)) PropSortType) as [hAS _].
    destruct (invLREqL RST (redtywf_red (PropRedTy.redR hAS)) PropSortType) as [hST eRST]; subst RST.
    pose proof (whredL_conv (LRPropSort_ l hST)) as cS; cbn in cS.
    refine (castReflSort _ _ (PropRedTy.redL hST) (PropRedTy.redR hST) cS _); [constructor|].
    intros; now eapply redtm_castProp.
  - intros h S RAS T RST.
    destruct (invLREqL RAS (redtywf_red (PrfRedTy.redL h)) PrfType) as [hAS _].
    destruct (invLREqL RST (redtywf_red (PrfRedTy.redR hAS)) PrfType) as [hST [eRST _]]; subst RST.
    exact (castReflPrf hST).
Qed.

(** The rule Cast-Refl in the logical relation. *)
Theorem castRefl {Γ l S T} (RST : [Γ ||-<l> S ≅ T]) : castReflStmt RST.
Proof. exact (castReflClassAll RST S (lrefl RST) T RST). Qed.

End CastReflAll.
