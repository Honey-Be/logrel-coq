(** * LogRel.GenericObsTyping: typing of the stage OB connectives and reducts in the generic
  typing interface.

  The reducts of [tEq], [tEqTy] and [tCast] are built from impredicatively encoded connectives
  and from proofs of equalities.  These lemmas type them from the typing rules of the generic
  interface alone (no substitution lemma is available there), so that the logical relation can
  type the reducts it computes.  Where a reduct mentions a substitution instance of a type family,
  the typing of that instance is a premise: the logical relation obtains it by reducibility. *)
From LogRel Require Import Utils Syntax.All GenericTyping.

Set Universe Polymorphism.

(** Substitution equations for the proof in the reduct of J on a Forded reflexivity proof
    ([idElimProof]); they are syntactic, used by the declarative typing and by the logical
    relation. *)
Ltac gobs_leaf := asimpl; rewrite ?rinstInst'_term; try reflexivity;
  eapply ext_term; intros [|[|n]]; cbn; unfold funcomp; cbn; asimpl; rewrite ?rinstInst'_term;
  reflexivity.

Lemma idElim_eqMot P r :
  P[scons r (scons (tRel 1) (↑ >> (↑ >> tRel)))] = P⟨upRen_term_term ↑⟩[r..].
Proof. gobs_leaf. Qed.

Lemma idElim_eqM A x Q P y :
  (tPall (tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0))) (tEqTy Q⟨↑⟩⟨↑⟩
    P[scons (tRefl A⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) (scons (tRel 1) (↑ >> (↑ >> tRel)))]))[y..]
  = tPall (tPrf (tEq A x y))
      (tEqTy Q⟨↑⟩ P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))]).
Proof. cbn; f_equal; [f_equal; f_equal; now rewrite shift_subst1|f_equal; gobs_leaf]. Qed.

Lemma idElim_eqP Q P A x y p :
  (tEqTy Q⟨↑⟩ P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))])[p..]
  = tEqTy Q P[(tRefl A x y p) .: y..].
Proof. cbn; f_equal; [apply shift_subst1|gobs_leaf]. Qed.

Lemma idElim_eqPr P r x : P[r .: x..]⟨↑⟩ = P[r⟨↑⟩ .: (x⟨↑⟩ .: (↑ >> tRel))].
Proof. gobs_leaf. Qed.

Lemma idElim_eqId A x a : (tId A⟨↑⟩ x⟨↑⟩ (tRel 0))⟨upRen_term_term ↑⟩[a..] = tId A⟨↑⟩ x⟨↑⟩ a.
Proof. cbn; f_equal; gobs_leaf. Qed.

Section GenericObsTyping.
  Context `{GenericTypingProperties}.

  Lemma gobs_wk1 {Γ A t T} : [Γ |- A] -> [Γ |- t : T] -> [Γ,, A |- t⟨↑⟩ : T⟨↑⟩].
  Proof.
    intros hA ht; rewrite <- (wk1_ren_on Γ A t), <- (wk1_ren_on Γ A T).
    apply ty_wk; [apply wfc_cons; [exact (wfc_wft hA)|exact hA]|exact ht].
  Qed.

  Lemma gobs_wkup1 {Γ A B t T} : [Γ |- A] -> [Γ |- B] -> [Γ,, B |- t : T] ->
    [Γ,, A,, B⟨↑⟩ |- t⟨upRen_term_term ↑⟩ : T⟨upRen_term_term ↑⟩].
  Proof.
    intros hA hB ht.
    assert (hΓA : [|- Γ,, A]) by (apply wfc_cons; [exact (wfc_wft hA)|exact hA]).
    assert (hc : [|- Γ,, A,, B⟨@wk1 Γ A⟩]) by (apply wfc_cons; [exact hΓA|exact (wft_wk _ hΓA hB)]).
    pose proof (ty_wk (wk_up B (@wk1 Γ A)) hc ht) as h.
    rewrite !wk_up_wk1_ren_on, wk1_ren_on in h; exact h.
  Qed.

  Lemma gobs_wft_up1 {Γ A B T} : [Γ |- A] -> [Γ |- B] -> [Γ,, B |- T] ->
    [Γ,, A,, B⟨↑⟩ |- T⟨upRen_term_term ↑⟩].
  Proof.
    intros hA hB hT.
    assert (hΓA : [|- Γ,, A]) by (apply wfc_cons; [exact (wfc_wft hA)|exact hA]).
    assert (hc : [|- Γ,, A,, B⟨@wk1 Γ A⟩]) by (apply wfc_cons; [exact hΓA|exact (wft_wk _ hΓA hB)]).
    pose proof (wft_wk (wk_up B (@wk1 Γ A)) hc hT) as h.
    rewrite !wk_up_wk1_ren_on, wk1_ren_on in h; exact h.
  Qed.

  Lemma gobs_wft_prf {Γ P} : [Γ |- P : tProp] -> [Γ |- tPrf P].
  Proof. intros; now eapply wft_term, ty_prf. Qed.

  Lemma gobs_prop_wk1 {Γ A P} : [Γ |- A] -> [Γ |- P : tProp] -> [Γ,, A |- P⟨↑⟩ : tProp].
  Proof. intros hA hP; exact (gobs_wk1 hA hP). Qed.

  Lemma gobs_rel0_prop {Γ} : [|- Γ] -> [Γ,, tProp |- tRel 0 : tProp].
  Proof. intros h; exact (ty_var0 (wft_propsort h)). Qed.

  Lemma gobs_pFalse {Γ} : [|- Γ] -> [Γ |- pFalse : tProp].
  Proof. intros h; exact (ty_pall (wft_propsort h) (gobs_rel0_prop h)). Qed.

  Lemma gobs_pImp {Γ P Q} : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pImp P Q : tProp].
  Proof.
    intros hP hQ; exact (ty_pall (gobs_wft_prf hP) (gobs_prop_wk1 (gobs_wft_prf hP) hQ)).
  Qed.

  Lemma gobs_pTrue {Γ} : [|- Γ] -> [Γ |- pTrue : tProp].
  Proof.
    intros h; pose proof (gobs_rel0_prop h) as hX.
    exact (ty_pall (wft_propsort h) (gobs_pImp hX hX)).
  Qed.

  Lemma gobs_pAnd {Γ P Q} : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pAnd P Q : tProp].
  Proof.
    intros hP hQ; pose proof (wfc_ty hP) as hΓ; pose proof (wft_propsort hΓ) as hp.
    pose proof (gobs_prop_wk1 hp hP) as hP1; pose proof (gobs_prop_wk1 hp hQ) as hQ1.
    pose proof (gobs_rel0_prop hΓ) as hX.
    exact (ty_pall hp (gobs_pImp (gobs_pImp hP1 (gobs_pImp hQ1 hX)) hX)).
  Qed.

  Lemma gobs_pIff {Γ P Q} : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- pIff P Q : tProp].
  Proof. intros hP hQ; exact (gobs_pAnd (gobs_pImp hP hQ) (gobs_pImp hQ hP)). Qed.

  Lemma gobs_papp_imp {Γ P Q f p} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- f : tPrf (pImp P Q)] -> [Γ |- p : tPrf P] -> [Γ |- tPapp f p : tPrf Q].
  Proof.
    intros hP hQ hf hp.
    pose proof (ty_papp (gobs_wft_prf hP) (gobs_prop_wk1 (gobs_wft_prf hP) hQ) hf hp) as h.
    rewrite shift_subst1 in h; exact h.
  Qed.

  Lemma gobs_plam_imp {Γ P Q t} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ,, tPrf P |- t : tPrf Q⟨↑⟩] -> [Γ |- tPlam (tPrf P) t : tPrf (pImp P Q)].
  Proof.
    intros hP hQ ht.
    exact (ty_plam (gobs_wft_prf hP) (gobs_prop_wk1 (gobs_wft_prf hP) hQ) ht).
  Qed.

  Lemma gobs_and_inst {Γ P Q R e} : [Γ |- P : tProp] -> [Γ |- Q : tProp] -> [Γ |- R : tProp] ->
    [Γ |- e : tPrf (pAnd P Q)] -> [Γ |- tPapp e R : tPrf (pImp (pImp P (pImp Q R)) R)].
  Proof.
    intros hP hQ hR he; pose proof (wfc_ty hP) as hΓ; pose proof (wft_propsort hΓ) as hp.
    pose proof (gobs_prop_wk1 hp hP) as hP1; pose proof (gobs_prop_wk1 hp hQ) as hQ1.
    pose proof (gobs_rel0_prop hΓ) as hX.
    pose proof (ty_papp hp (gobs_pImp (gobs_pImp hP1 (gobs_pImp hQ1 hX)) hX) he hR) as h1.
    rewrite !pImp_subst, !shift_subst1 in h1; exact h1.
  Qed.

  Lemma gobs_K {Γ P Q} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- tPlam (tPrf P) (tPlam (tPrf Q⟨↑⟩) (tRel 1)) : tPrf (pImp P (pImp Q P))].
  Proof.
    intros hP hQ; pose proof (gobs_wft_prf hP) as hP'.
    apply gobs_plam_imp; [exact hP|exact (gobs_pImp hQ hP)|]; rewrite pImp_ren.
    pose proof (gobs_prop_wk1 hP' hQ) as hQ1; pose proof (gobs_prop_wk1 hP' hP) as hP1.
    apply gobs_plam_imp; [exact hQ1|exact hP1|].
    exact (gobs_wk1 (gobs_wft_prf hQ1) (ty_var0 hP')).
  Qed.

  Lemma gobs_K2 {Γ P Q} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- tPlam (tPrf P) (tPlam (tPrf Q⟨↑⟩) (tRel 0)) : tPrf (pImp P (pImp Q Q))].
  Proof.
    intros hP hQ; pose proof (gobs_wft_prf hP) as hP'.
    apply gobs_plam_imp; [exact hP|exact (gobs_pImp hQ hQ)|]; rewrite pImp_ren.
    pose proof (gobs_prop_wk1 hP' hQ) as hQ1.
    apply gobs_plam_imp; [exact hQ1|exact hQ1|].
    exact (ty_var0 (gobs_wft_prf hQ1)).
  Qed.

  Lemma gobs_pFst {Γ P Q e} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- e : tPrf (pAnd P Q)] -> [Γ |- pFst P Q e : tPrf P].
  Proof.
    intros hP hQ he; unfold pFst.
    exact (gobs_papp_imp (gobs_pImp hP (gobs_pImp hQ hP)) hP
      (gobs_and_inst hP hQ hP he) (gobs_K hP hQ)).
  Qed.

  Lemma gobs_pSnd {Γ P Q e} : [Γ |- P : tProp] -> [Γ |- Q : tProp] ->
    [Γ |- e : tPrf (pAnd P Q)] -> [Γ |- pSnd P Q e : tPrf Q].
  Proof.
    intros hP hQ he; unfold pSnd.
    exact (gobs_papp_imp (gobs_pImp hP (gobs_pImp hQ hQ)) hQ
      (gobs_and_inst hP hQ hQ he) (gobs_K2 hP hQ)).
  Qed.

  (** Proofs of equalities. *)
  Lemma gobs_eqSym {Γ A a b e} : [Γ |- A] -> [Γ |- a : A] -> [Γ |- b : A] ->
    [Γ |- e : tPrf (tEq A a b)] -> [Γ |- eqSym A a b e : tPrf (tEq A b a)].
  Proof.
    intros hA ha hb he; unfold eqSym.
    assert (hP : [Γ,, A |- tEq A⟨↑⟩ (tRel 0) a⟨↑⟩ : tProp])
      by (apply ty_eq; [exact (wft_wk1 hA hA)|exact (ty_var0 hA)|exact (gobs_wk1 hA ha)]).
    assert (hd : [Γ |- tEqRefl A a : tPrf (tEq A⟨↑⟩ (tRel 0) a⟨↑⟩)[a..]])
      by (eapply typing_meta_conv; [now eapply ty_eqrefl|cbn; now rewrite !shift_subst1]).
    pose proof (ty_eqtransp hA ha hP hb he hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  Lemma gobs_eqTrans {Γ A a b c e1 e2} : [Γ |- A] -> [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- c : A] ->
    [Γ |- e1 : tPrf (tEq A a b)] -> [Γ |- e2 : tPrf (tEq A b c)] ->
    [Γ |- eqTrans A a b c e1 e2 : tPrf (tEq A a c)].
  Proof.
    intros hA ha hb hc he1 he2; unfold eqTrans.
    assert (hP : [Γ,, A |- tEq A⟨↑⟩ a⟨↑⟩ (tRel 0) : tProp])
      by (apply ty_eq; [exact (wft_wk1 hA hA)|exact (gobs_wk1 hA ha)|exact (ty_var0 hA)]).
    assert (hd : [Γ |- e1 : tPrf (tEq A⟨↑⟩ a⟨↑⟩ (tRel 0))[b..]])
      by (eapply typing_meta_conv; [exact he1|cbn; now rewrite !shift_subst1]).
    pose proof (ty_eqtransp hA hb hP hc he2 hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  (** [f] has one free variable, of type [A]; the typing of its instance at [a] is a premise. *)
  Lemma gobs_eqAp {Γ A B a b f e} : [Γ |- A] -> [Γ |- B] -> [Γ,, A |- f : B⟨↑⟩] ->
    [Γ |- f[a..] : B] ->
    [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- e : tPrf (tEq A a b)] ->
    [Γ |- eqAp A B a b f e : tPrf (tEq B f[a..] f[b..])].
  Proof.
    intros hA hB hf hfa ha hb he; unfold eqAp.
    assert (hP : [Γ,, A |- tEq B⟨↑⟩ f[a..]⟨↑⟩ f : tProp])
      by (apply ty_eq; [exact (wft_wk1 hA hB)|exact (gobs_wk1 hA hfa)|exact hf]).
    assert (hd : [Γ |- tEqRefl B f[a..] : tPrf (tEq B⟨↑⟩ f[a..]⟨↑⟩ f)[a..]])
      by (eapply typing_meta_conv; [now eapply ty_eqrefl|cbn; now rewrite !shift_subst1]).
    pose proof (ty_eqtransp hA ha hP hb he hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.

  (** [B] has one free variable, of type [A]; the typing of its instance at [a] is a premise. *)
  Lemma gobs_eqTyAp {Γ A a b B e} : [Γ |- A] -> [Γ,, A |- B] -> [Γ |- B[a..]] ->
    [Γ |- a : A] -> [Γ |- b : A] -> [Γ |- e : tPrf (tEq A a b)] ->
    [Γ |- eqTyAp A a b B e : tPrf (tEqTy B[a..] B[b..])].
  Proof.
    intros hA hB hBa ha hb he; unfold eqTyAp.
    assert (hP : [Γ,, A |- tEqTy B[a..]⟨↑⟩ B : tProp])
      by (apply ty_eqty; [exact (wft_wk1 hA hBa)|exact hB]).
    assert (hd : [Γ |- tEqTyRefl B[a..] : tPrf (tEqTy B[a..]⟨↑⟩ B)[a..]])
      by (eapply typing_meta_conv; [now eapply ty_eqtyrefl|cbn; now rewrite !shift_subst1]).
    pose proof (ty_eqtransp hA ha hP hb he hd) as h.
    eapply typing_meta_conv; [exact h|cbn; now rewrite !shift_subst1].
  Qed.


  (** The proof in the reduct of J on a Forded reflexivity proof, [idElimProof A x P y q], is a
      transport along [q] of a proposition over [z : A] that quantifies over the proofs of
      [Eq A x z].  The motive [P] is used at three substitution instances in extended contexts, and
      the transported proposition at [x] is converted to the proof of reflexivity by proof
      irrelevance (a conversion of the second side of [tEqTy]); without a substitution lemma
      these are premises, which the logical relation obtains from the reducibility of the motive
      at weakenings. *)
  Lemma gobs_idElimProof {Γ A x P y q} :
    [Γ |- A] -> [Γ |- x : A] -> [Γ |- y : A] -> [Γ |- q : tPrf (tEq A x y)] ->
    [Γ |- P[(reflAt A x) .: x..]] ->
    [Γ,, A,, tPrf (tEq A⟨↑⟩ x⟨↑⟩ (tRel 0)) |-
      P[scons (tRefl A⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1) (tRel 0)) (scons (tRel 1) (↑ >> (↑ >> tRel)))]] ->
    [Γ,, tPrf (tEq A x y) |- P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))]] ->
    [Γ,, tPrf (tEq A x x) |- tEqTy P[(reflAt A x) .: x..]⟨↑⟩ P[(reflAt A x) .: x..]⟨↑⟩
      ≅ tEqTy P[(reflAt A x) .: x..]⟨↑⟩ P[(tRefl A⟨↑⟩ x⟨↑⟩ x⟨↑⟩ (tRel 0)) .: (x⟨↑⟩ .: (↑ >> tRel))]
      : tProp] ->
    [Γ |- tPrf (tEq A x x) ≅ tPrf (tEq A x x)] ->
    [Γ |- idElimProof A x P y q : tPrf (tEqTy P[(reflAt A x) .: x..] P[(tRefl A x y q) .: y..])].
  Proof.
    intros hA hx hy hq hX hY hZ hc hcE.
    assert (hE1 : [Γ,, A |- tEq A⟨↑⟩ x⟨↑⟩ (tRel 0) : tProp])
      by exact (ty_eq (wft_wk1 hA hA) (gobs_wk1 hA hx) (ty_var0 hA)).
    pose proof (gobs_wft_prf hE1) as hP1.
    assert (hM : [Γ,, A |- idElimMotiveEq A x P : tProp]).
    { unfold idElimMotiveEq; apply ty_pall; [exact hP1|].
      apply ty_eqty; [|exact hY].
      exact (wft_wk1 hP1 (wft_wk1 hA hX)). }
    assert (hExx : [Γ |- tPrf (tEq A x x)]) by exact (gobs_wft_prf (ty_eq hA hx hx)).
    assert (hExy : [Γ |- tPrf (tEq A x y)]) by exact (gobs_wft_prf (ty_eq hA hx hy)).
    pose proof (wft_wk1 hExx hX) as hX1.
    pose proof (ty_plam hExx (ty_eqty hX1 hX1) (ty_eqtyrefl hX1)) as hd0.
    assert (hd : [Γ |- tPlam (tPrf (tEq A x x)) (tEqTyRefl P[(reflAt A x) .: x..]⟨↑⟩)
      : tPrf (idElimMotiveEq A x P)[x..]]).
    { eapply ty_conv; [exact hd0|].
      unfold idElimMotiveEq; rewrite idElim_eqM.
      apply convty_term, convtm_prf, convtm_pall; [exact hExx| |exact hc].
      exact hcE. }
    pose proof (ty_eqtransp hA hx hM hy hq hd) as ht.
    assert (eM : (idElimMotiveEq A x P)[y..] = tPall (tPrf (tEq A x y))
      (tEqTy P[(reflAt A x) .: x..]⟨↑⟩ P[(tRefl A⟨↑⟩ x⟨↑⟩ y⟨↑⟩ (tRel 0)) .: (y⟨↑⟩ .: (↑ >> tRel))]))
      by (unfold idElimMotiveEq; apply idElim_eqM).
    rewrite eM in ht.
    pose proof (ty_papp hExy (ty_eqty (wft_wk1 hExy hX) hZ) ht hq) as h.
    rewrite idElim_eqP in h; exact h.
  Qed.

End GenericObsTyping.
