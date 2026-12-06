(** * Stage J7: theorems behind two design decisions of J

    1. Data are not transported along equalities in [Prop] (Rocq's default for [SProp];
       data move along the relevant [Id]).  [K_from_iota]: by definitional proof
       irrelevance, a function into data gives convertible results on any two proofs of the
       same proposition.  So a computation rule for a data transport on the reflexivity
       proof ([ι]) would hold for every proof of [x = x], also for a hypothesis, which is a
       neutral term: that is the K rule.  Its reduction would fire on a neutral proof when
       the endpoints are convertible, so reduction would depend on conversion; the fork's
       reduction is untyped.  [KLoop.v] shows what that rule does together with proofs
       that compute (as in Rocq): a well-typed term without weak-head normal form.  In J
       proofs do not compute (a proof application is a weak-head normal form, [whnf_tPapp]).
       Stage OB changes this decision to "data move along equalities in [Prop] only by the
       type-directed [tCast]": a cast reduces on the heads of its two types, never on its
       proof, and its rule on convertible types (Cast-Refl, [cast A A e t ≡ t]) is a typed
       conversion rule, not a reduction, which avoids the problem above.

    2. Consistency of J is proved in J's own truth model, not transferred from the
       lightweight system [DTTProp] of stages A–I by erasing the type annotations: J has η
       for Π and Σ ([eta_refl_typed], [sp_refl_typed] type [refl] at
       [Id (ℕ → ℕ) f (λx. f x)] and [Id (ℕ × ℕ) p (fst p, snd p)]), while [DTTProp] has no
       η ([GradeE.DTTPropEta.eta_refl_untypable], [sp_refl_untypable]: the erased
       judgments are not derivable there).  [translation_eta], [translation_sp]: any
       translation that commutes with variables, [λ], application, pairs and projections
       and sends J's conversion into a relation identifies [λx. f x] with [f] and
       [(fst p, snd p)] with [p]; [DTTProp]'s conversion does not
       ([GradeE.DTTPropEta.eta_not_conv], [sp_not_conv]). *)
From LogRel Require Import Utils Syntax.All DeclarativeTyping GenericTyping.
From LogRel.TypingProperties Require Import PropertiesDefinition DeclarativeProperties.
From LogRel.PropLogic Require Import Connectives Rules.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** The K rule from a computation rule on reflexivity *)

Theorem K_from_iota Γ g P T d e r v : [Γ |- P : tProp] ->
  [Γ |- d : tProd g (tPrf P) T⟨↑⟩] -> [Γ |- e : tPrf P] -> [Γ |- r : tPrf P] ->
  [Γ |- tApp g d r ≅ v : T] -> [Γ |- tApp g d e ≅ v : T].
Proof.
  intros hP hd he hr h.
  pose proof (TermAppCong (TermRefl hd) (prov_irr _ _ _ _ hP he hr)) as c.
  rewrite shift_subst1 in c; exact (TermTrans c h).
Qed.

(** The instance at a hypothesis: in [Γ,, Prf (x = x)], the hypothesis [tRel 0] is a neutral
    proof, and the computation rule on [r] holds at it. *)
Corollary K_at_hypothesis Γ g A x T d r v :
  [Γ |- A] -> [Γ |- x : A] -> [Γ |- T] ->
  [Γ |- d : tProd g (tPrf (pEq A x x)) T⟨↑⟩] -> [Γ |- r : tPrf (pEq A x x)] ->
  [Γ |- tApp g d r ≅ v : T] ->
  [Γ,, tPrf (pEq A x x) |- tApp g d⟨↑⟩ (tRel 0) ≅ v⟨↑⟩ : T⟨↑⟩].
Proof.
  intros hA hx hT hd hr h.
  pose proof (ty_pEq _ _ _ _ hA hx hx) as hE; pose proof (wfTypePrf hE) as hE'.
  pose proof (conv_wk1 _ _ _ _ _ hE' h) as h1; cbn in h1.
  pose proof (ty_wk1 _ _ _ _ hE' hd) as hd1; rewrite arr_ren1 in hd1.
  pose proof (ty_wk1 _ _ _ _ hE' hr) as hr1.
  pose proof (ty_var0 hE') as he.
  refine (K_from_iota _ g (pEq A x x)⟨↑⟩ T⟨↑⟩ d⟨↑⟩ (tRel 0) r⟨↑⟩ v⟨↑⟩ (ty_prop_wk1 _ _ _ hE' hE) _ he hr1 h1).
  exact hd1.
Qed.

(** ** η in J, and translations *)

Lemma wf_ctx1 A : [|- ε,, A] -> [ε,, A |- tRel 0 : A⟨↑⟩].
Proof. intros h; inversion h; subst; now apply ty_var0. Qed.

Lemma wft_nat_nat_prod g : [ε |- tProd g tNat tNat].
Proof.
  pose proof (wfTypeNat (Γ := ε) wfc_nil) as hN.
  exact (wfTypeProd hN (wfTypeNat (wfc_cons wfc_nil hN))).
Qed.

Lemma wft_nat_nat_sig g : [ε |- tSig g tNat tNat].
Proof.
  pose proof (wfTypeNat (Γ := ε) wfc_nil) as hN.
  exact (wfTypeSig hN (wfTypeNat (wfc_cons wfc_nil hN))).
Qed.

Theorem eta_conv g :
  [ε,, tProd g tNat tNat |- tLambda g tNat (tApp g (tRel 1) (tRel 0)) ≅ tRel 0 : tProd g tNat tNat].
Proof. exact (TermFunEta (ty_var0 (wft_nat_nat_prod g))). Qed.

Theorem sp_conv g :
  [ε,, tSig g tNat tNat |- tPair g tNat tNat (tFst g (tRel 0)) (tSnd g (tRel 0)) ≅ tRel 0 : tSig g tNat tNat].
Proof. exact (TermPairEta (ty_var0 (wft_nat_nat_sig g))). Qed.

Theorem eta_refl_typed g :
  [ε,, tProd g tNat tNat |- tRefl (tProd g tNat tNat) (tRel 0) (tRel 0) (tEqRefl (tProd g tNat tNat) (tRel 0)) :
     tId (tProd g tNat tNat) (tRel 0) (tLambda g tNat (tApp g (tRel 1) (tRel 0)))].
Proof.
  pose proof (wft_nat_nat_prod g) as hK.
  pose proof (wft_wk1 hK hK) as hK1; pose proof (ty_var0 hK) as h0.
  exact (wfTermConv (wfTermRefl hK1 h0 h0 (wfTermEqRefl hK1 h0)) (TypeIdCong (TypeRefl hK1) (TermRefl h0) (TermSym (eta_conv g)))).
Qed.

Theorem sp_refl_typed g :
  [ε,, tSig g tNat tNat |- tRefl (tSig g tNat tNat) (tRel 0) (tRel 0) (tEqRefl (tSig g tNat tNat) (tRel 0)) :
     tId (tSig g tNat tNat) (tRel 0) (tPair g tNat tNat (tFst g (tRel 0)) (tSnd g (tRel 0)))].
Proof.
  pose proof (wft_nat_nat_sig g) as hK.
  pose proof (wft_wk1 hK hK) as hK1; pose proof (ty_var0 hK) as h0.
  exact (wfTermConv (wfTermRefl hK1 h0 h0 (wfTermEqRefl hK1 h0)) (TypeIdCong (TypeRefl hK1) (TermRefl h0) (TermSym (sp_conv g)))).
Qed.

Section Translation.
  Variables (L : Type) (lvar : nat -> L) (llam : grade -> L -> L) (lapp : grade -> L -> L -> L)
    (lpair : grade -> L -> L -> L) (lfst lsnd : grade -> L -> L)
    (lconv : L -> L -> Prop) (tr : term -> L).
  Hypotheses (tr_rel : forall n, tr (tRel n) = lvar n)
    (tr_lam : forall g A t, tr (tLambda g A t) = llam g (tr t))
    (tr_app : forall g f a, tr (tApp g f a) = lapp g (tr f) (tr a))
    (tr_pair : forall g A B a b, tr (tPair g A B a b) = lpair g (tr a) (tr b))
    (tr_fst : forall g p, tr (tFst g p) = lfst g (tr p))
    (tr_snd : forall g p, tr (tSnd g p) = lsnd g (tr p))
    (tr_conv : forall Γ A t u, [Γ |- t ≅ u : A] -> lconv (tr t) (tr u)).

  Theorem translation_eta g : lconv (llam g (lapp g (lvar 1) (lvar 0))) (lvar 0).
  Proof.
    pose proof (tr_conv _ _ _ _ (eta_conv g)) as h.
    rewrite tr_lam, tr_app, !tr_rel in h; exact h.
  Qed.

  Theorem translation_sp g : lconv (lpair g (lfst g (lvar 0)) (lsnd g (lvar 0))) (lvar 0).
  Proof.
    pose proof (tr_conv _ _ _ _ (sp_conv g)) as h.
    rewrite tr_pair, tr_fst, tr_snd, !tr_rel in h; exact h.
  Qed.
End Translation.

Print Assumptions K_from_iota.
Print Assumptions K_at_hypothesis.
Print Assumptions eta_refl_typed.
Print Assumptions sp_refl_typed.
Print Assumptions translation_eta.
Print Assumptions translation_sp.
