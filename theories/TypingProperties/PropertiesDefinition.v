(** * LogRel.TypingProperties.PropertiesDefinition: the high-level, abstract properties of conversion and typing, that we obtain as consequences of the logical relation. *)
From Stdlib Require Import CRelationClasses ssrbool.
From LogRel Require Import Utils Syntax.All GenericTyping NormalisationDefinition.

Section Properties.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta} `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** Typing is stable by substitution *) 
  Class TypingSubst :=
  {
    ty_subst {Γ Δ σ A} :
      [|- Δ] -> [Δ |-s σ : Γ] ->
      [Γ |- A] -> [Δ |- A[σ]];
    tm_subst {Γ Δ σ A t} :
      [|- Δ] -> [Δ |-s σ : Γ] ->
      [Γ |- t : A] -> [Δ |- t[σ] : A[σ]];
    ty_conv_subst {Γ Δ σ σ' A B} :
      [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] ->
      [Γ |- A ≅ B] -> [Δ |- A[σ] ≅ B[σ']];
    tm_conv_subst {Γ Δ σ σ' A t u} :
      [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] ->
      [Γ |- t ≅ u : A] -> [Δ |- t[σ] ≅ u[σ'] : A[σ]] ;
  }.

  Class Strengthening :=
  {
  ty_str {Γ Δ A} (ρ : Γ ≤ Δ) :
    [|- Δ] ->
    [Γ |- A⟨ρ⟩] -> [Δ |- A];
  tm_str {Γ Δ A t} (ρ : Γ ≤ Δ) :
    [|- Δ] ->
    [Γ |- t⟨ρ⟩ : A⟨ρ⟩] -> [Δ |- t : A];
  ty_conv_str {Γ Δ A B} (ρ : Γ ≤ Δ) :
    [|- Δ] ->
    [Γ |- A⟨ρ⟩ ≅ B⟨ρ⟩] -> [Δ |- A ≅ B];
  tm_conv_str {Γ Δ A t u} (ρ : Γ ≤ Δ) :
    [|- Δ] ->
    [Γ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩] -> [Δ |- t ≅ u : A] ;
  }.

  (** Reduction is complete for type conversion: if a
    type is convertible to a whnf, then it also reduces
    to a whnf. *)
  Class TypeReductionComplete :=
  {
    red_ty_complete_l (Γ : context) (T T' : term) :
      isType T ->
      [Γ |- T ≅ T'] ->
      ∑ T'', [Γ |- T' ⤳* T''] × isType T'' ;

    red_ty_complete_r (Γ : context) (T T' : term) :
      isType T' ->
      [Γ |- T ≅ T'] ->
      ∑ T'', [Γ |- T ⤳* T''] × isType T'' ;
  }.

  Definition type_hd_view (Γ : context) {T T' : term}
    (nfT : isType T) (nfT' : isType T') : Type :=

    match nfT, nfT' with
      | @UnivType s, @UnivType s' => s = s'
      | @ProdType gr A B, @ProdType gr' A' B' => [× gr' = gr, [Γ |- A' ≅ A] & [Γ,, A' |- B ≅ B']]
      | NatType, NatType => True
      | EmptyType, EmptyType => True
      | NeType _, NeType _ => [Γ |- T ≅ T' : U]
      | @SigType gr A B, @SigType gr' A' B' => [× gr = gr', [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']]
      | @IdType A x y, @IdType A' x' y' => [× [Γ |- A ≅ A'], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]]
      | @SigWType gr A B, @SigWType gr' A' B' => [× gr = gr', [Γ |- A ≅ A'] & [Γ,, A |- B ≅ B']]
      | @ListType A, @ListType A' => [Γ |- A ≅ A']
      | PropSortType, PropSortType => True
      | @PrfType P, @PrfType P' => [Γ |- P ≅ P' : tProp]
      | _, _ => False
    end.

  (** Type constructors injectivity/no-confusion: two
  convertible whnf types must be the same head constructor,
  with convertible arguments. *)

  Class TypeConstructorsInj :=
  {
   ty_conv_inj (Γ : context) (T T' : term)
    (nfT : isType T) (nfT' : isType T') :
    [Γ |- T ≅ T'] ->
    type_hd_view Γ nfT nfT'
  }.

  (** Similar notions for term constructors at positive types. *)

  Definition univ_hd_view (Γ : context) {T T' : term} (nfT : isType T) (nfT' : isType T') : Type :=
    match nfT, nfT' with
      | @UnivType s, @UnivType s' => False
      | @ProdType gr A B, @ProdType gr' A' B' => [× gr' = gr, [Γ |- A' ≅ A : U] & [Γ,, A' |- B ≅ B' : U]]
      | NatType, NatType => True
      | EmptyType, EmptyType => True
      | NeType _, NeType _ => [Γ |- T ≅ T' : U]
      | @SigType gr A B, @SigType gr' A' B' => [× gr = gr', [Γ |- A ≅ A' : U] & [Γ,, A |- B ≅ B' : U]]

      | @IdType A x y, @IdType A' x' y' => [× [Γ |- A ≅ A' : U], [Γ |- x ≅ x' : A] & [Γ |- y ≅ y' : A]]
      | @SigWType gr A B, @SigWType gr' A' B' => [× gr = gr', [Γ |- A ≅ A' : U] & [Γ,, A |- B ≅ B' : U]]
      | @ListType A, @ListType A' => [Γ |- A ≅ A' : U]
      | @PrfType P, @PrfType P' => [Γ |- P ≅ P' : tProp]
      | _, _ => False
    end.

  Lemma univ_hd_view_irr {Γ T0 T0' T1 T1'}
    (nfT0 : isType T0) (nfT0' : isType T0') (nfT1 : isType T1) (nfT1' : isType T1') :
    T0 = T1 -> T0' = T1' -> univ_hd_view Γ nfT0 nfT0' -> univ_hd_view Γ nfT1 nfT1'.
  Proof.
    intros ??.
    enough (h : univ_hd_view Γ nfT0 nfT0' = univ_hd_view Γ nfT1 nfT1')
    by now rewrite h.
    subst; f_equal; apply isType_uniq.
  Qed.

  Definition nat_hd_view (Γ : context) {t t' : term} (nft : isNat t) (nft' : isNat t') : Type :=
  match nft, nft' with
    | ZeroNat, ZeroNat => True
    | @SuccNat u, @SuccNat u' => [Γ |- u ≅ u' : tNat]
    | NeNat _, NeNat _ => [Γ |- t ≅ t' : tNat ]
    | _, _ => False
  end.

  Lemma nat_hd_view_irr {Γ t0 t0' t1 t1'}
    (nft0 : isNat t0) (nft0' : isNat t0') (nft1 : isNat t1) (nft1' : isNat t1') :
    t0 = t1 -> t0' = t1' -> nat_hd_view Γ nft0 nft0' -> nat_hd_view Γ nft1 nft1'.
  Proof.
    intros ??.
    enough (h : nat_hd_view Γ nft0 nft0' = nat_hd_view Γ nft1 nft1')
    by now rewrite h.
    subst; f_equal; apply isNat_uniq.
  Qed.


  Definition id_hd_view (Γ : context) (A x x' : term) {t t' : term} (nft : isId t) (nft' : isId t') : Type :=
    match nft, nft' with
      (** Stage OB: the proofs carried by Forded reflexivities are irrelevant. *)
      | @ReflId A a b _, @ReflId A' a' b' _ => [× [Γ |- A ≅ A'], [Γ |- a ≅ a' : A] & [Γ |- b ≅ b' : A]]
      | NeId _, NeId _ => [Γ |- t ≅ t' : tId A x x']
      | _, _ => False
    end.

  Lemma id_hd_view_irr {Γ A x y t0 t0' t1 t1'}
    (nft0 : isId t0) (nft0' : isId t0') (nft1 : isId t1) (nft1' : isId t1') :
    t0 = t1 -> t0' = t1' -> id_hd_view Γ A x y nft0 nft0' -> id_hd_view Γ A x y nft1 nft1'.
  Proof.
    intros ??.
    enough (h : id_hd_view Γ A x y nft0 nft0' = id_hd_view Γ A x y nft1 nft1')
    by now rewrite h.
    subst; f_equal; apply isId_uniq.
  Qed.


  (** Weak pairs: the annotations of each pair are convertible (as Σ types) to the type at which
      the pairs are compared, and the components are convertible. *)
  Definition pairW_hd_view (Γ : context) (gr : grade) (A B : term) {t t' : term}
    (nft : isPairW t) (nft' : isPairW t') : Type :=
    match nft, nft' with
      | @PairWPairW gr0 A0 B0 a b, @PairWPairW gr1 A1 B1 a' b' =>
        [× gr0 = gr, gr1 = gr,
          [Γ |- tSigW gr A B ≅ tSigW gr A0 B0],
          [Γ |- tSigW gr A B ≅ tSigW gr A1 B1],
          [Γ |- a ≅ a' : A] &
          [Γ |- b ≅ b' : B[a..]]]
      | NePairW _, NePairW _ => [Γ |- t ≅ t' : tSigW gr A B]
      | _, _ => False
    end.

  Lemma pairW_hd_view_irr {Γ gr A B t0 t0' t1 t1'}
    (nft0 : isPairW t0) (nft0' : isPairW t0') (nft1 : isPairW t1) (nft1' : isPairW t1') :
    t0 = t1 -> t0' = t1' -> pairW_hd_view Γ gr A B nft0 nft0' -> pairW_hd_view Γ gr A B nft1 nft1'.
  Proof.
    intros ??.
    enough (h : pairW_hd_view Γ gr A B nft0 nft0' = pairW_hd_view Γ gr A B nft1 nft1')
    by now rewrite h.
    subst; f_equal; apply isPairW_uniq.
  Qed.

  (** Lists: the annotations of [nil]/[cons] are convertible to the parameter of the list type
      at which they are compared, and the components are convertible. *)
  Definition list_hd_view (Γ : context) (A : term) {t t' : term}
    (nft : isList t) (nft' : isList t') : Type :=
    match nft, nft' with
      | @NilList A0, @NilList A1 => [Γ |- A ≅ A0] × [Γ |- A ≅ A1]
      | @ConsList A0 hd tl, @ConsList A1 hd' tl' =>
        [× [Γ |- A ≅ A0], [Γ |- A ≅ A1], [Γ |- hd ≅ hd' : A] & [Γ |- tl ≅ tl' : tList A]]
      | NeList _, NeList _ => [Γ |- t ≅ t' : tList A]
      | _, _ => False
    end.

  Lemma list_hd_view_irr {Γ A t0 t0' t1 t1'}
    (nft0 : isList t0) (nft0' : isList t0') (nft1 : isList t1) (nft1' : isList t1') :
    t0 = t1 -> t0' = t1' -> list_hd_view Γ A nft0 nft0' -> list_hd_view Γ A nft1 nft1'.
  Proof.
    intros ??.
    enough (h : list_hd_view Γ A nft0 nft0' = list_hd_view Γ A nft1 nft1')
    by now rewrite h.
    subst; f_equal; apply isList_uniq.
  Qed.

  (** Stage J: weak-head normal propositions. *)
  Definition prop_hd_view (Γ : context) {t t' : term}
    (nft : isProp t) (nft' : isProp t') : Type :=
    match nft, nft' with
      | @PallProp A B, @PallProp A' B' => [Γ |- A ≅ A'] × [Γ,, A |- B ≅ B' : tProp]
      | NeProp _, NeProp _ => [Γ |- t ≅ t' : tProp]
      | _, _ => False
    end.

  Lemma prop_hd_view_irr {Γ t0 t0' t1 t1'}
    (nft0 : isProp t0) (nft0' : isProp t0') (nft1 : isProp t1) (nft1' : isProp t1') :
    t0 = t1 -> t0' = t1' -> prop_hd_view Γ nft0 nft0' -> prop_hd_view Γ nft1 nft1'.
  Proof.
    intros ??.
    enough (h : prop_hd_view Γ nft0 nft0' = prop_hd_view Γ nft1 nft1')
    by now rewrite h.
    subst; f_equal; apply isProp_uniq.
  Qed.

  Class TermConstructorsInj :=
  {
    univ_conv_inj (Γ : context) (T T' : term)
      (nfT : isType T) (nfT' : isType T') :
      [Γ |- T ≅ T' : U] ->
      univ_hd_view Γ nfT nfT' ;

    nat_conv_inj (Γ : context) (t t' : term)
      (nft : isNat t) (nft' : isNat t') :
      [Γ |- t ≅ t' : tNat] ->
      nat_hd_view Γ nft nft' ;

    (* empty_conv_inj (Γ : context) (t t' : term) :
      whne t -> whne t' ->
      [Γ |- t ≅ t' : tEmpty] ->
      [Γ |- t ~ t' : tEmpty] ; *)

    id_conv_inj (Γ : context) (A x y t t' : term)
      (nft : isId t) (nft' : isId t') :
      [Γ |- t ≅ t' : tId A x y] ->
      id_hd_view Γ A x y nft nft' ;

    pairW_conv_inj (Γ : context) (gr : grade) (A B t t' : term)
      (nft : isPairW t) (nft' : isPairW t') :
      [Γ |- t ≅ t' : tSigW gr A B] ->
      pairW_hd_view Γ gr A B nft nft' ;

    list_conv_inj (Γ : context) (A t t' : term)
      (nft : isList t) (nft' : isList t') :
      [Γ |- t ≅ t' : tList A] ->
      list_hd_view Γ A nft nft' ;

    (* neu_conv_inj (Γ : context) (A t t' : term) :
      whne A -> whne t -> whne t' ->
      [Γ |- t ≅ t' : A] ->
      [Γ |- t ~ t' : A] *)
  }.

  (** Stage J: injectivity of the proposition formers. The logical relation never decodes a
    proposition as a set of proofs, but the reducibility of two convertible propositions records
    their head shape, and for two quantifications the conversion of the domains and of the bodies
    ([PropNfEq]); [LogRelConsequences._prop_conv_inj] derives this class from it. *)
  Class PropConstructorsInj :=
  {
    prop_conv_inj (Γ : context) (t t' : term)
      (nft : isProp t) (nft' : isProp t') :
      [Γ |- t ≅ t' : tProp] ->
      prop_hd_view Γ nft nft'
  }.

  (** Completeness of neutral conversion, at positive types or at all types *)

  Class ConvNeutralConvPos :=
  {
    conv_neu_conv_p Γ T n n' :
      whne n -> whne n' -> isPosType T ->
      [Γ |- n ≅ n' : T] ->
      [Γ |- n ~ n' : T]
  }.

  Class ConvNeutralConv :=
  {
    conv_neu_conv Γ T n n' :
      whne n -> whne n' ->
      [Γ |- n ≅ n' : T] ->
      [Γ |- n ~ n' : T]
  }.

  (** Injectivity of neutral destructors *)

  Definition ne_view_base (Γ : context) (T : term) {n n' : term} (ne : whne n) (ne' : whne n') : Type :=
  match ne, ne' with
    | @whne_tRel v, @whne_tRel v' => ∑ T', [× v' = v, in_ctx Γ v T' & [Γ |- T' ≅ T] ]
    | @whne_tApp gr t u _, @whne_tApp gr' t' u' _ => ∑ A B, [× gr' = gr, [Γ |- t ≅ t' : tProd gr A B], [Γ |- u ≅ u' : A] & [Γ |- B[u..] ≅ T]]
    | @whne_tNatElim gp gq P hz hs n _, @whne_tNatElim gp' gq' P' hz' hs' n' _ =>
      [× gp' = gp, gq' = gq, [Γ |- n ≅ n' : tNat],
        [Γ ,, tNat |- P ≅ P'],
        [Γ |- hz ≅ hz' : P[tZero..]],
        [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] &
        [Γ |- P[n..] ≅ T]]

    | @whne_tEmptyElim P e _, @whne_tEmptyElim P' e' _ =>
      [× [Γ ,, tEmpty |- P ≅ P'],
        [Γ |- e ≅ e' : tEmpty] &
        [Γ |- P[e..] ≅ T]]
        
    | @whne_tFst gr p _, @whne_tFst gr' p' _ => ∑ A B, [× gr' = gr, [Γ |- p ≅ p' : tSig gr A B] & [Γ |- A ≅ T]]
    | @whne_tSnd gr p _, @whne_tSnd gr' p' _ => ∑ A B, [× gr' = gr, [Γ |- p ≅ p' : tSig gr A B] & [Γ |- B[(tFst gr p)..] ≅ T]]

    | @whne_tIdElim A x P hr y e _, @whne_tIdElim A' x' P' hr' y' e' _ =>
      [× [Γ |- A ≅ A'],
        [Γ |- x ≅ x' : A],
        [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'],
        [Γ |- hr ≅ hr' : P[(reflAt A x) .: x..]],
        [Γ |- y ≅ y' : A],
        [Γ |- e ≅ e' : tId A x y] &
        [Γ |- P[e .: y..] ≅ T]]
    | @whne_tProdRec r gr C n u _, @whne_tProdRec r' gr' C' n' u' _ =>
      ∑ A B, [× r' = r, gr' = gr,
        [Γ,, tSigW gr A B |- C ≅ C'],
        [Γ |- n ≅ n' : tSigW gr A B],
        [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] &
        [Γ |- C[n..] ≅ T]]
    | @whne_tListElim gp gq gr A P hn hc n _, @whne_tListElim gp' gq' gr' A' P' hn' hc' n' _ =>
      [× gp' = gp, gq' = gq, gr' = gr,
        [Γ |- A ≅ A'],
        [Γ,, tList A |- P ≅ P'],
        [Γ |- hn ≅ hn' : P[(tNil A)..]],
        [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P],
        [Γ |- n ≅ n' : tList A] &
        [Γ |- P[n..] ≅ T]]
    | @whne_tPAbsurd A e, @whne_tPAbsurd A' e' =>
      [× [Γ |- A ≅ A'],
        [Γ |- e : tPrf pFalse],
        [Γ |- e' : tPrf pFalse] &
        [Γ |- A ≅ T]]
    (** Stage OB: stuck equalities, as in the strong declarative neutral comparison. *)
    | @whne_tEq A a b _, @whne_tEq A' a' b' _ =>
      [× [Γ |- A ≅ A' : U], [Γ |- a ≅ a' : A], [Γ |- b ≅ b' : A] & [Γ |- tProp ≅ T]]
    | @whne_tEqNatL a b _, @whne_tEqNatL a' b' _ =>
      [× [Γ |- a ≅ a' : tNat], [Γ |- b ≅ b' : tNat] & [Γ |- tProp ≅ T]]
    | @whne_tEqNatZeroR b _, @whne_tEqNatZeroR b' _ =>
      [Γ |- b ≅ b' : tNat] × [Γ |- tProp ≅ T]
    | @whne_tEqNatSuccR m b _, @whne_tEqNatSuccR m' b' _ =>
      [× [Γ |- m ≅ m' : tNat], [Γ |- b ≅ b' : tNat] & [Γ |- tProp ≅ T]]
    | @whne_tEqListL A a b _, @whne_tEqListL A' a' b' _ =>
      [× [Γ |- tList A ≅ tList A'], [Γ |- a ≅ a' : tList A], [Γ |- b ≅ b' : tList A]
        & [Γ |- tProp ≅ T]]
    | @whne_tEqListNilR A A0 b _, @whne_tEqListNilR A' A0' b' _ =>
      [× [Γ |- tList A ≅ tList A'], [Γ |- tNil A0 ≅ tNil A0' : tList A], [Γ |- b ≅ b' : tList A]
        & [Γ |- tProp ≅ T]]
    | @whne_tEqListConsR A A0 h t b _, @whne_tEqListConsR A' A0' h' t' b' _ =>
      [× [Γ |- tList A ≅ tList A'], [Γ |- tCons A0 h t ≅ tCons A0' h' t' : tList A],
        [Γ |- b ≅ b' : tList A] & [Γ |- tProp ≅ T]]
    | @whne_tEqSigWL gr A B a b _, @whne_tEqSigWL gr' A' B' a' b' _ =>
      [× gr' = gr, [Γ |- tSigW gr A B ≅ tSigW gr A' B'], [Γ |- a ≅ a' : tSigW gr A B],
        [Γ |- b ≅ b' : tSigW gr A B] & [Γ |- tProp ≅ T]]
    | @whne_tEqSigWR gr A B g0 A0 B0 a1 a2 b _, @whne_tEqSigWR gr' A' B' g0' A0' B0' a1' a2' b' _ =>
      [× gr' = gr, [Γ |- tSigW gr A B ≅ tSigW gr A' B'],
        [Γ |- tPairW g0 A0 B0 a1 a2 ≅ tPairW g0' A0' B0' a1' a2' : tSigW gr A B],
        [Γ |- b ≅ b' : tSigW gr A B] & [Γ |- tProp ≅ T]]
    | @whne_tEqTyL A B _, @whne_tEqTyL A' B' _ =>
      [× [Γ |- A ≅ A' : U], [Γ |- B ≅ B'] & [Γ |- tProp ≅ T]]
    | @whne_tEqTyR A B _ _, @whne_tEqTyR A' B' _ _ =>
      [× [Γ |- A ≅ A'], [Γ |- B ≅ B' : U] & [Γ |- tProp ≅ T]]
    | _, _ => False
  end.

  (** Stage OB: a stuck cast is compared with any neutral up to Cast-Refl (CICobs, section 5):
    either both sides are casts with convertible components, or a cast on either side is between
    convertible types and its argument is convertible to the other side. *)
  Definition cast_cong_view (Γ : context) (T A B e t A' B' e' t' : term) : Type :=
    [× [Γ |- A ≅ A'], [Γ |- B ≅ B'], [Γ |- e : tPrf (tEqTy A B)], [Γ |- e' : tPrf (tEqTy A' B')],
      [Γ |- t ≅ t' : A] & [Γ |- B ≅ T]].

  Definition cast_refl_view (Γ : context) (T A B e t u : term) : Type :=
    [× [Γ |- A ≅ B], [Γ |- e : tPrf (tEqTy A B)], [Γ |- t ≅ u : A] & [Γ |- B ≅ T]].

  Definition ne_view (Γ : context) (T : term) {n n' : term} (ne : whne n) (ne' : whne n') : Type :=
    match n, n' with
    | tCast A B e t, tCast A' B' e' t' =>
      cast_cong_view Γ T A B e t A' B' e' t' + cast_refl_view Γ T A B e t n' +
        cast_refl_view Γ T A' B' e' t' n
    | tCast A B e t, _ => cast_refl_view Γ T A B e t n'
    | _, tCast A' B' e' t' => cast_refl_view Γ T A' B' e' t' n
    | _, _ => ne_view_base Γ T ne ne'
    end.

  Class NeutralInj :=
  {
    neu_inj (Γ : context) (T t t' : term)
    (net : whne t) (net' : whne t') :
    [Γ |- t ≅ t' : T] ->
    ne_view Γ T net net'
  }.

  (** ** Normalisation *)

  Class Normalisation :=
  {
    tm_norm {Γ A t} : [Γ |- t : A] -> normalising t ;
    ty_norm {Γ A} : [Γ |- A] -> normalising A ;
  }.

  Class DeepNormalisation :=
  {
    tm_dnorm {Γ A t} : [Γ |- t : A] -> dnorm_tm Γ A t ;
    ty_dnorm {Γ A} : [Γ |- A] -> dnorm_ty Γ A ;
  }.

  (** ** Consistency of the impredicative propositions (stage J) *)

  (** A closed proof of ⊥ would give, through [tPAbsurd], a closed neutral at every type. Proofs
    are never computed with, so this cannot come from normalisation: it is established separately,
    by a truth model in which propositions denote Rocq propositions. *)
  Class PropConsistency :=
  {
    prop_consistency {e} : [ε |- e : tPrf pFalse] -> False
  }.

  Context `{ta' : tag}
    `{!WfContext ta'} `{!WfType ta'} `{!Typing ta'} `{!ConvType ta'} `{!ConvTerm ta'}.

  (** ** Implication between two different instances. *)

  Class ConvImplies := {
    ty_conv_compl Γ A A' : [Γ |-[ta] A ≅ A'] -> [Γ |-[ta'] A ≅ A'] ;
    tm_conv_compl Γ A t t' : [Γ |-[ta] t ≅ t' : A] -> [Γ |-[ta'] t ≅ t' : A] ;
  }.

  Class TypingImplies := {
    ty_compl Γ A : [Γ |-[ta] A] -> [Γ |-[ta'] A] ;
    tm_compl Γ A t : [Γ |-[ta] t : A] -> [Γ |-[ta'] t : A] ;
  }.

End Properties.

Arguments TypingSubst _ {_ _ _ _ _}.
Arguments Strengthening _ {_ _ _ _ _}.
Arguments TypeReductionComplete _ {_ _}.
Arguments TypeConstructorsInj _ {_ _}.
Arguments TermConstructorsInj _ {_ _}.
Arguments PropConstructorsInj _ {_ _}.
Arguments ConvNeutralConvPos _ {_ _}.
Arguments ConvNeutralConv _ {_ _}.
Arguments NeutralInj _ {_ _ _}.
Arguments Normalisation _ {_ _}.
Arguments DeepNormalisation _ {_ _}.
Arguments PropConsistency _ {_}.
Arguments ConvImplies _ {_ _} _ {_ _}.
Arguments TypingImplies _ {_ _} _ {_ _}.