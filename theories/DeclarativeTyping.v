(** * LogRel.DeclarativeTyping: specification of conversion and typing, in a declarative fashion. *)
From Stdlib Require Import ssreflect.
From smpl Require Import Smpl.
From LogRel Require Import Utils Syntax.All.

Set Primitive Projections.

(** Definitions in this file should be understood as the _specification_ of conversion
or typing, done in a declarative fashion. For instance, we _demand_ that conversion
be transitive by adding a corresponding rule. *)

(** ** Definitions *)
Section Definitions.

  (* We locally disable typing notations to be able to use them in the definition
  here before declaring the instance to which abstract notations are bound. *)
  Close Scope typing_scope.


  (** Typing and conversion are mutually defined inductive relations. To avoid having
  to bother with elimination of propositions, we put them in the Type sort. *)

  (** **** Context well-formation *)
  Inductive WfContextDecl : context -> Type :=
      | connil : [ |- ε ]
      | concons {Γ A} : 
          [ |- Γ ] -> 
          [ Γ |- A ] -> 
          [ |-  Γ ,, A]
  (** **** Type well-formation *)
  with WfTypeDecl  : context -> term -> Type :=
      | wfTypeU {Γ} : 
          [ |- Γ ] -> 
          [ Γ |- U ] 
      | wfTypeProd {Γ} {gr A B} : 
          [ Γ |- A ] -> 
          [Γ ,, A |- B ] -> 
          [ Γ |- tProd gr A B ]
      | wfTypeNat {Γ} : 
          [|- Γ] ->
          [Γ |- tNat]
      | wfTypeEmpty {Γ} : 
          [|- Γ] ->
          [Γ |- tEmpty]
      | wfTypeSig {Γ} {gr A B} : 
          [ Γ |- A ] -> 
          [Γ ,, A |- B ] -> 
          [ Γ |- tSig gr A B ]
      | wftTypeId {Γ} {A x y} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- tId A x y]
      | wfTypeSigW {Γ} {gr A B} :
          [ Γ |- A ] ->
          [Γ ,, A |- B ] ->
          [ Γ |- tSigW gr A B ]
      | wfTypeList {Γ} {A} :
          [ Γ |- A ] ->
          [ Γ |- tList A ]
      | wfTypeProp {Γ} :
          [ |- Γ ] ->
          [ Γ |- tProp ]
      | wfTypePrf {Γ} {P} :
          [ Γ |- P : tProp ] ->
          [ Γ |- tPrf P ]
      | wfTypeUniv {Γ} {A} :
          [ Γ |- A : U ] -> 
          [ Γ |- A ]
  (** **** Typing *)
  with TypingDecl : context -> term -> term -> Type :=
      | wfVar {Γ} {n decl} :
          [   |- Γ ] ->
          in_ctx Γ n decl ->
          [ Γ |- tRel n : decl ]
      | wfTermProd {Γ} {gr A B} :
          [ Γ |- A : U] -> 
          [Γ ,, A |- B : U ] ->
          [ Γ |- tProd gr A B : U ]
      | wfTermLam {Γ} {gr A B t} :
          [ Γ |- A ] ->        
          [ Γ ,, A |- t : B ] -> 
          [ Γ |- tLambda gr A t : tProd gr A B]
      | wfTermApp {Γ} {gr f a A B} :
          [ Γ |- f : tProd gr A B ] -> 
          [ Γ |- a : A ] -> 
          [ Γ |- tApp gr f a : B[a..] ]
      | wfTermNat {Γ} :
          [|-Γ] ->
          [Γ |- tNat : U]
      | wfTermZero {Γ} :
          [|-Γ] ->
          [Γ |- tZero : tNat]
      | wfTermSucc {Γ n} :
          [Γ |- n : tNat] ->
          [Γ |- tSucc n : tNat]
      | wfTermNatElim {Γ gp gq P hz hs n} :
        [Γ ,, tNat |- P ] ->
        [Γ |- hz : P[tZero..]] ->
        [Γ |- hs : elimSuccHypTy gp gq P] ->
        [Γ |- n : tNat] ->
        [Γ |- tNatElim gp gq P hz hs n : P[n..]]
      | wfTermEmpty {Γ} :
          [|-Γ] ->
          [Γ |- tEmpty : U]
      | wfTermEmptyElim {Γ P e} :
        [Γ ,, tEmpty |- P ] ->
        [Γ |- e : tEmpty] ->
        [Γ |- tEmptyElim P e : P[e..]]
      | wfTermSig {Γ} {gr A B} :
        [ Γ |- A : U] -> 
        [Γ ,, A |- B : U ] ->
        [ Γ |- tSig gr A B : U ]
      | wfTermPair {Γ} {gr A B a b} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ |- a : A] -> 
        [Γ |- b : B[a..]] ->
        [Γ |- tPair gr A B a b : tSig gr A B]
      | wfTermFst {Γ gr A B p} :
        [Γ |- p : tSig gr A B] ->
        [Γ |- tFst gr p : A]
      | wfTermSnd {Γ gr A B p} :
        [Γ |- p : tSig gr A B] ->
        [Γ |- tSnd gr p : B[(tFst gr p)..]]
      | wfTermId {Γ} {A x y} :
          [Γ |- A : U] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- tId A x y : U]
      (** Stage OB: [tRefl] is Forded: it proves [tId A x y] from a proof of [tEq A x y]. *)
      | wfTermRefl {Γ A x y p} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- p : tPrf (tEq A x y)] ->
          [Γ |- tRefl A x y p : tId A x y]
      | wfTermIdElim {Γ A x P hr y e} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
          [Γ |- hr : P[(reflAt A x) .: x..]] ->
          [Γ |- y : A] ->
          [Γ |- e : tId A x y] ->
          [Γ |- tIdElim A x P hr y e : P[e .: y..]]
      | wfTermSigW {Γ} {gr A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        [ Γ |- tSigW gr A B : U ]
      | wfTermPairW {Γ} {gr A B a b} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- tPairW gr A B a b : tSigW gr A B]
      | wfTermProdRec {Γ r gr A B C t u} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ,, tSigW gr A B |- C] ->
        [Γ |- t : tSigW gr A B] ->
        [Γ,, A,, B |- u : prodRecMotive gr A B C] ->
        [Γ |- tProdRec r gr C t u : C[t..]]
      | wfTermList {Γ} {A} :
        [Γ |- A : U] ->
        [Γ |- tList A : U]
      | wfTermNil {Γ} {A} :
        [Γ |- A] ->
        [Γ |- tNil A : tList A]
      | wfTermCons {Γ} {A hd tl} :
        [Γ |- A] ->
        [Γ |- hd : A] ->
        [Γ |- tl : tList A] ->
        [Γ |- tCons A hd tl : tList A]
      | wfTermListElim {Γ gp gq gr A P hn hc l} :
        [Γ |- A] ->
        [Γ,, tList A |- P] ->
        [Γ |- hn : P[(tNil A)..]] ->
        [Γ |- hc : elimConsHypTy gp gq gr A P] ->
        [Γ |- l : tList A] ->
        [Γ |- tListElim gp gq gr A P hn hc l : P[l..]]
      (** Stage J: impredicative propositions. *)
      | wfTermPrf {Γ} {P} :
          [Γ |- P : tProp] ->
          [Γ |- tPrf P : U]
      | wfTermPall {Γ} {A B} :
          [Γ |- A] ->
          [Γ,, A |- B : tProp] ->
          [Γ |- tPall A B : tProp]
      | wfTermPlam {Γ} {A B t} :
          [Γ |- A] ->
          [Γ,, A |- B : tProp] ->
          [Γ,, A |- t : tPrf B] ->
          [Γ |- tPlam A t : tPrf (tPall A B)]
      | wfTermPapp {Γ} {f a A B} :
          [Γ |- A] ->
          [Γ,, A |- B : tProp] ->
          [Γ |- f : tPrf (tPall A B)] ->
          [Γ |- a : A] ->
          [Γ |- tPapp f a : tPrf B[a..]]
      | wfTermPAbsurd {Γ} {A e} :
          [Γ |- A] ->
          [Γ |- e : tPrf pFalse] ->
          [Γ |- tPAbsurd A e : A]
      (** Stage OB: observational equality.  [tEq] and [tEqTy] are propositions at every type;
          [tEqTransp] eliminates into propositions only; [tCast] moves a term along a proof of
          [tEqTy]. *)
      | wfTermEq {Γ} {A a b} :
          [Γ |- A] ->
          [Γ |- a : A] ->
          [Γ |- b : A] ->
          [Γ |- tEq A a b : tProp]
      | wfTermEqTy {Γ} {A B} :
          [Γ |- A] ->
          [Γ |- B] ->
          [Γ |- tEqTy A B : tProp]
      | wfTermEqRefl {Γ} {A a} :
          [Γ |- A] ->
          [Γ |- a : A] ->
          [Γ |- tEqRefl A a : tPrf (tEq A a a)]
      | wfTermEqTyRefl {Γ} {A} :
          [Γ |- A] ->
          [Γ |- tEqTyRefl A : tPrf (tEqTy A A)]
      | wfTermEqTransp {Γ} {A a P b e d} :
          [Γ |- A] ->
          [Γ |- a : A] ->
          [Γ,, A |- P : tProp] ->
          [Γ |- b : A] ->
          [Γ |- e : tPrf (tEq A a b)] ->
          [Γ |- d : tPrf P[a..]] ->
          [Γ |- tEqTransp A a P b e d : tPrf P[b..]]
      | wfTermCast {Γ} {A B e t} :
          [Γ |- A] ->
          [Γ |- B] ->
          [Γ |- e : tPrf (tEqTy A B)] ->
          [Γ |- t : A] ->
          [Γ |- tCast A B e t : B]
      | wfTermConv {Γ} {t A B} :
          [ Γ |- t : A ] -> 
          [ Γ |- A ≅ B ] -> 
          [ Γ |- t : B ]
  (** **** Conversion of types *)
  with ConvTypeDecl : context -> term -> term  -> Type :=  
      | TypePiCong {Γ} {gr A B C D} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          [ Γ |- tProd gr A C ≅ tProd gr B D]
      | TypeSigCong {Γ} {gr A B C D} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          [ Γ |- tSig gr A C ≅ tSig gr B D]
      | TypeIdCong {Γ A A' x x' y y'} :
          (* [Γ |- A] -> ?  *)
          [Γ |- A ≅ A'] ->
          [Γ |- x ≅ x' : A] ->
          [Γ |- y ≅ y' : A] ->
          [Γ |- tId A x y ≅ tId A' x' y' ]
      | TypeSigWCong {Γ} {gr A B C D} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          [ Γ |- tSigW gr A C ≅ tSigW gr B D]
      | TypeListCong {Γ} {A A'} :
          [ Γ |- A ≅ A'] ->
          [ Γ |- tList A ≅ tList A']
      | TypePrfCong {Γ} {P P'} :
          [ Γ |- P ≅ P' : tProp] ->
          [ Γ |- tPrf P ≅ tPrf P']
      | TypeRefl {Γ} {A} : 
          [ Γ |- A ] ->
          [ Γ |- A ≅ A]
      | convUniv {Γ} {A B} :
        [ Γ |- A ≅ B : U ] -> 
        [ Γ |- A ≅ B ]
      | TypeSym {Γ} {A B} :
          [ Γ |- A ≅ B ] ->
          [ Γ |- B ≅ A ]
      | TypeTrans {Γ} {A B C} :
          [ Γ |- A ≅ B] ->
          [ Γ |- B ≅ C] ->
          [ Γ |- A ≅ C]
  (** **** Conversion of terms *)
  with ConvTermDecl : context -> term -> term -> term -> Type :=
      | TermBRed {Γ} {gr a t A B} :
              [ Γ |- A ] ->
              [ Γ ,, A |- t : B ] ->
              [ Γ |- a : A ] ->
              [ Γ |- tApp gr (tLambda gr A t) a ≅ t[a..] : B[a..] ]
      | TermPiCong {Γ} {gr A B C D} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ B : U ] ->
          [ Γ ,, A |- C ≅ D : U ] ->
          [ Γ |- tProd gr A C ≅ tProd gr B D : U ]
      | TermAppCong {Γ} {gr a b f g A B} :
          [ Γ |- f ≅ g : tProd gr A B ] ->
          [ Γ |- a ≅ b : A ] ->
          [ Γ |- tApp gr f a ≅ tApp gr g b : B[a..] ]
      | TermLambdaCong {Γ} {gr t u A A' A'' B} :
          [ Γ |- A ] ->
          [ Γ |- A ≅ A' ] ->
          [ Γ |- A ≅ A'' ] ->
          [ Γ,, A |- t ≅ u : B ] ->
          [ Γ |- tLambda gr A' t ≅ tLambda gr A'' u : tProd gr A B ]
      | TermFunEta {Γ} {gr f A B} :
          [ Γ |- f : tProd gr A B ] ->
          [ Γ |- tLambda gr A (eta_expand gr f) ≅ f : tProd gr A B ]
      | TermSuccCong {Γ} {n n'} :
          [Γ |- n ≅ n' : tNat] ->
          [Γ |- tSucc n ≅ tSucc n' : tNat]
      | TermNatElimCong {Γ gp gq P P' hz hz' hs hs' n n'} :
          [Γ ,, tNat |- P ≅ P'] ->
          [Γ |- hz ≅ hz' : P[tZero..]] ->
          [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] ->
          [Γ |- n ≅ n' : tNat] ->
          [Γ |- tNatElim gp gq P hz hs n ≅ tNatElim gp gq P' hz' hs' n' : P[n..]]        
      | TermNatElimZero {Γ gp gq P hz hs} :
          [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] ->
          [Γ |- hs : elimSuccHypTy gp gq P] ->
          [Γ |- tNatElim gp gq P hz hs tZero ≅ hz : P[tZero..]]
      | TermNatElimSucc {Γ gp gq P hz hs n} :
          [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] ->
          [Γ |- hs : elimSuccHypTy gp gq P] ->
          [Γ |- n : tNat] ->
          [Γ |- tNatElim gp gq P hz hs (tSucc n) ≅ tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n) : P[(tSucc n)..]]
      | TermEmptyElimCong {Γ P P' e e'} :
          [Γ ,, tEmpty |- P ≅ P'] ->
          [Γ |- e ≅ e' : tEmpty] ->
          [Γ |- tEmptyElim P e ≅ tEmptyElim P' e' : P[e..]]
      | TermSigCong {Γ} {gr A A' B B'} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] ->
          [ Γ |- tSig gr A B ≅ tSig gr A' B' : U ]
      | TermPairCong {Γ gr A A' A'' B B' B'' a a' b b'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ |- A ≅ A''] ->
          [Γ,, A |- B ≅ B'] ->
          [Γ,, A |- B ≅ B''] ->
          [Γ |- a ≅ a' : A] ->
          [Γ |- b ≅ b' : B[a..]] ->
          [Γ |- tPair gr A' B' a b ≅ tPair gr A'' B'' a' b' : tSig gr A B]
      | TermPairEta {Γ} {gr A B p} :
          [Γ |- p : tSig gr A B] ->
          [Γ |- tPair gr A B (tFst gr p) (tSnd gr p) ≅ p : tSig gr A B]
      | TermFstCong {Γ gr A B p p'} :
        [Γ |- p ≅ p' : tSig gr A B] ->
        [Γ |- tFst gr p ≅ tFst gr p' : A]
      | TermFstBeta {Γ gr A B a b} :
        [Γ |- A] ->
        [Γ ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- tFst gr (tPair gr A B a b) ≅ a : A]
      | TermSndCong {Γ gr A B p p'} :
        [Γ |- p ≅ p' : tSig gr A B] ->
        [Γ |- tSnd gr p ≅ tSnd gr p' : B[(tFst gr p)..]]
      | TermSndBeta {Γ gr A B a b} :
        [Γ |- A] ->
        [Γ ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        [Γ |- tSnd gr (tPair gr A B a b) ≅ b : B[(tFst gr (tPair gr A B a b))..]]
      | TermIdCong {Γ A A' x x' y y'} :
        (* [Γ |- A] -> ?  *)
        [Γ |- A ≅ A' : U] ->
        [Γ |- x ≅ x' : A] ->
        [Γ |- y ≅ y' : A] ->
        [Γ |- tId A x y ≅ tId A' x' y' : U ]
      | TermReflCong {Γ A A' x x' y y' p p'} :
        [Γ |- A ≅ A'] ->
        [Γ |- x ≅ x' : A] ->
        [Γ |- y ≅ y' : A] ->
        [Γ |- p : tPrf (tEq A x y)] ->
        [Γ |- p' : tPrf (tEq A' x' y')] ->
        [Γ |- tRefl A x y p ≅ tRefl A' x' y' p' : tId A x y]
      | TermIdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
        (* Parameters well formed: required for stability by weakening,
          in order to show that the context Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)
          remains well-formed under weakenings *)
        [Γ |- A] ->
        [Γ |- x : A] ->
        [Γ |- A ≅ A'] ->
        [Γ |- x ≅ x' : A] ->
        [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
        [Γ |- hr ≅ hr' : P[(reflAt A x) .: x..]] ->
        [Γ |- y ≅ y' : A] ->
        [Γ |- e ≅ e' : tId A x y] ->
        [Γ |- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]]
      (** J on a Forded refl casts the refl case along the motive (see [idElimFord]). *)
      | TermIdElimRefl {Γ A x P hr y A' x' y' p} :
        [Γ |- A] ->
        [Γ |- x : A] ->
        [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
        [Γ |- hr : P[(reflAt A x) .: x..]] ->
        [Γ |- y : A] ->
        [Γ |- A'] ->
        [Γ |- x' : A] ->
        [Γ |- y' : A] ->
        [Γ |- A ≅ A'] ->
        [Γ |- x ≅ x' : A] ->
        [Γ |- y ≅ y' : A] ->
        [Γ |- p : tPrf (tEq A x y)] ->
        [Γ |- tIdElim A x P hr y (tRefl A' x' y' p) ≅ idElimFord A x P hr y A' x' y' p
          : P[(tRefl A' x' y' p) .: y..]]
      | TermSigWCong {Γ} {gr A A' B B'} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] ->
          [ Γ |- tSigW gr A B ≅ tSigW gr A' B' : U ]
      | TermPairWCong {Γ gr A A' A'' B B' B'' a a' b b'} :
          (* Weak pairs are compared through their Σ types: there is no context conversion
             in the generic interface, so the logical relation can only record conversions
             of closed-up Σ types (see [SigWPropEq]). *)
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- A'] ->
          [Γ,, A' |- B'] ->
          [Γ |- A''] ->
          [Γ,, A'' |- B''] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A'' B''] ->
          [Γ |- a ≅ a' : A] ->
          [Γ |- b ≅ b' : B[a..]] ->
          (* Each pair is well typed at its own annotations (without injectivity of Σ, this
             does not follow from the conversions above). *)
          [Γ |- a : A'] ->
          [Γ |- b : B'[a..]] ->
          [Γ |- a' : A''] ->
          [Γ |- b' : B''[a'..]] ->
          [Γ |- tPairW gr A' B' a b ≅ tPairW gr A'' B'' a' b' : tSigW gr A B]
      | TermProdRecCong {Γ r gr A B C C' t t' u u'} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ,, tSigW gr A B |- C ≅ C'] ->
          [Γ |- t ≅ t' : tSigW gr A B] ->
          [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] ->
          [Γ |- tProdRec r gr C t u ≅ tProdRec r gr C' t' u' : C[t..]]
      | TermProdRecBeta {Γ r gr A B C A' B' a b u} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ,, tSigW gr A B |- C] ->
          [Γ |- A'] ->
          [Γ,, A' |- B'] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
          [Γ |- a : A] ->
          [Γ |- b : B[a..]] ->
          [Γ |- a : A'] ->
          [Γ |- b : B'[a..]] ->
          [Γ,, A,, B |- u : prodRecMotive gr A B C] ->
          [Γ |- tProdRec r gr C (tPairW gr A' B' a b) u ≅ u[b .: a..] : C[(tPairW gr A' B' a b)..]]
      | TermListCong {Γ} {A A'} :
          [Γ |- A ≅ A' : U] ->
          [Γ |- tList A ≅ tList A' : U]
      | TermNilCong {Γ} {A A' A''} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ |- A ≅ A''] ->
          [Γ |- tNil A' ≅ tNil A'' : tList A]
      | TermConsCong {Γ} {A A' A'' hd hd' tl tl'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ |- A ≅ A''] ->
          [Γ |- hd ≅ hd' : A] ->
          [Γ |- tl ≅ tl' : tList A] ->
          [Γ |- tCons A' hd tl ≅ tCons A'' hd' tl' : tList A]
      | TermListElimCong {Γ gp gq gr A A' P P' hn hn' hc hc' l l'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ,, tList A |- P ≅ P'] ->
          [Γ |- hn ≅ hn' : P[(tNil A)..]] ->
          [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P] ->
          [Γ |- l ≅ l' : tList A] ->
          [Γ |- tListElim gp gq gr A P hn hc l ≅ tListElim gp gq gr A' P' hn' hc' l' : P[l..]]
      | TermListElimNil {Γ gp gq gr A P hn hc A'} :
          [Γ |- A] ->
          [Γ,, tList A |- P] ->
          [Γ |- hn : P[(tNil A)..]] ->
          [Γ |- hc : elimConsHypTy gp gq gr A P] ->
          [Γ |- A'] ->
          [Γ |- A ≅ A'] ->
          [Γ |- tListElim gp gq gr A P hn hc (tNil A') ≅ hn : P[(tNil A')..]]
      | TermListElimCons {Γ gp gq gr A P hn hc A' hd tl} :
          [Γ |- A] ->
          [Γ,, tList A |- P] ->
          [Γ |- hn : P[(tNil A)..]] ->
          [Γ |- hc : elimConsHypTy gp gq gr A P] ->
          [Γ |- A'] ->
          [Γ |- A ≅ A'] ->
          [Γ |- hd : A] ->
          [Γ |- tl : tList A] ->
          [Γ |- tListElim gp gq gr A P hn hc (tCons A' hd tl) ≅
            tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl) : P[(tCons A' hd tl)..]]
      | TermPrfCong {Γ} {P P'} :
          [Γ |- P ≅ P' : tProp] ->
          [Γ |- tPrf P ≅ tPrf P' : U]
      | TermPallCong {Γ} {A A' B B'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ,, A |- B ≅ B' : tProp] ->
          [Γ |- tPall A B ≅ tPall A' B' : tProp]
      (** Definitional proof irrelevance. *)
      | TermProofIrr {Γ} {P t u} :
          [Γ |- P : tProp] ->
          [Γ |- t : tPrf P] ->
          [Γ |- u : tPrf P] ->
          [Γ |- t ≅ u : tPrf P]
      | TermPAbsurdCong {Γ} {A A' e e'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ |- e : tPrf pFalse] ->
          [Γ |- e' : tPrf pFalse] ->
          [Γ |- tPAbsurd A e ≅ tPAbsurd A' e' : A]
      (** Stage OB: congruences.  Proofs are irrelevant, so the proof arguments of [tCast] and
          [tRefl] are only required to be well typed. *)
      | TermEqCong {Γ A A' a a' b b'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ |- a ≅ a' : A] ->
          [Γ |- b ≅ b' : A] ->
          [Γ |- tEq A a b ≅ tEq A' a' b' : tProp]
      | TermEqTyCong {Γ A A' B B'} :
          [Γ |- A] ->
          [Γ |- B] ->
          [Γ |- A ≅ A'] ->
          [Γ |- B ≅ B'] ->
          [Γ |- tEqTy A B ≅ tEqTy A' B' : tProp]
      | TermCastCong {Γ A A' B B' e e' t t'} :
          [Γ |- A] ->
          [Γ |- B] ->
          [Γ |- A ≅ A'] ->
          [Γ |- B ≅ B'] ->
          [Γ |- e : tPrf (tEqTy A B)] ->
          [Γ |- e' : tPrf (tEqTy A' B')] ->
          [Γ |- t ≅ t' : A] ->
          [Γ |- tCast A B e t ≅ tCast A' B' e' t' : B]
      (** Stage OB: Cast-Refl (CICobs).  It also covers the reductions of casts between [U],
          [tNat], [tEmpty] and [tProp]. *)
      | TermCastRefl {Γ A B e t} :
          [Γ |- A] ->
          [Γ |- B] ->
          [Γ |- A ≅ B] ->
          [Γ |- e : tPrf (tEqTy A B)] ->
          [Γ |- t : A] ->
          [Γ |- tCast A B e t ≅ t : B]
      (** Stage OB: computation of [tEq].  Canonical forms are typed at both their own
          annotations and the type of the equality, as for [TermProdRecBeta]: without injectivity
          of type formers, neither follows from the other. *)
      | TermEqUnivRed {Γ a b} :
          [Γ |- a : U] ->
          [Γ |- b : U] ->
          [Γ |- tEq U a b ≅ tEqTy a b : tProp]
      | TermEqPropRed {Γ a b} :
          [Γ |- a : tProp] ->
          [Γ |- b : tProp] ->
          [Γ |- tEq tProp a b ≅ pIff a b : tProp]
      | TermEqPrfRed {Γ P a b} :
          [Γ |- P : tProp] ->
          [Γ |- a : tPrf P] ->
          [Γ |- b : tPrf P] ->
          [Γ |- tEq (tPrf P) a b ≅ pTrue : tProp]
      | TermEqEmptyRed {Γ a b} :
          [Γ |- a : tEmpty] ->
          [Γ |- b : tEmpty] ->
          [Γ |- tEq tEmpty a b ≅ pTrue : tProp]
      | TermEqIdRed {Γ A x y a b} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- a : tId A x y] ->
          [Γ |- b : tId A x y] ->
          [Γ |- tEq (tId A x y) a b ≅ pTrue : tProp]
      | TermEqPiRed {Γ gr A B f g} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- f : tProd gr A B] ->
          [Γ |- g : tProd gr A B] ->
          [Γ |- tEq (tProd gr A B) f g ≅ eqPi gr A B f g : tProp]
      | TermEqSigRed {Γ gr A B u v} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- u : tSig gr A B] ->
          [Γ |- v : tSig gr A B] ->
          [Γ |- tEq (tSig gr A B) u v ≅ eqSigLike A B (tFst gr u) (tSnd gr u) (tFst gr v) (tSnd gr v)
            : tProp]
      | TermEqNatZZ {Γ} :
          [|- Γ] ->
          [Γ |- tEq tNat tZero tZero ≅ pTrue : tProp]
      | TermEqNatZS {Γ n} :
          [Γ |- n : tNat] ->
          [Γ |- tEq tNat tZero (tSucc n) ≅ pFalse : tProp]
      | TermEqNatSZ {Γ m} :
          [Γ |- m : tNat] ->
          [Γ |- tEq tNat (tSucc m) tZero ≅ pFalse : tProp]
      | TermEqNatSS {Γ m n} :
          [Γ |- m : tNat] ->
          [Γ |- n : tNat] ->
          [Γ |- tEq tNat (tSucc m) (tSucc n) ≅ tEq tNat m n : tProp]
      | TermEqListNN {Γ A A1 A2} :
          [Γ |- A] ->
          [Γ |- tNil A1 : tList A] ->
          [Γ |- tNil A2 : tList A] ->
          [Γ |- tEq (tList A) (tNil A1) (tNil A2) ≅ pTrue : tProp]
      | TermEqListNC {Γ A A1 A2 h t} :
          [Γ |- A] ->
          [Γ |- tNil A1 : tList A] ->
          [Γ |- tCons A2 h t : tList A] ->
          [Γ |- tEq (tList A) (tNil A1) (tCons A2 h t) ≅ pFalse : tProp]
      | TermEqListCN {Γ A A1 A2 h t} :
          [Γ |- A] ->
          [Γ |- tCons A1 h t : tList A] ->
          [Γ |- tNil A2 : tList A] ->
          [Γ |- tEq (tList A) (tCons A1 h t) (tNil A2) ≅ pFalse : tProp]
      | TermEqListCC {Γ A A1 A2 h t h' t'} :
          [Γ |- A] ->
          [Γ |- A1] ->
          [Γ |- A ≅ A1] ->
          [Γ |- h : A] ->
          [Γ |- t : tList A] ->
          [Γ |- A2] ->
          [Γ |- A ≅ A2] ->
          [Γ |- h' : A] ->
          [Γ |- t' : tList A] ->
          [Γ |- tEq (tList A) (tCons A1 h t) (tCons A2 h' t') ≅ pAnd (tEq A h h') (tEq (tList A) t t')
            : tProp]
      | TermEqSigWRed {Γ gr A B A1 B1 a1 a2 A2 B2 b1 b2} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- A1] ->
          [Γ,, A1 |- B1] ->
          [Γ |- A2] ->
          [Γ,, A2 |- B2] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A1 B1] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A2 B2] ->
          [Γ |- a1 : A] ->
          [Γ |- a2 : B[a1..]] ->
          [Γ |- a1 : A1] ->
          [Γ |- a2 : B1[a1..]] ->
          [Γ |- b1 : A] ->
          [Γ |- b2 : B[b1..]] ->
          [Γ |- b1 : A2] ->
          [Γ |- b2 : B2[b1..]] ->
          [Γ |- tEq (tSigW gr A B) (tPairW gr A1 B1 a1 a2) (tPairW gr A2 B2 b1 b2)
            ≅ eqSigLike A B a1 a2 b1 b2 : tProp]
      (** Stage OB: computation of [tEqTy] between two type formers. *)
      | TermEqTyRed {Γ A B} :
          isHeadType A ->
          isHeadType B ->
          [Γ |- A] ->
          [Γ |- B] ->
          [Γ |- tEqTy A B ≅ eqTyRed A B : tProp]
      (** Stage OB: computation of [tCast].  Casts between [U], [tNat], [tEmpty] or [tProp] are
          instances of [TermCastRefl]; casts between proof types are equal to their reducts by
          proof irrelevance. *)
      | TermCastPiRed {Γ gr A B A' B' e f} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- A'] ->
          [Γ,, A' |- B'] ->
          [Γ |- e : tPrf (tEqTy (tProd gr A B) (tProd gr A' B'))] ->
          [Γ |- f : tProd gr A B] ->
          [Γ |- tCast (tProd gr A B) (tProd gr A' B') e f ≅ castPi gr A B A' B' e f : tProd gr A' B']
      | TermCastSigRed {Γ gr A B A' B' e t} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- A'] ->
          [Γ,, A' |- B'] ->
          [Γ |- e : tPrf (tEqTy (tSig gr A B) (tSig gr A' B'))] ->
          [Γ |- t : tSig gr A B] ->
          [Γ |- tCast (tSig gr A B) (tSig gr A' B') e t ≅ castSig gr A B A' B' e t : tSig gr A' B']
      | TermCastSigWRed {Γ gr A B A' B' e A0 B0 a b} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- A'] ->
          [Γ,, A' |- B'] ->
          [Γ |- A0] ->
          [Γ,, A0 |- B0] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A0 B0] ->
          [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr A' B'))] ->
          [Γ |- a : A] ->
          [Γ |- b : B[a..]] ->
          [Γ |- a : A0] ->
          [Γ |- b : B0[a..]] ->
          [Γ |- tCast (tSigW gr A B) (tSigW gr A' B') e (tPairW gr A0 B0 a b)
            ≅ castSigW gr A B A' B' e a b : tSigW gr A' B']
      | TermCastListNilRed {Γ A A' e A0} :
          [Γ |- A] ->
          [Γ |- A'] ->
          [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] ->
          [Γ |- A0] ->
          [Γ |- A ≅ A0] ->
          [Γ |- tCast (tList A) (tList A') e (tNil A0) ≅ tNil A' : tList A']
      | TermCastListConsRed {Γ A A' e A0 h tl} :
          [Γ |- A] ->
          [Γ |- A'] ->
          [Γ |- e : tPrf (tEqTy (tList A) (tList A'))] ->
          [Γ |- A0] ->
          [Γ |- A ≅ A0] ->
          [Γ |- h : A] ->
          [Γ |- tl : tList A] ->
          [Γ |- tCast (tList A) (tList A') e (tCons A0 h tl)
            ≅ tCons A' (tCast A A' e h) (tCast (tList A) (tList A') e tl) : tList A']
      | TermCastIdReflRed {Γ A x y A' x' y' e A0 x0 y0 p} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- A'] ->
          [Γ |- x' : A'] ->
          [Γ |- y' : A'] ->
          [Γ |- e : tPrf (tEqTy (tId A x y) (tId A' x' y'))] ->
          [Γ |- A0] ->
          [Γ |- x0 : A] ->
          [Γ |- y0 : A] ->
          [Γ |- A ≅ A0] ->
          [Γ |- x ≅ x0 : A] ->
          [Γ |- y ≅ y0 : A] ->
          [Γ |- p : tPrf (tEq A x y)] ->
          [Γ |- tCast (tId A x y) (tId A' x' y') e (tRefl A0 x0 y0 p)
            ≅ tRefl A' x' y' (castIdProof A x y A' x' y' e p) : tId A' x' y']
      | TermRefl {Γ} {t A} :
          [ Γ |- t : A ] -> 
          [ Γ |- t ≅ t : A ]
      | TermConv {Γ} {t t' A B} :
          [ Γ |- t ≅ t': A ] ->
          [ Γ |- A ≅ B ] ->
          [ Γ |- t ≅ t': B ]
      | TermSym {Γ} {t t' A} :
          [ Γ |- t ≅ t' : A ] ->
          [ Γ |- t' ≅ t : A ]
      | TermTrans {Γ} {t t' t'' A} :
          [ Γ |- t ≅ t' : A ] ->
          [ Γ |- t' ≅ t'' : A ] ->
          [ Γ |- t ≅ t'' : A ]
      
  where "[   |- Γ ]" := (WfContextDecl Γ)
  and   "[ Γ |- T ]" := (WfTypeDecl Γ T)
  and   "[ Γ |- t : T ]" := (TypingDecl Γ T t)
  and   "[ Γ |- A ≅ B ]" := (ConvTypeDecl Γ A B)
  and   "[ Γ |- t ≅ t' : T ]" := (ConvTermDecl Γ T t t').

  (** (Typed) reduction is defined afterwards,
  rather than mutually with the other relations. *)

  Local Coercion isterm : term >-> class.

  Record RedClosureDecl (Γ : context) (A : class) (t u : term) := {
    reddecl_typ : match A with istype => [Γ |- t] | isterm A => [Γ |- t : A] end;
    reddecl_red : RedClosureAlg t u;
    reddecl_conv : match A with istype => [ Γ |- t ≅ u ] | isterm A => [Γ |- t ≅ u : A] end;
  }.

  Notation "[ Γ |- t ⤳* t' ∈ A ]" := (RedClosureDecl Γ A t t').

(** ** Declarative neutral conversion *)

(** We have two notions of "convertible neutrals". The first is relatively weak, and says only that
  the two terms are neutral and are convertible (wrt. standard conversion). The good side is that
  it can be shown to satisfy the interface of generic typing already. The bad side is that it does not
  give us strong enough inversion principles. *)

  Record WeakDeclNeutralConversion (Γ : context) (A : term) (t u : term) := {
    convnedecl_whne_l : whne t;
    convnedecl_whne_r : whne u;
    convnedecl_conv : [ Γ |- t ≅ u : A ];
  }.

(** The second, much stronger notion compares neutrals only "structurally".
  In particular, it does *not* embed transitivity.
  The price is that at this stage we cannot show that it is transitive, yet – we need injectivity of
  type constructors for that. So we defer that until that later point. *)

  Inductive DeclNeutralConversion (Γ : context) : term -> term -> term -> Type :=

  | neuConvRel T n : [|- Γ] -> in_ctx Γ n T -> [Γ |- tRel n ~ tRel n : T]

  | neuConvApp {gr} A B n n' a a' :
      [Γ |- n ~ n' : tProd gr A B] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- tApp gr n a ~ tApp gr n' a' : B[a..]]

  | neuConvNat {gp gq P P' hz hz' hs hs' n n'} :
      [Γ |- n ~ n' : tNat] ->
      [Γ ,, tNat |- P ≅ P'] ->
      [Γ |- hz ≅ hz' : P[tZero..]] ->
      [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] ->
      [Γ |- tNatElim gp gq P hz hs n ~ tNatElim gp gq P' hz' hs' n' : P[n..]]

  | neuConvEmpty {P P' e e'} :
      [Γ ,, tEmpty |- P ≅ P'] ->
      [Γ |- e ~ e' : tEmpty] ->
      [Γ |- tEmptyElim P e ~ tEmptyElim P' e' : P[e..]]

  | neuConvFst {gr A B p p'} :
      [Γ |- p ~ p' : tSig gr A B] ->
      [Γ |- tFst gr p ~ tFst gr p' : A]

  | neuConvSnd {gr A B p p'} :
      [Γ |- p ~ p' : tSig gr A B] ->
      [Γ |- tSnd gr p ~ tSnd gr p' : B[(tFst gr p)..]]

  | neuConvId {A A' x x' P P' hr hr' y y' e e'} :
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[(reflAt A x) .: x..]] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- e ~ e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]]

  | neuConvProdRec {r gr A B C C' n n' u u'} :
      [Γ,, tSigW gr A B |- C ≅ C'] ->
      [Γ |- n ~ n' : tSigW gr A B] ->
      [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] ->
      [Γ |- tProdRec r gr C n u ~ tProdRec r gr C' n' u' : C[n..]]

  | neuConvListElim {gp gq gr A A' P P' hn hn' hc hc' n n'} :
      [Γ |- A ≅ A'] ->
      [Γ,, tList A |- P ≅ P'] ->
      [Γ |- hn ≅ hn' : P[(tNil A)..]] ->
      [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P] ->
      [Γ |- n ~ n' : tList A] ->
      [Γ |- tListElim gp gq gr A P hn hc n ~ tListElim gp gq gr A' P' hn' hc' n' : P[n..]]

  | neuConvPAbsurd {A A' e e'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- e : tPrf pFalse] ->
      [Γ |- e' : tPrf pFalse] ->
      [Γ |- tPAbsurd A e ~ tPAbsurd A' e' : A]

  (** Stage OB: stuck equalities of terms, one rule per kind of neutral (see [whne]). *)
  | neuConvEq {A A' a a' b b'} :
      [Γ |- A ~ A' : U] ->
      [Γ |- a ≅ a' : A] ->
      [Γ |- b ≅ b' : A] ->
      [Γ |- tEq A a b ~ tEq A' a' b' : tProp]
  | neuConvEqNatL {a a' b b'} :
      [Γ |- a ~ a' : tNat] ->
      [Γ |- b ≅ b' : tNat] ->
      [Γ |- tEq tNat a b ~ tEq tNat a' b' : tProp]
  | neuConvEqNatZeroR {b b'} :
      [Γ |- b ~ b' : tNat] ->
      [Γ |- tEq tNat tZero b ~ tEq tNat tZero b' : tProp]
  | neuConvEqNatSuccR {m m' b b'} :
      [Γ |- m ≅ m' : tNat] ->
      [Γ |- b ~ b' : tNat] ->
      [Γ |- tEq tNat (tSucc m) b ~ tEq tNat (tSucc m') b' : tProp]
  | neuConvEqListL {A A' a a' b b'} :
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- a ~ a' : tList A] ->
      [Γ |- b ≅ b' : tList A] ->
      [Γ |- tEq (tList A) a b ~ tEq (tList A') a' b' : tProp]
  | neuConvEqListNilR {A A' A0 A0' b b'} :
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- tNil A0 ≅ tNil A0' : tList A] ->
      [Γ |- b ~ b' : tList A] ->
      [Γ |- tEq (tList A) (tNil A0) b ~ tEq (tList A') (tNil A0') b' : tProp]
  | neuConvEqListConsR {A A' A0 A0' h h' t t' b b'} :
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- tCons A0 h t ≅ tCons A0' h' t' : tList A] ->
      [Γ |- b ~ b' : tList A] ->
      [Γ |- tEq (tList A) (tCons A0 h t) b ~ tEq (tList A') (tCons A0' h' t') b' : tProp]
  | neuConvEqSigWL {gr A A' B B' a a' b b'} :
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- a ~ a' : tSigW gr A B] ->
      [Γ |- b ≅ b' : tSigW gr A B] ->
      [Γ |- tEq (tSigW gr A B) a b ~ tEq (tSigW gr A' B') a' b' : tProp]
  | neuConvEqSigWR {gr A A' B B' g0 g0' A0 A0' B0 B0' a1 a1' a2 a2' b b'} :
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- tPairW g0 A0 B0 a1 a2 ≅ tPairW g0' A0' B0' a1' a2' : tSigW gr A B] ->
      [Γ |- b ~ b' : tSigW gr A B] ->
      [Γ |- tEq (tSigW gr A B) (tPairW g0 A0 B0 a1 a2) b
        ~ tEq (tSigW gr A' B') (tPairW g0' A0' B0' a1' a2') b' : tProp]
  (** Stage OB: stuck equalities of types. *)
  | neuConvEqTyL {A A' B B'} :
      [Γ |- A ~ A' : U] ->
      [Γ |- B ≅ B'] ->
      [Γ |- tEqTy A B ~ tEqTy A' B' : tProp]
  | neuConvEqTyR {A A' B B'} :
      isHeadType A ->
      isHeadType A' ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ~ B' : U] ->
      [Γ |- tEqTy A B ~ tEqTy A' B' : tProp]
  (** Stage OB: stuck casts, one rule per kind of neutral, and Cast-Refl on either side
      (CICobs, Cast-refl-L and Cast-refl-R). *)
  | neuConvCastL {A A' B B' e e' t t'} :
      whne (tCast A B e t) ->
      whne (tCast A' B' e' t') ->
      [Γ |- A ~ A' : U] ->
      [Γ |- B ≅ B'] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ~ t' : A] ->
      [Γ |- tCast A B e t ~ tCast A' B' e' t' : B]
  | neuConvCastR {A A' B B' e e' t t'} :
      isHeadType A ->
      isHeadType A' ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ~ B' : U] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ≅ t' : A] ->
      [Γ |- tCast A B e t ~ tCast A' B' e' t' : B]
  | neuConvCastHead {A A' B B' e e' t t'} :
      isHeadType A ->
      isHeadType B ->
      head_eqb A B = false ->
      isHeadType A' ->
      isHeadType B' ->
      head_eqb A' B' = false ->
      [Γ |- A ≅ A'] ->
      [Γ |- B ≅ B'] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- e' : tPrf (tEqTy A' B')] ->
      [Γ |- t ≅ t' : A] ->
      [Γ |- tCast A B e t ~ tCast A' B' e' t' : B]
  | neuConvCastSigW {gr A A' B B' C C' D D' e e' t t'} :
      [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
      [Γ |- tSigW gr C D ≅ tSigW gr C' D'] ->
      [Γ |- e : tPrf (tEqTy (tSigW gr A B) (tSigW gr C D))] ->
      [Γ |- e' : tPrf (tEqTy (tSigW gr A' B') (tSigW gr C' D'))] ->
      [Γ |- t ~ t' : tSigW gr A B] ->
      [Γ |- tCast (tSigW gr A B) (tSigW gr C D) e t
        ~ tCast (tSigW gr A' B') (tSigW gr C' D') e' t' : tSigW gr C D]
  | neuConvCastList {A A' C C' e e' t t'} :
      [Γ |- tList A ≅ tList A'] ->
      [Γ |- tList C ≅ tList C'] ->
      [Γ |- e : tPrf (tEqTy (tList A) (tList C))] ->
      [Γ |- e' : tPrf (tEqTy (tList A') (tList C'))] ->
      [Γ |- t ~ t' : tList A] ->
      [Γ |- tCast (tList A) (tList C) e t ~ tCast (tList A') (tList C') e' t' : tList C]
  | neuConvCastId {A A' x x' y y' C C' u u' v v' e e' t t'} :
      [Γ |- tId A x y ≅ tId A' x' y'] ->
      [Γ |- tId C u v ≅ tId C' u' v'] ->
      [Γ |- e : tPrf (tEqTy (tId A x y) (tId C u v))] ->
      [Γ |- e' : tPrf (tEqTy (tId A' x' y') (tId C' u' v'))] ->
      [Γ |- t ~ t' : tId A x y] ->
      [Γ |- tCast (tId A x y) (tId C u v) e t ~ tCast (tId A' x' y') (tId C' u' v') e' t' : tId C u v]
  | neuConvCastReflL {A B e t u} :
      whne (tCast A B e t) ->
      [Γ |- A ≅ B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- t ~ u : A] ->
      [Γ |- tCast A B e t ~ u : B]
  | neuConvCastReflR {A B e t u} :
      whne (tCast A B e t) ->
      [Γ |- A ≅ B] ->
      [Γ |- e : tPrf (tEqTy A B)] ->
      [Γ |- u ~ t : A] ->
      [Γ |- u ~ tCast A B e t : B]

  | neuConvConv {A B n n'} :
      [Γ |- n ~ n' : A] ->
      [Γ |- A ≅ B] ->
      [Γ |- n ~ n' : B]

  where "[ Γ |- m ~ n : A ]" := (DeclNeutralConversion Γ A m n).

End Definitions.

Definition TermRedClosure Γ A t u := RedClosureDecl Γ (isterm A) t u.
Definition TypeRedClosure Γ A B := RedClosureDecl Γ istype A B.

Notation "[ Γ |- t ⤳* u ∈ A ]" := (RedClosureDecl Γ A t u).

(** ** Instances *)
(** Used for printing (see Notations) and as a support for the generic typing
properties used for the logical relation (see GenericTyping). *)
Module DeclarativeTypingData.

  Definition de : tag.
  Proof.
  constructor.
  Qed.

  #[export] Instance WfContext_Decl : WfContext de := WfContextDecl.
  #[export] Instance WfType_Decl : WfType de := WfTypeDecl.
  #[export] Instance Typing_Decl : Typing de := TypingDecl.
  #[export] Instance ConvType_Decl : ConvType de := ConvTypeDecl.
  #[export] Instance ConvTerm_Decl : ConvTerm de := ConvTermDecl.
  #[export] Instance RedType_Decl : RedType de := TypeRedClosure.
  #[export] Instance RedTerm_Decl : RedTerm de := TermRedClosure.
  #[export] Instance ConvNeuConv_Decl : ConvNeuConv de := DeclNeutralConversion.

  Ltac fold_decl :=
    change WfContextDecl with (wf_context (ta := de)) in * ;
    change WfTypeDecl with (wf_type (ta := de)) in *;
    change TypingDecl with (typing (ta := de)) in * ;
    change ConvTypeDecl with (conv_type (ta := de)) in * ;
    change ConvTermDecl with (conv_term (ta := de)) in * ;
    change TypeRedClosure with (red_ty (ta := de)) in *;
    change TermRedClosure with (red_tm (ta := de)) in *;
    change DeclNeutralConversion with (conv_neu_ty (ta := de)) in *.

  Smpl Add fold_decl : refold.

End DeclarativeTypingData.

(** This weaker instance is necessary to break circularity: indeed, we can only derive
  that the above instance is an instance of generic typing once we have injectivity
  of type constructors, because we need said injectivity to show that neutral conversion
  is transitive. So we will first instantiate the logical relation once with this
  weaker instance, obtain injectivity of type constructors, then derive that the above
  instance is also an instance of generic typing, then instantiate the logical relation again.
*)
Module WeakDeclarativeTypingData.

  Import DeclarativeTypingData.
  #[export] Remove Hints DeclNeutralConversion : typeclass_instances.
  #[export] Instance ConvNeuConv_WeakDecl : ConvNeuConv de := WeakDeclNeutralConversion.

End WeakDeclarativeTypingData.

Import DeclarativeTypingData.

(** ** Induction principles *)

(** We use Scheme to generate mutual induction principle. Sadly, Scheme uses
the product of the standard library, which is not universe polymorphic, which
causes universe issues, typically in the fundamental lemma. So
we use some Ltac code to generate properly polymorphic versions of the inductive
principle. We also use Ltac to generate the conclusion of the mutual induction
proof, to alleviate the user from the need to write it down every time: they
only need write the predicates to be proven. *)
Section InductionPrinciples.

Scheme 
    Minimality for WfContextDecl Sort Type with
    Minimality for WfTypeDecl   Sort Type with
    Minimality for TypingDecl    Sort Type with
    Minimality for ConvTypeDecl  Sort Type with
    Minimality for ConvTermDecl  Sort Type.

Combined Scheme _WfDeclInduction from
    WfContextDecl_rect_nodep,
    WfTypeDecl_rect_nodep,
    TypingDecl_rect_nodep,
    ConvTypeDecl_rect_nodep,
    ConvTermDecl_rect_nodep.

Let _WfDeclInductionType :=
  ltac:(let ind := fresh "ind" in
      pose (ind := _WfDeclInduction);
      refold ;
      let ind_ty := type of ind in
      exact ind_ty).

Let WfDeclInductionType :=
  ltac: (let ind := eval cbv delta [_WfDeclInductionType] zeta
    in _WfDeclInductionType in
    let ind' := polymorphise ind in
  exact ind').

Lemma WfDeclInduction : WfDeclInductionType.
Proof.
  intros PCon PTy PTm PTyEq PTmEq **.
  pose proof (_WfDeclInduction PCon PTy PTm PTyEq PTmEq) as H.
  destruct H as [?[?[? []]]].
  all: try (assumption ; fail).
  repeat (split;[assumption|]); assumption.
Qed.

Definition WfDeclInductionConcl :=
  ltac:(
    let t := eval cbv delta [WfDeclInductionType] beta in WfDeclInductionType in
    let t' := remove_steps t in
    exact t').

End InductionPrinciples.

Arguments WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq : rename.

(** ** Generation *)

(** The generation lemma (the name comes from the PTS literature), gives a 
stronger inversion principle on typing derivations, that give direct access
to the last non-conversion rule, and bundle together all conversions.

Note that because we do not yet know that [Γ |- t : T] implies [Γ |- T],
we cannot use reflexivity in the case where the last rule was not a conversion
one, and we get the slightly clumsy disjunction of either an equality or a
conversion proof. We get a better version of generation later on, once we have
this implication. *)

Definition termGenData (Γ : context) (t T : term) : Type :=
  match t with
    | tRel n => ∑ decl, [× T = decl, [|- Γ]& in_ctx Γ n decl]
    | tProd gr A B =>  [× T = U, [Γ |- A : U] & [Γ,, A |- B : U]]
    | tLambda gr A t => ∑ B, [× T = tProd gr A B, [Γ |- A] & [Γ,, A |- t : B]]
    | tApp gr f a => ∑ A B, [× T = B[a..], [Γ |- f : tProd gr A B] & [Γ |- a : A]]
    | tSort _ => False
    | tNat => T = U
    | tZero => T = tNat
    | tSucc n => T = tNat × [Γ |- n : tNat]
    |  tNatElim gp gq P hz hs n =>
      [× T = P[n..], [Γ,, tNat |- P], [Γ |- hz : P[tZero..]], [Γ |- hs : elimSuccHypTy gp gq P] & [Γ |- n : tNat]]
    | tEmpty => T = U
    | tEmptyElim P e =>
      [× T = P[e..], [Γ,, tEmpty |- P] & [Γ |- e : tEmpty]]
    | tSig gr A B => [× T = U, [Γ |- A : U] & [Γ ,, A |- B : U]]
    | tPair gr A B a b =>
     [× T = tSig gr A B, [Γ |- A], [Γ,, A |- B], [Γ |- a : A] & [Γ |- b : B[a..]]]
    | tFst gr p => ∑ A B, T = A × [Γ |- p : tSig gr A B]
    | tSnd gr p => ∑ A B, T = B[(tFst gr p)..] × [Γ |- p : tSig gr A B]
    | tId A x y => [× T = U, [Γ |- A : U], [Γ |- x : A] & [Γ |- y : A]]
    | tRefl A x y p => [× T = tId A x y, [Γ |- A], [Γ |- x : A], [Γ |- y : A] & [Γ |- p : tPrf (tEq A x y)]]
    | tIdElim A x P hr y e => 
      [× T = P[e .: y..], [Γ |- A], [Γ |- x : A], [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P], [Γ |- hr : P[(reflAt A x) .: x..]], [Γ |- y : A] & [Γ |- e : tId A x y]]
    | tSigW gr A B => [× T = U, [Γ |- A : U] & [Γ ,, A |- B : U]]
    | tPairW gr A B a b =>
     [× T = tSigW gr A B, [Γ |- A], [Γ,, A |- B], [Γ |- a : A] & [Γ |- b : B[a..]]]
    | tProdRec r gr C t u => ∑ A B,
      [× T = C[t..], [Γ |- A], [Γ,, A |- B], [Γ,, tSigW gr A B |- C], [Γ |- t : tSigW gr A B] & [Γ,, A,, B |- u : prodRecMotive gr A B C]]
    | tList A => [× T = U & [Γ |- A : U]]
    | tNil A => [× T = tList A & [Γ |- A]]
    | tCons A hd tl => [× T = tList A, [Γ |- A], [Γ |- hd : A] & [Γ |- tl : tList A]]
    | tListElim gp gq gr A P hn hc l =>
      [× T = P[l..], [Γ |- A], [Γ,, tList A |- P], [Γ |- hn : P[(tNil A)..]], [Γ |- hc : elimConsHypTy gp gq gr A P] & [Γ |- l : tList A]]
    | tProp => False
    | tPrf P => [× T = U & [Γ |- P : tProp]]
    | tPall A B => [× T = tProp, [Γ |- A] & [Γ,, A |- B : tProp]]
    | tPlam A t => ∑ B, [× T = tPrf (tPall A B), [Γ |- A], [Γ,, A |- B : tProp] & [Γ,, A |- t : tPrf B]]
    | tPapp f a => ∑ A B, [× T = tPrf B[a..], [Γ |- A], [Γ,, A |- B : tProp], [Γ |- f : tPrf (tPall A B)] & [Γ |- a : A]]
    | tPAbsurd A e => [× T = A, [Γ |- A] & [Γ |- e : tPrf pFalse]]
    | tEq A a b => [× T = tProp, [Γ |- A], [Γ |- a : A] & [Γ |- b : A]]
    | tEqTy A B => [× T = tProp, [Γ |- A] & [Γ |- B]]
    | tEqRefl A a => [× T = tPrf (tEq A a a), [Γ |- A] & [Γ |- a : A]]
    | tEqTyRefl A => T = tPrf (tEqTy A A) × [Γ |- A]
    | tEqTransp A a P b e d =>
      [× T = tPrf P[b..], [Γ |- A], [Γ |- a : A], [Γ,, A |- P : tProp], [Γ |- b : A],
        [Γ |- e : tPrf (tEq A a b)] & [Γ |- d : tPrf P[a..]]]
    | tCast A B e t => [× T = B, [Γ |- A], [Γ |- B], [Γ |- e : tPrf (tEqTy A B)] & [Γ |- t : A]]
  end.

(* Use `termGen` from later on instead after this file. *)
Lemma _termGen Γ t A :
  [Γ |- t : A] ->
  ∑ A', (termGenData Γ t A') × ((A' = A) + [Γ |- A' ≅ A]).
Proof.
  induction 1.
  all: try (eexists ; split ; [..|left ; reflexivity] ; cbn ; by_prod_splitter).
  + destruct IHTypingDecl as [? [? [-> | ]]].
    * prod_splitter; tea; now right.
    * prod_splitter; tea; right; now eapply TypeTrans.
Qed.

Lemma prod_ty_inv {gr} Γ A B :
  [Γ |- tProd gr A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; now econstructor.
Qed.

Lemma sig_ty_inv {gr} Γ A B :
  [Γ |- tSig gr A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; now econstructor.
Qed.

Lemma sigW_ty_inv {gr} Γ A B :
  [Γ |- tSigW gr A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; now econstructor.
Qed.

Lemma list_ty_inv Γ A :
  [Γ |- tList A] -> [Γ |- A].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    now econstructor.
Qed.

Lemma id_ty_inv Γ A x y :
  [Γ |- tId A x y] ->
  [× [Γ |- A], [Γ |- x : A] & [Γ |- y : A]].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  - easy.
  - eapply _termGen in H as (?&[]&_) ; subst.
    split ; try easy ; now econstructor.
Qed.

Lemma neutral_ty_inv Γ A :
  [Γ |- A] -> whne A -> [Γ |- A : U].
Proof.
  intros Hty Hne.
  inversion Hty ; subst ; refold.
  all: try now inversion Hne.
  easy.
Qed.