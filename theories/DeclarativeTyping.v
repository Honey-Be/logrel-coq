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
          is0 gr = false ->
          [ Γ |- tProd gr A B ]
      | wfTypeProd0 {Γ} {gr A B B0} :
          [ Γ |- A ] ->
          [Γ ,, A |- B ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [ Γ |- B0 ] ->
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
          is0 gr = false ->
          [ Γ |- tSig gr A B ]
      | wfTypeSig0 {Γ} {gr A B B0} :
          [ Γ |- A ] ->
          [Γ ,, A |- B ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [ Γ |- B0 ] ->
          [ Γ |- tSig gr A B ]
      | wftTypeId {Γ} {A x y} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- tId A x y]
      | wfTypeSigW {Γ} {gr A B} :
          [ Γ |- A ] ->
          [Γ ,, A |- B ] ->
          is0 gr = false ->
          [ Γ |- tSigW gr A B ]
      | wfTypeSigW0 {Γ} {gr A B B0} :
          [ Γ |- A ] ->
          [Γ ,, A |- B ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [ Γ |- B0 ] ->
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
          is0 gr = false ->
          [ Γ |- tProd gr A B : U ]
      | wfTermProd0 {Γ} {gr A B B0} :
          [ Γ |- A : U] ->
          [Γ ,, A |- B : U ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [ Γ |- B0 : U ] ->
          [ Γ |- tProd gr A B : U ]
      | wfTermLam {Γ} {gr A B t} :
          [ Γ |- A ] ->
          [ Γ ,, A |- t : B ] ->
          is0 gr = false ->
          [ Γ |- tLambda gr A t : tProd gr A B]
      (** Stage O: the body of a grade-0 λ does not use its variable. *)
      | wfTermLam0 {Γ} {gr A B t B0 t0} :
          [ Γ |- A ] ->
          [ Γ ,, A |- t : B ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          t = t0⟨↑⟩ ->
          [ Γ |- t0 : B0 ] ->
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
        (** Stage O: at [gp] zero the step type's outer [Π] is non-dependent, so the motive
            is constant. *)
        Shaped (is0 gp) P ->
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
        is0 gr = false ->
        [ Γ |- tSig gr A B : U ]
      | wfTermSig0 {Γ} {gr A B B0} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        is0 gr = true ->
        B = B0⟨↑⟩ ->
        [ Γ |- B0 : U ] ->
        [ Γ |- tSig gr A B : U ]
      | wfTermPair {Γ} {gr A B a b} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = false ->
        [Γ |- tPair gr A B a b : tSig gr A B]
      | wfTermPair0 {Γ} {gr A B a b B0} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = true ->
        B = B0⟨↑⟩ ->
        [Γ |- B0] ->
        [Γ |- tPair gr A B a b : tSig gr A B]
      (** Stage O: the first projection of a grade-0 pair is not typable. *)
      | wfTermFst {Γ gr A B p} :
        [Γ |- p : tSig gr A B] ->
        is0 gr = false ->
        [Γ |- tFst gr p : A]
      | wfTermSnd {Γ gr A B p} :
        [Γ |- p : tSig gr A B] ->
        [Γ |- tSnd gr p : B[(tFst gr p)..]]
      | wfTermId {Γ} {A x y} :
          [Γ |- A : U] ->
          [Γ |- x : A] ->
          [Γ |- y : A] ->
          [Γ |- tId A x y : U]
      | wfTermRefl {Γ A x} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ |- tRefl A x : tId A x x]
      | wfTermIdElim {Γ A x P hr y e} :
          [Γ |- A] ->
          [Γ |- x : A] ->
          [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
          [Γ |- hr : P[tRefl A x .: x..]] ->
          [Γ |- y : A] ->
          [Γ |- e : tId A x y] ->
          [Γ |- tIdElim A x P hr y e : P[e .: y..]]
      | wfTermSigW {Γ} {gr A B} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        is0 gr = false ->
        [ Γ |- tSigW gr A B : U ]
      | wfTermSigW0 {Γ} {gr A B B0} :
        [ Γ |- A : U] ->
        [Γ ,, A |- B : U ] ->
        is0 gr = true ->
        B = B0⟨↑⟩ ->
        [ Γ |- B0 : U ] ->
        [ Γ |- tSigW gr A B : U ]
      | wfTermPairW {Γ} {gr A B a b} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = false ->
        [Γ |- tPairW gr A B a b : tSigW gr A B]
      | wfTermPairW0 {Γ} {gr A B a b B0} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = true ->
        B = B0⟨↑⟩ ->
        [Γ |- B0] ->
        [Γ |- tPairW gr A B a b : tSigW gr A B]
      | wfTermProdRec {Γ r gr A B C t u} :
        [Γ |- A] ->
        [Γ,, A |- B] ->
        [Γ,, tSigW gr A B |- C] ->
        [Γ |- t : tSigW gr A B] ->
        [Γ,, A,, B |- u : prodRecMotive gr A B C] ->
        (** Stage O: the [Σʷ] type is well formed. At grade 0 it cannot be rebuilt from [A] and
            [B] (its codomain must be shaped), and stability by weakening needs it, as for the
            parameters of [TermIdElim]. It follows from the motive's context once inversion is
            available. *)
        [Γ |- tSigW gr A B] ->
        (** Stage O: at grade 0 the branch does not use the first component. *)
        ShapedU (is0 gr) u ->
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
        (** Stage O: at [gp] or [gq] zero the motive is constant. *)
        Shaped (is0 gp || is0 gq) P ->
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
          is0 gr = false ->
          [ Γ |- tProd gr A C ≅ tProd gr B D]
      | TypePiCong0 {Γ} {gr A B C D C0 D0} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          is0 gr = true ->
          C = C0⟨↑⟩ ->
          D = D0⟨↑⟩ ->
          [ Γ |- C0 ≅ D0] ->
          [ Γ |- tProd gr A C ≅ tProd gr B D]
      | TypeSigCong {Γ} {gr A B C D} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          is0 gr = false ->
          [ Γ |- tSig gr A C ≅ tSig gr B D]
      | TypeSigCong0 {Γ} {gr A B C D C0 D0} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          is0 gr = true ->
          C = C0⟨↑⟩ ->
          D = D0⟨↑⟩ ->
          [ Γ |- C0 ≅ D0] ->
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
          is0 gr = false ->
          [ Γ |- tSigW gr A C ≅ tSigW gr B D]
      | TypeSigWCong0 {Γ} {gr A B C D C0 D0} :
          [ Γ |- A] ->
          [ Γ |- A ≅ B] ->
          [ Γ ,, A |- C ≅ D] ->
          is0 gr = true ->
          C = C0⟨↑⟩ ->
          D = D0⟨↑⟩ ->
          [ Γ |- C0 ≅ D0] ->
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
              is0 gr = false ->
              [ Γ |- tApp gr (tLambda gr A t) a ≅ t[a..] : B[a..] ]
      | TermBRed0 {Γ} {gr a t A B B0 t0} :
              [ Γ |- A ] ->
              [ Γ ,, A |- t : B ] ->
              [ Γ |- a : A ] ->
              is0 gr = true ->
              B = B0⟨↑⟩ ->
              t = t0⟨↑⟩ ->
              [ Γ |- t0 : B0 ] ->
              [ Γ |- tApp gr (tLambda gr A t) a ≅ t[a..] : B[a..] ]
      | TermPiCong {Γ} {gr A B C D} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ B : U ] ->
          [ Γ ,, A |- C ≅ D : U ] ->
          is0 gr = false ->
          [ Γ |- tProd gr A C ≅ tProd gr B D : U ]
      | TermPiCong0 {Γ} {gr A B C D C0 D0} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ B : U ] ->
          [ Γ ,, A |- C ≅ D : U ] ->
          is0 gr = true ->
          C = C0⟨↑⟩ ->
          D = D0⟨↑⟩ ->
          [ Γ |- C0 ≅ D0 : U ] ->
          [ Γ |- tProd gr A C ≅ tProd gr B D : U ]
      | TermAppCong {Γ} {gr a b f g A B} :
          [ Γ |- f ≅ g : tProd gr A B ] ->
          [ Γ |- a ≅ b : A ] ->
          [ Γ |- tApp gr f a ≅ tApp gr g b : B[a..] ]
      (** Stage O: grade-0 arguments are irrelevant. *)
      | TermAppIrr0 {Γ} {gr f f' a a' A B B0} :
          [ Γ |- f ≅ f' : tProd gr A B ] ->
          [ Γ |- a : A ] ->
          [ Γ |- a' : A ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [ Γ |- tApp gr f a ≅ tApp gr f' a' : B0 ]
      | TermLambdaCong {Γ} {gr t u A A' A'' B} :
          [ Γ |- A ] ->
          [ Γ |- A ≅ A' ] ->
          [ Γ |- A ≅ A'' ] ->
          [ Γ,, A |- t ≅ u : B ] ->
          is0 gr = false ->
          [ Γ |- tLambda gr A' t ≅ tLambda gr A'' u : tProd gr A B ]
      | TermFunEta {Γ} {gr f A B} :
          [ Γ |- f : tProd gr A B ] ->
          is0 gr = false ->
          [ Γ |- tLambda gr A (eta_expand gr f) ≅ f : tProd gr A B ]
      (** Stage O: η at grade 0 ([λ0 x. f·0 x] is not typable) is extensionality. The
          domain is well formed, as in [TermLambdaCong]: stability by weakening needs it. *)
      | TermFunExt0 {Γ} {gr f g A B B0} :
          [ Γ |- A ] ->
          [ Γ |- f : tProd gr A B ] ->
          [ Γ |- g : tProd gr A B ] ->
          [ Γ ,, A |- eta_expand gr f ≅ eta_expand gr g : B0⟨↑⟩ ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [ Γ |- f ≅ g : tProd gr A B ]
      | TermSuccCong {Γ} {n n'} :
          [Γ |- n ≅ n' : tNat] ->
          [Γ |- tSucc n ≅ tSucc n' : tNat]
      | TermNatElimCong {Γ gp gq P P' hz hz' hs hs' n n'} :
          [Γ ,, tNat |- P ≅ P'] ->
          [Γ |- hz ≅ hz' : P[tZero..]] ->
          [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] ->
          [Γ |- n ≅ n' : tNat] ->
          Shaped (is0 gp) P ->
          Shaped (is0 gp) P' ->
          [Γ |- tNatElim gp gq P hz hs n ≅ tNatElim gp gq P' hz' hs' n' : P[n..]]
      | TermNatElimZero {Γ gp gq P hz hs} :
          [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] ->
          [Γ |- hs : elimSuccHypTy gp gq P] ->
          Shaped (is0 gp) P ->
          [Γ |- tNatElim gp gq P hz hs tZero ≅ hz : P[tZero..]]
      | TermNatElimSucc {Γ gp gq P hz hs n} :
          [Γ ,, tNat |- P ] ->
          [Γ |- hz : P[tZero..]] ->
          [Γ |- hs : elimSuccHypTy gp gq P] ->
          [Γ |- n : tNat] ->
          Shaped (is0 gp) P ->
          [Γ |- tNatElim gp gq P hz hs (tSucc n) ≅ tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n) : P[(tSucc n)..]]
      | TermEmptyElimCong {Γ P P' e e'} :
          [Γ ,, tEmpty |- P ≅ P'] ->
          [Γ |- e ≅ e' : tEmpty] ->
          [Γ |- tEmptyElim P e ≅ tEmptyElim P' e' : P[e..]]
      | TermSigCong {Γ} {gr A A' B B'} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] ->
          is0 gr = false ->
          [ Γ |- tSig gr A B ≅ tSig gr A' B' : U ]
      | TermSigCong0 {Γ} {gr A A' B B' B0 B0'} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          B' = B0'⟨↑⟩ ->
          [ Γ |- B0 ≅ B0' : U ] ->
          [ Γ |- tSig gr A B ≅ tSig gr A' B' : U ]
      | TermPairCong {Γ gr A A' A'' B B' B'' a a' b b'} :
          [Γ |- A] ->
          [Γ |- A ≅ A'] ->
          [Γ |- A ≅ A''] ->
          [Γ,, A |- B ≅ B'] ->
          [Γ,, A |- B ≅ B''] ->
          [Γ |- a ≅ a' : A] ->
          [Γ |- b ≅ b' : B[a..]] ->
          is0 gr = false ->
          [Γ |- tPair gr A' B' a b ≅ tPair gr A'' B'' a' b' : tSig gr A B]
      | TermPairEta {Γ} {gr A B p} :
          [Γ |- p : tSig gr A B] ->
          is0 gr = false ->
          [Γ |- tPair gr A B (tFst gr p) (tSnd gr p) ≅ p : tSig gr A B]
      (** Stage O: η at grade 0 compares second components only. *)
      | TermSigExt0 {Γ} {gr A B B0 p q} :
          [Γ |- p : tSig gr A B] ->
          [Γ |- q : tSig gr A B] ->
          [Γ |- tSnd gr p ≅ tSnd gr q : B0] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          [Γ |- p ≅ q : tSig gr A B]
      | TermFstCong {Γ gr A B p p'} :
        [Γ |- p ≅ p' : tSig gr A B] ->
        is0 gr = false ->
        [Γ |- tFst gr p ≅ tFst gr p' : A]
      | TermFstBeta {Γ gr A B a b} :
        [Γ |- A] ->
        [Γ ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = false ->
        [Γ |- tFst gr (tPair gr A B a b) ≅ a : A]
      | TermSndCong {Γ gr A B p p'} :
        [Γ |- p ≅ p' : tSig gr A B] ->
        [Γ |- tSnd gr p ≅ tSnd gr p' : B[(tFst gr p)..]]
      | TermSndBeta {Γ gr A B a b} :
        [Γ |- A] ->
        [Γ ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = false ->
        [Γ |- tSnd gr (tPair gr A B a b) ≅ b : B[(tFst gr (tPair gr A B a b))..]]
      | TermSndBeta0 {Γ gr A B a b B0} :
        [Γ |- A] ->
        [Γ ,, A |- B] ->
        [Γ |- a : A] ->
        [Γ |- b : B[a..]] ->
        is0 gr = true ->
        B = B0⟨↑⟩ ->
        [Γ |- B0] ->
        [Γ |- tSnd gr (tPair gr A B a b) ≅ b : B[(tFst gr (tPair gr A B a b))..]]
      | TermIdCong {Γ A A' x x' y y'} :
        (* [Γ |- A] -> ?  *)
        [Γ |- A ≅ A' : U] ->
        [Γ |- x ≅ x' : A] ->
        [Γ |- y ≅ y' : A] ->
        [Γ |- tId A x y ≅ tId A' x' y' : U ]
      | TermReflCong {Γ A A' x x'} :
        [Γ |- A ≅ A'] ->
        [Γ |- x ≅ x' : A] ->
        [Γ |- tRefl A x ≅ tRefl A' x' : tId A x x]
      | TermIdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
        (* Parameters well formed: required for stability by weakening,
          in order to show that the context Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)
          remains well-formed under weakenings *)
        [Γ |- A] ->
        [Γ |- x : A] ->
        [Γ |- A ≅ A'] ->
        [Γ |- x ≅ x' : A] ->
        [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
        [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
        [Γ |- y ≅ y' : A] ->
        [Γ |- e ≅ e' : tId A x y] ->
        [Γ |- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]]
      | TermIdElimRefl {Γ A x P hr y A' z} :
        [Γ |- A] ->
        [Γ |- x : A] ->
        [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
        [Γ |- hr : P[tRefl A x .: x..]] ->
        [Γ |- y : A] ->
        [Γ |- A'] ->
        [Γ |- z : A] ->
        [Γ |- A ≅ A'] ->
        [Γ |- x ≅ y : A] ->
        [Γ |- x ≅ z : A] ->
        [Γ |- tIdElim A x P hr y (tRefl A' z) ≅ hr : P[tRefl A' z .: y..]]
      | TermSigWCong {Γ} {gr A A' B B'} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] ->
          is0 gr = false ->
          [ Γ |- tSigW gr A B ≅ tSigW gr A' B' : U ]
      | TermSigWCong0 {Γ} {gr A A' B B' B0 B0'} :
          [ Γ |- A : U] ->
          [ Γ |- A ≅ A' : U ] ->
          [ Γ ,, A |- B ≅ B' : U ] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          B' = B0'⟨↑⟩ ->
          [ Γ |- B0 ≅ B0' : U ] ->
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
          is0 gr = false ->
          [Γ |- tPairW gr A' B' a b ≅ tPairW gr A'' B'' a' b' : tSigW gr A B]
      (** Stage O: the first components of grade-0 weak pairs are not compared. *)
      | TermPairWCong0 {Γ gr A A' A'' B B' B'' a a' b b' B0 B0' B0''} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ |- A'] ->
          [Γ,, A' |- B'] ->
          [Γ |- A''] ->
          [Γ,, A'' |- B''] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A' B'] ->
          [Γ |- tSigW gr A B ≅ tSigW gr A'' B''] ->
          [Γ |- b ≅ b' : B[a..]] ->
          [Γ |- a : A'] ->
          [Γ |- b : B'[a..]] ->
          [Γ |- a' : A''] ->
          [Γ |- b' : B''[a'..]] ->
          is0 gr = true ->
          B = B0⟨↑⟩ ->
          B' = B0'⟨↑⟩ ->
          B'' = B0''⟨↑⟩ ->
          [Γ |- B0] ->
          [Γ |- B0'] ->
          [Γ |- B0''] ->
          [Γ |- tPairW gr A' B' a b ≅ tPairW gr A'' B'' a' b' : tSigW gr A B]
      | TermProdRecCong {Γ r gr A B C C' t t' u u'} :
          [Γ |- A] ->
          [Γ,, A |- B] ->
          [Γ,, tSigW gr A B |- C ≅ C'] ->
          [Γ |- t ≅ t' : tSigW gr A B] ->
          [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] ->
          [Γ |- tSigW gr A B] ->
          ShapedU (is0 gr) u ->
          ShapedU (is0 gr) u' ->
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
          [Γ |- tSigW gr A B] ->
          ShapedU (is0 gr) u ->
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
          Shaped (is0 gp || is0 gq) P ->
          Shaped (is0 gp || is0 gq) P' ->
          [Γ |- tListElim gp gq gr A P hn hc l ≅ tListElim gp gq gr A' P' hn' hc' l' : P[l..]]
      | TermListElimNil {Γ gp gq gr A P hn hc A'} :
          [Γ |- A] ->
          [Γ,, tList A |- P] ->
          [Γ |- hn : P[(tNil A)..]] ->
          [Γ |- hc : elimConsHypTy gp gq gr A P] ->
          [Γ |- A'] ->
          [Γ |- A ≅ A'] ->
          Shaped (is0 gp || is0 gq) P ->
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
          Shaped (is0 gp || is0 gq) P ->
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

  (** Stage O: grade-0 arguments are not compared. *)
  | neuConvApp0 {gr} A B B0 n n' a a' :
      [Γ |- n ~ n' : tProd gr A B] ->
      [Γ |- a : A] ->
      [Γ |- a' : A] ->
      is0 gr = true ->
      B = B0⟨↑⟩ ->
      [Γ |- tApp gr n a ~ tApp gr n' a' : B0]

  | neuConvNat {gp gq P P' hz hz' hs hs' n n'} :
      [Γ |- n ~ n' : tNat] ->
      [Γ ,, tNat |- P ≅ P'] ->
      [Γ |- hz ≅ hz' : P[tZero..]] ->
      [Γ |- hs ≅ hs' : elimSuccHypTy gp gq P] ->
      Shaped (is0 gp) P ->
      Shaped (is0 gp) P' ->
      [Γ |- tNatElim gp gq P hz hs n ~ tNatElim gp gq P' hz' hs' n' : P[n..]]

  | neuConvEmpty {P P' e e'} :
      [Γ ,, tEmpty |- P ≅ P'] ->
      [Γ |- e ~ e' : tEmpty] ->
      [Γ |- tEmptyElim P e ~ tEmptyElim P' e' : P[e..]]

  | neuConvFst {gr A B p p'} :
      [Γ |- p ~ p' : tSig gr A B] ->
      is0 gr = false ->
      [Γ |- tFst gr p ~ tFst gr p' : A]

  | neuConvSnd {gr A B p p'} :
      [Γ |- p ~ p' : tSig gr A B] ->
      [Γ |- tSnd gr p ~ tSnd gr p' : B[(tFst gr p)..]]

  | neuConvId {A A' x x' P P' hr hr' y y' e e'} :
      [Γ |- A ≅ A'] ->
      [Γ |- x ≅ x' : A] ->
      [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
      [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
      [Γ |- y ≅ y' : A] ->
      [Γ |- e ~ e' : tId A x y] ->
      [Γ |- tIdElim A x P hr y e ~ tIdElim A' x' P' hr' y' e' : P[e .: y..]]

  | neuConvProdRec {r gr A B C C' n n' u u'} :
      [Γ,, tSigW gr A B |- C ≅ C'] ->
      [Γ |- n ~ n' : tSigW gr A B] ->
      [Γ,, A,, B |- u ≅ u' : prodRecMotive gr A B C] ->
      ShapedU (is0 gr) u ->
      ShapedU (is0 gr) u' ->
      [Γ |- tProdRec r gr C n u ~ tProdRec r gr C' n' u' : C[n..]]

  | neuConvListElim {gp gq gr A A' P P' hn hn' hc hc' n n'} :
      [Γ |- A ≅ A'] ->
      [Γ,, tList A |- P ≅ P'] ->
      [Γ |- hn ≅ hn' : P[(tNil A)..]] ->
      [Γ |- hc ≅ hc' : elimConsHypTy gp gq gr A P] ->
      [Γ |- n ~ n' : tList A] ->
      Shaped (is0 gp || is0 gq) P ->
      Shaped (is0 gp || is0 gq) P' ->
      [Γ |- tListElim gp gq gr A P hn hc n ~ tListElim gp gq gr A' P' hn' hc' n' : P[n..]]

  | neuConvPAbsurd {A A' e e'} :
      [Γ |- A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- e : tPrf pFalse] ->
      [Γ |- e' : tPrf pFalse] ->
      [Γ |- tPAbsurd A e ~ tPAbsurd A' e' : A]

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
    | tRefl A x => [× T = tId A x x, [Γ |- A] & [Γ |- x : A]]
    | tIdElim A x P hr y e => 
      [× T = P[e .: y..], [Γ |- A], [Γ |- x : A], [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P], [Γ |- hr : P[tRefl A x .: x..]], [Γ |- y : A] & [Γ |- e : tId A x y]]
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
  1,2: easy.
  match goal with H : [_ |- _ : U] |- _ => eapply _termGen in H as (?&[]&_) end; subst.
  split ; now econstructor.
Qed.

Lemma sig_ty_inv {gr} Γ A B :
  [Γ |- tSig gr A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  1,2: easy.
  match goal with H : [_ |- _ : U] |- _ => eapply _termGen in H as (?&[]&_) end; subst.
  split ; now econstructor.
Qed.

Lemma sigW_ty_inv {gr} Γ A B :
  [Γ |- tSigW gr A B] ->
  [Γ |- A] × [Γ,, A |- B].
Proof.
  intros Hty.
  inversion Hty ; subst ; refold.
  1,2: easy.
  match goal with H : [_ |- _ : U] |- _ => eapply _termGen in H as (?&[]&_) end; subst.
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
(** ** Stage O: grade-aware generation *)

(** [termGenData] does not depend on grades: the grade-0 twins keep the premises of the rules
they double. [termGen0Data] records what the last non-conversion rule adds at grade 0: the
shape of a grade-0 codomain (body, second-component type) with its premise in [Γ], the
shape side conditions of the eliminators, and the non-zero grade of a typable [tFst]. None of
this needs weakening: it is read off the rules. *)

Definition termGen0Data (Γ : context) (t T : term) : Type :=
  match t with
    | tProd gr A B => is0 gr = true -> ∑ B0, B = B0⟨↑⟩ × [Γ |- B0 : U]
    | tLambda gr A t => is0 gr = true ->
        ∑ B0 t0, [× T = tProd gr A B0⟨↑⟩, t = t0⟨↑⟩ & [Γ |- t0 : B0]]
    | tNatElim gp gq P hz hs n => Shaped (is0 gp) P
    | tSig gr A B => is0 gr = true -> ∑ B0, B = B0⟨↑⟩ × [Γ |- B0 : U]
    | tPair gr A B a b => is0 gr = true -> ∑ B0, B = B0⟨↑⟩ × [Γ |- B0]
    | tFst gr p => is0 gr = false
    | tSigW gr A B => is0 gr = true -> ∑ B0, B = B0⟨↑⟩ × [Γ |- B0 : U]
    | tPairW gr A B a b => is0 gr = true -> ∑ B0, B = B0⟨↑⟩ × [Γ |- B0]
    | tProdRec r gr C t u => ShapedU (is0 gr) u
    | tListElim gp gq gr A P hn hc l => Shaped (is0 gp || is0 gq) P
    | _ => True
  end.

Lemma _termGen0 Γ t A :
  [Γ |- t : A] ->
  ∑ A', [× termGenData Γ t A', termGen0Data Γ t A' & ((A' = A) + [Γ |- A' ≅ A])].
Proof.
  induction 1.
  all: try solve [eexists ; split ;
    [ cbn ; by_prod_splitter
    | cbn ; first
      [ exact I
      | assumption
      | intros ?; congruence
      | intros _ ; subst ; prod_splitter ; first [reflexivity | eassumption] ]
    | left ; reflexivity ]].
  destruct IHTypingDecl as [? [? ? [-> | ]]].
  - eexists ; split ; tea ; now right.
  - eexists ; split ; tea ; right ; now eapply TypeTrans.
Qed.

(** *** The first projection of a grade-0 pair is not typable *)

Lemma fst_ty_grade {Γ gr p A} : [Γ |- tFst gr p : A] -> is0 gr = false.
Proof.
  intros H; eapply _termGen0 in H as (?&[_ h _]); exact h.
Qed.

Lemma fst0_untypable {Γ gr p A} : is0 gr = true -> [Γ |- tFst gr p : A] -> False.
Proof.
  intros e H; apply fst_ty_grade in H; congruence.
Qed.

(** *** Shape inversions of the grade-0 type formers *)

Lemma prod0_ty_inv {gr} Γ A B :
  [Γ |- tProd gr A B] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A], [Γ,, A |- B] & [Γ |- B0]].
Proof.
  intros Hty e.
  inversion Hty ; subst ; refold.
  - congruence.
  - eexists ; split ; tea ; reflexivity.
  - match goal with H : [_ |- _ : U] |- _ => eapply _termGen0 in H as (?&[[-> ? ?] h _]) end.
    destruct (h e) as [B0 [-> ?]].
    eexists ; split ; [reflexivity|..] ; now econstructor.
Qed.

Lemma sig0_ty_inv {gr} Γ A B :
  [Γ |- tSig gr A B] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A], [Γ,, A |- B] & [Γ |- B0]].
Proof.
  intros Hty e.
  inversion Hty ; subst ; refold.
  - congruence.
  - eexists ; split ; tea ; reflexivity.
  - match goal with H : [_ |- _ : U] |- _ => eapply _termGen0 in H as (?&[[-> ? ?] h _]) end.
    destruct (h e) as [B0 [-> ?]].
    eexists ; split ; [reflexivity|..] ; now econstructor.
Qed.

Lemma sigW0_ty_inv {gr} Γ A B :
  [Γ |- tSigW gr A B] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A], [Γ,, A |- B] & [Γ |- B0]].
Proof.
  intros Hty e.
  inversion Hty ; subst ; refold.
  - congruence.
  - eexists ; split ; tea ; reflexivity.
  - match goal with H : [_ |- _ : U] |- _ => eapply _termGen0 in H as (?&[[-> ? ?] h _]) end.
    destruct (h e) as [B0 [-> ?]].
    eexists ; split ; [reflexivity|..] ; now econstructor.
Qed.

(** The same at the level of terms of [U]. *)

Lemma prod0_tm_inv {gr} Γ A B T :
  [Γ |- tProd gr A B : T] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A : U], [Γ,, A |- B : U], [Γ |- B0 : U] & ((U = T) + [Γ |- U ≅ T])].
Proof.
  intros H e; eapply _termGen0 in H as (?&[[-> ? ?] h c]).
  destruct (h e) as [B0 [-> ?]].
  eexists ; split ; tea ; reflexivity.
Qed.

Lemma sig0_tm_inv {gr} Γ A B T :
  [Γ |- tSig gr A B : T] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A : U], [Γ,, A |- B : U], [Γ |- B0 : U] & ((U = T) + [Γ |- U ≅ T])].
Proof.
  intros H e; eapply _termGen0 in H as (?&[[-> ? ?] h c]).
  destruct (h e) as [B0 [-> ?]].
  eexists ; split ; tea ; reflexivity.
Qed.

Lemma sigW0_tm_inv {gr} Γ A B T :
  [Γ |- tSigW gr A B : T] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A : U], [Γ,, A |- B : U], [Γ |- B0 : U] & ((U = T) + [Γ |- U ≅ T])].
Proof.
  intros H e; eapply _termGen0 in H as (?&[[-> ? ?] h c]).
  destruct (h e) as [B0 [-> ?]].
  eexists ; split ; tea ; reflexivity.
Qed.

(** *** Generation for grade-0 λ and pairs *)

Lemma lam0_gen {Γ gr A t T} :
  [Γ |- tLambda gr A t : T] -> is0 gr = true ->
  ∑ B0 t0, [× t = t0⟨↑⟩, [Γ |- A], [Γ,, A |- t : B0⟨↑⟩], [Γ |- t0 : B0] &
    ((tProd gr A B0⟨↑⟩ = T) + [Γ |- tProd gr A B0⟨↑⟩ ≅ T])].
Proof.
  intros H e; eapply _termGen0 in H as (?&[[B [-> ? ?]] h c]).
  destruct (h e) as (B0 & t1 & [eT -> ?]).
  injection eT as ->.
  do 2 eexists ; split ; tea ; reflexivity.
Qed.

Lemma pair0_gen {Γ gr A B a b T} :
  [Γ |- tPair gr A B a b : T] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A], [Γ,, A |- B], [Γ |- B0], [Γ |- a : A], [Γ |- b : B0] &
    ((tSig gr A B = T) + [Γ |- tSig gr A B ≅ T])].
Proof.
  intros H e; eapply _termGen0 in H as (?&[[-> ? ? ? hb] h c]).
  destruct (h e) as [B0 [-> ?]].
  rewrite shift_one_eq in hb.
  eexists ; split ; tea ; reflexivity.
Qed.

Lemma pairW0_gen {Γ gr A B a b T} :
  [Γ |- tPairW gr A B a b : T] -> is0 gr = true ->
  ∑ B0, [× B = B0⟨↑⟩, [Γ |- A], [Γ,, A |- B], [Γ |- B0], [Γ |- a : A], [Γ |- b : B0] &
    ((tSigW gr A B = T) + [Γ |- tSigW gr A B ≅ T])].
Proof.
  intros H e; eapply _termGen0 in H as (?&[[-> ? ? ? hb] h c]).
  destruct (h e) as [B0 [-> ?]].
  rewrite shift_one_eq in hb.
  eexists ; split ; tea ; reflexivity.
Qed.

(** The shape side conditions of the eliminators, read off their typing. *)

Lemma natElim_shape {Γ gp gq P hz hs n T} :
  [Γ |- tNatElim gp gq P hz hs n : T] -> Shaped (is0 gp) P.
Proof.
  intros H; eapply _termGen0 in H as (?&[_ h _]); exact h.
Qed.

Lemma listElim_shape {Γ gp gq gr A P hn hc l T} :
  [Γ |- tListElim gp gq gr A P hn hc l : T] -> Shaped (is0 gp || is0 gq) P.
Proof.
  intros H; eapply _termGen0 in H as (?&[_ h _]); exact h.
Qed.

Lemma prodRec_shape {Γ r gr C t u T} :
  [Γ |- tProdRec r gr C t u : T] -> ShapedU (is0 gr) u.
Proof.
  intros H; eapply _termGen0 in H as (?&[_ h _]); exact h.
Qed.
