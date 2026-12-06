(** * LogRel.Fundamental: declarative typing implies the logical relation, for any generic instance. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Syntax Require Import ObsSubst.
From LogRel.Validity.Introductions Require Import Application Universe Pi Lambda Var Nat Empty SimpleArr Sigma Id SigmaW List PropSort Obs.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Printing Primitive Projection Parameters.

(** ** Definitions *)

(** These records bundle together all the validity data: they do not only say that the
relevant relation holds, but also that all its boundaries hold as well. For instance,
FundTm tells that not only the term is valid at a given type, but also that this type is
itself valid, and that the context is as well. This is needed because the definition of
later validity relations depends on earlier ones, and makes using the fundamental lemma
easier, because we can simply invoke it to get all the validity properties we need. *)

Definition FundCon `{GenericTypingProperties}
  (Γ : context) : Type := [||-v Γ ].

Module FundTy.
  Record FundTy `{GenericTypingProperties} {Γ : context} {A : term}
  : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A | VΓ ]
  }.

  Arguments FundTy {_ _ _ _ _ _ _ _ _ _}.
End FundTy.

Export FundTy(FundTy,Build_FundTy).

Module FundTyEq.
  Record FundTyEq `{GenericTypingProperties}
    {Γ : context} {A B : term}
  : Type := {
    VΓ : [||-v Γ ];
    VAB : [ Γ ||-v< one > A ≅ B | VΓ ]
  }.
  Arguments FundTyEq {_ _ _ _ _ _ _ _ _ _}.
End FundTyEq.

Export FundTyEq(FundTyEq,Build_FundTyEq).

Module FundTm.
  Record FundTm `{GenericTypingProperties}
    {Γ : context} {A t : term}
  : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A | VΓ ];
    Vt : [ Γ ||-v< one > t : A | VΓ | VA ];
  }.
  Arguments FundTm {_ _ _ _ _ _ _ _ _ _}.
End FundTm.

Export FundTm(FundTm,Build_FundTm).

Module FundTmEq.
  Record FundTmEq `{GenericTypingProperties}
    {Γ : context} {A t u : term}
  : Type := {
    VΓ : [||-v Γ ];
    VA : [ Γ ||-v< one > A | VΓ ];
    Vtu : [ Γ ||-v< one > t ≅ u : A | VΓ | VA ];
  }.
  Arguments FundTmEq {_ _ _ _ _ _ _ _ _ _}.
End FundTmEq.

Export FundTmEq(FundTmEq,Build_FundTmEq).


Module FundSubst.
  Record FundSubst `{GenericTypingProperties}
    {Γ Δ : context} {wfΓ : [|- Γ]} {σ : nat -> term}
  : Type := {
    VΔ : [||-v Δ ] ;
    Vσ : [VΔ | Γ ||-v σ : Δ | wfΓ] ;
  }.
  Arguments FundSubst {_ _ _ _ _ _ _ _ _ _}.
End FundSubst.

Export FundSubst(FundSubst,Build_FundSubst).

Module FundSubstConv.
  Record FundSubstConv `{GenericTypingProperties}
    {Γ Δ : context} {wfΓ : [|- Γ]} {σ σ' : nat -> term}
  : Type := {
    VΔ : [||-v Δ ] ;
    Veq : [VΔ | Γ ||-v σ ≅ σ' : Δ | wfΓ ] ;
  }.
  Arguments FundSubstConv {_ _ _ _ _ _ _ _ _ _}.
End FundSubstConv.

Export FundSubstConv(FundSubstConv,Build_FundSubstConv).

(** ** The main proof *)

(** Each cases of the fundamental lemma is proven separately, and the final proof simply
brings them all together. *)

Section Fundamental.
  (** We need to have in scope both the declarative instance and a generic one, which we use
  for the logical relation. *)
  Context `{GenericTypingProperties}.
  Import DeclarativeTypingData.

  Lemma FundConNil : FundCon ε.
  Proof. eapply validEmpty. Qed.

  Lemma FundConCons (Γ : context) (A : term)
  (fΓ : FundCon Γ) (fA : FundTy Γ A) : FundCon (Γ,, A).
  Proof.
    destruct fA as [ VΓ VA ].
    eapply validSnoc. exact VA.
  Qed.

  Lemma FundTyU (Γ : context) (fΓ : FundCon Γ) : FundTy Γ U.
  Proof.
    now unshelve (econstructor; eapply UValid).
  Qed.

  Lemma FundTyPi {gr} (Γ : context) (F G : term)
    (fF : FundTy Γ F) (fG : FundTy (Γ,, F) G)
    : FundTy Γ (tProd gr F G).
  Proof.
    destruct fF as [ VΓ VF ]. destruct fG as [ VΓF VG ].
    econstructor.
    unshelve eapply (PiValid VΓ); irrValid.
  Qed.

  Lemma FundTyUniv (Γ : context) (A : term)
    (fA : FundTm Γ U A)
    : FundTy Γ A.
  Proof.
    destruct fA as [ VΓ VU RA]. econstructor.
    now eapply univValid.
  Qed.

  Lemma FundTmVar : forall (Γ : context) (n : nat) decl,
    FundCon Γ ->
    in_ctx Γ n decl -> FundTm Γ decl (tRel n).
  Proof.
    intros Γ n d FΓ hin.
    unshelve econstructor; tea.
    + pose proof (in_ctx_valid hin FΓ) as (?&?&?).
      now eapply lrefl, embValidTyOne.
    + now eapply varnValid.
  Qed.

  Lemma FundTmProd : forall (Γ : context) (gr : grade) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A) U B -> FundTm Γ U (tProd gr A B).
  Proof.
    intros * [] []; econstructor.
    unshelve eapply PiValidU;
    first [now eapply UValid| now eapply univValid| irrValid | tea].
  Qed.

  Lemma FundTmLambda : forall (Γ : context) (gr : grade) (A B t : term),
    FundTy Γ A ->
    FundTm (Γ,, A) B t -> FundTm Γ (tProd gr A B) (tLambda gr A t).
  Proof.
    intros * [] []; econstructor.
    unshelve (eapply lamValid; irrValid); irrValid.
    Unshelve. tea.
  Qed.

  Lemma FundTmApp : forall (Γ : context) (gr : grade) (f a A B : term),
    FundTm Γ (tProd gr A B) f ->
    FundTm Γ A a -> FundTm Γ B[a..] (tApp gr f a).
  Proof.
    intros * [] []; econstructor.
    now eapply appValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmConv : forall (Γ : context) (t A B : term),
    FundTm Γ A t ->
    FundTyEq Γ A B -> FundTm Γ B t.
  Proof.
    intros * [] []; econstructor.
    irrValid.
    Unshelve. tea. irrValid.
  Qed.

  Lemma FundTyEqPiCong : forall (Γ : context) (gr : grade) (A B C D : term),
    FundTy Γ A ->
    FundTyEq Γ A B ->
    FundTyEq (Γ,, A) C D -> FundTyEq Γ (tProd gr A C) (tProd gr B D).
  Proof.
    intros * [] [] []; econstructor.
    eapply PiValid. irrValid.
    Unshelve. all: tea; irrValid.
  Qed.

  Lemma FundTyEqRefl : forall (Γ : context) (A : term),
    FundTy Γ A -> FundTyEq Γ A A.
  Proof.
    intros * []; unshelve econstructor; tea; now eapply reflValidTy.
  Qed.

  Lemma FundTyEqSym : forall (Γ : context) (A B : term),
    FundTyEq Γ A B -> FundTyEq Γ B A.
  Proof.
    intros * [];  unshelve econstructor; tea.
    irrValid.
  Qed.

  Lemma FundTyEqTrans : forall (Γ : context) (A B C : term),
    FundTyEq Γ A B ->
    FundTyEq Γ B C ->
    FundTyEq Γ A C.
  Proof.
    intros * [] []; unshelve econstructor; tea; irrValid.
  Qed.

  Lemma FundTyEqUniv : forall (Γ : context) (A B : term),
    FundTmEq Γ U A B -> FundTyEq Γ A B.
  Proof.
    intros * [?? VAB].
    unshelve econstructor; tea; now eapply univValid.
  Qed.

  Lemma FundTmEqBRed : forall (Γ : context) (gr : grade) (a t A B : term),
    FundTy Γ A ->
    FundTm (Γ,, A) B t ->
    FundTm Γ A a -> FundTmEq Γ B[a..] (tApp gr (tLambda gr A t) a) t[a..].
  Proof.
    intros * [] [] []; econstructor.
    eapply betaValid; irrValid.
    Unshelve. all: cycle 2; irrValid.
  Qed.

  Lemma FundTmEqPiCong : forall (Γ : context) (gr : grade) (A B C D : term),
    FundTm Γ U A ->
    FundTmEq Γ U A B ->
    FundTmEq (Γ,, A) U C D ->
    FundTmEq Γ U (tProd gr A C) (tProd gr B D).
  Proof.
    intros * [] [] [].
    (* assert (VA' : [Γ ||-v<one> A | VΓ]) by now eapply univValid. *)
    assert (VAB : [Γ ||-v<one> A ≅ B | VΓ ]) by now unshelve (eapply univValid; irrValid).
    econstructor. eapply PiValidU; tea; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqAppCong : forall (Γ : context) (gr : grade) (a b f g A B : term),
    FundTmEq Γ (tProd gr A B) f g ->
    FundTmEq Γ A a b ->
    FundTmEq Γ B[a..] (tApp gr f a) (tApp gr g b).
  Proof.
    intros * [? VΠ] [?? Vab]; pose (VB := validΠcod VΠ).
    opector; tea.
    1: unshelve (eapply lrefl, substS; tea; irrValid); irrValid.
    unshelve epose proof (appcongValid (a:=a) (b:=b) Vtu _); [irrValid|].
    (* Completeness issue with irrValid... *)
    (* irrValid. *)
    eapply irrValidTm; tea.
  Qed.

  Lemma FundTmEqLambdaCong : forall (Γ : context) (gr : grade) (t u A A' A'' B : term),
    FundTy Γ A ->
    FundTyEq Γ A A' ->
    FundTyEq Γ A A'' ->
    FundTmEq (Γ,, A) B t u -> FundTmEq Γ (tProd gr A B) (tLambda gr A' t) (tLambda gr A'' u).
  Proof.
    intros * [VΓ] [? VA'] [? VA''] [].
    assert (VAeq : [_ ||-v<one> A' ≅ A'' | VΓ]) by irrValid.
    pose proof (validSnoc _ VA'); pose proof (validSnoc _ VA'').
    assert (VB : [_ ||-v<one> B | validSnoc VΓ VAeq]) by irrValid.
    assert (Vteq : [_ ||-v<one> t ≅ u : _ | _ | VB]) by irrValid.
    pose proof (lamCongValid (gr:=gr) VAeq  VB Vteq).
    econstructor.
    eapply irrValidTm; tea; eapply PiValid; irrValid.
    Unshelve.  all: first [assumption|unshelve eapply PiValid; irrValid| irrValid].
  Qed.

  Lemma FundTmEqFunEta : forall (Γ : context) (gr : grade) (f A B : term),
    FundTm Γ (tProd gr A B) f -> FundTmEq Γ (tProd gr A B) (tLambda gr A (tApp gr f⟨↑⟩ (tRel 0))) f.
  Proof.
  intros * [VΓ VΠ Vf]; econstructor.
  eapply etaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΠdom.
  + now eapply validΠcod.
  Qed.

  Lemma FundTmEqRefl : forall (Γ : context) (t A : term),
    FundTm Γ A t ->
    FundTmEq Γ A t t.
  Proof.
    intros * []; econstructor; tea; now eapply reflValidTm.
  Qed.

  Lemma FundTmEqSym : forall (Γ : context) (t t' A : term),
    FundTmEq Γ A t t' ->
    FundTmEq Γ A t' t.
  Proof.
    intros * []; unshelve econstructor; tea; irrValid.
  Qed.

  Lemma FundTmEqTrans : forall (Γ : context) (t t' t'' A : term),
    FundTmEq Γ A t t' ->
    FundTmEq Γ A t' t'' ->
    FundTmEq Γ A t t''.
  Proof.
    intros * [] []; unshelve econstructor; irrValid.
  Qed.

  Lemma FundTmEqConv : forall (Γ : context) (t t' A B : term),
    FundTmEq Γ A t t' ->
    FundTyEq Γ A B ->
    FundTmEq Γ B t t'.
  Proof.
    intros * [] []; unshelve econstructor; irrValid.
  Qed.

  Lemma FundTyNat : forall Γ : context, FundCon Γ -> FundTy Γ tNat.
  Proof.
    intros ??; unshelve econstructor; tea;  eapply natValid.
  Qed.

  Lemma FundTmNat : forall Γ : context, FundCon Γ -> FundTm Γ U tNat.
  Proof.
    intros ??; unshelve econstructor; tea.
    2: eapply natValidU.
  Qed.

  Lemma FundTmZero : forall Γ : context, FundCon Γ -> FundTm Γ tNat tZero.
  Proof.
    intros; unshelve econstructor; tea.
    2:eapply zeroValid.
  Qed.

  Lemma FundTmSucc : forall (Γ : context) (n : term),
    FundTm Γ tNat n -> FundTm Γ tNat (tSucc n).
  Proof.
    intros * []; unshelve econstructor; tea; now eapply succValid'.
  Qed.

  Lemma FundTmNatElim : forall (Γ : context) (gp gq : grade) (P hz hs n : term),
    FundTy (Γ,, tNat) P ->
    FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy gp gq P) hs ->
    FundTm Γ tNat n -> FundTm Γ P[n..] (tNatElim gp gq P hz hs n).
  Proof.
    intros * [] [] [] []; unshelve econstructor; tea.
    2: eapply natElimValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTyEmpty : forall Γ : context, FundCon Γ -> FundTy Γ tEmpty.
  Proof.
    intros ??; unshelve econstructor; tea;  eapply emptyValid.
  Qed.

  Lemma FundTmEmpty : forall Γ : context, FundCon Γ -> FundTm Γ U tEmpty.
  Proof.
    intros ??; unshelve econstructor; tea.
    2: eapply emptyValidU.
  Qed.

  Lemma FundTmEmptyElim : forall (Γ : context) (P n : term),
    FundTy (Γ,, tEmpty) P ->
    FundTm Γ tEmpty n -> FundTm Γ P[n..] (tEmptyElim P n).
  Proof.
    intros * [] []; unshelve econstructor; tea.
    2: eapply emptyElimValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqSuccCong : forall (Γ : context) (n n' : term),
    FundTmEq Γ tNat n n' -> FundTmEq Γ tNat (tSucc n) (tSucc n').
  Proof.
    intros * []; unshelve econstructor; tea; now eapply succValid'.
  Qed.

  Lemma FundTmEqNatElimCong : forall (Γ : context) (gp gq : grade)
      (P P' hz hz' hs hs' n n' : term),
    FundTyEq (Γ,, tNat) P P' ->
    FundTmEq Γ P[tZero..] hz hz' ->
    FundTmEq Γ (elimSuccHypTy gp gq P) hs hs' ->
    FundTmEq Γ tNat n n' ->
    FundTmEq Γ P[n..] (tNatElim gp gq P hz hs n) (tNatElim gp gq P' hz' hs' n').
  Proof.
    intros * [? VP0] [VΓ0] [] []; opector; tea.
    1: unshelve (eapply lrefl, substS; irrValid); eapply natValid.
    unshelve (eapply irrValidTm; [|eapply natElimCongValid]; irrValid); irrValid.
  Qed.

  Lemma FundTmEqNatElimZero : forall (Γ : context) (gp gq : grade) (P hz hs : term),
    FundTy (Γ,, tNat) P ->
    FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy gp gq P) hs ->
    FundTmEq Γ P[tZero..] (tNatElim gp gq P hz hs tZero) hz.
  Proof.
    intros * [] [] []; unshelve econstructor; tea.
    2: eapply natElimZeroValid; try irrValid.
    Unshelve. irrValid.
  Qed.

  Lemma FundTmEqNatElimSucc : forall (Γ : context) (gp gq : grade) (P hz hs n : term),
    FundTy (Γ,, tNat) P ->
    FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy gp gq P) hs ->
    FundTm Γ tNat n ->
    FundTmEq Γ P[(tSucc n)..] (tNatElim gp gq P hz hs (tSucc n))
      (tApp gq (tApp gp hs n) (tNatElim gp gq P hz hs n)).
  Proof.
    intros * [] [] [] []; unshelve econstructor; tea.
    2: eapply natElimSuccValid; try irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqEmptyElimCong : forall (Γ : context)
      (P P' n n' : term),
    FundTyEq (Γ,, tEmpty) P P' ->
    FundTmEq Γ tEmpty n n' ->
    FundTmEq Γ P[n..] (tEmptyElim P n) (tEmptyElim P' n').
  Proof.
    intros * [? VP0 ] [VΓ0]; opector; tea.
    1: unshelve (eapply lrefl, substS; irrValid); eapply emptyValid.
    eapply irrValidTm.
    2: eapply emptyElimCongValid; irrValid.
    tea.
    Unshelve.  all: first [exact Γ| exact one| eassumption| irrValid].
  Qed.

  Lemma FundTySig : forall (Γ : context) (gr : grade) (A B : term),
  FundTy Γ A -> FundTy (Γ,, A) B -> FundTy Γ (tSig gr A B).
  Proof.
    intros * [] []; unshelve econstructor; tea.
    unshelve eapply SigValid; tea; irrValid.
  Qed.

  Lemma FundTmSig : forall (Γ : context) (gr : grade) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A) U B -> FundTm Γ U (tSig gr A B).
  Proof.
    intros * [] []; unshelve econstructor.
    3:eapply SigValidU; irrValid.
    tea.
    Unshelve. 1: now eapply univValid. irrValid.
  Qed.

  Lemma FundTmPair : forall (Γ : context) (gr : grade) (A B a b : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b -> FundTm Γ (tSig gr A B) (tPair gr A B a b).
  Proof.
    intros * [] [] [] []; unshelve econstructor.
    3: eapply pairValid; irrValid.
    tea.
    Unshelve. 2-4: irrValid.
  Qed.

  Lemma FundTmFst : forall (Γ : context) (gr : grade) (A B p : term),
    FundTm Γ (tSig gr A B) p -> FundTm Γ A (tFst gr p).
  Proof.
    intros * []; unshelve econstructor.
    3: eapply fstValid; try irrValid.
    2: now eapply validΣdom.
    Unshelve. 2: eapply validΣcod.
  Qed.

  Lemma FundTmSnd : forall (Γ : context) (gr : grade) (A B p : term),
    FundTm Γ (tSig gr A B) p -> FundTm Γ B[(tFst gr p)..] (tSnd gr p).
  Proof.
    intros * []; econstructor.
    unshelve eapply (sndValid (gr:=gr)); cycle 2;
    try first [now eapply validΣdom | now eapply validΣcod| irrValid].
  Qed.

  Lemma FundTyEqSigCong : forall (Γ : context) (gr : grade) (A B C D : term),
    FundTy Γ A ->
    FundTyEq Γ A B ->
    FundTyEq (Γ,, A) C D -> FundTyEq Γ (tSig gr A C) (tSig gr B D).
  Proof.
    intros * [] [] [].
    unshelve econstructor.
    2: eapply SigValid; tea; try irrValid.
    tea. Unshelve. tea.
  Qed.

  Lemma FundTmEqSigCong :forall (Γ : context) (gr : grade) (A A' B B' : term),
    FundTm Γ U A ->
    FundTmEq Γ U A A' ->
    FundTmEq (Γ,, A) U B B' -> FundTmEq Γ U (tSig gr A B) (tSig gr A' B').
  Proof.
    intros * [] [] []; unshelve econstructor.
    3: eapply SigValidU ; tea; try irrValid.
    tea.
    Unshelve.
    + unshelve (eapply univValid; irrValid); irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqPairCong : forall (Γ : context) (gr : grade) (A A' A'' B B' B'' a a' b b' : term),
    FundTy Γ A ->
    FundTyEq Γ A A' ->
    FundTyEq Γ A A'' ->
    FundTyEq (Γ,, A) B B' ->
    FundTyEq (Γ,, A) B B'' ->
    FundTmEq Γ A a a' ->
    FundTmEq Γ B[a..] b b' -> FundTmEq Γ (tSig gr A B) (tPair gr A' B' a b) (tPair gr A'' B'' a' b').
  Proof.
    intros * [VΓ VA] [? VA'] [? VA''] [? VB] [? VB''] [?? Va] [?? Vb].
    assert (VAeq : [_ ||-v<one> A' ≅ A'' | VΓ]) by irrValid.
    pose proof (validSnoc _ VA'); pose proof (validSnoc _ VA'').
    assert (VBeq0 : [_ ||-v<one> B ≅ B' | validSnoc VΓ VAeq]) by irrValid.
    assert (VBeq1 : [_ ||-v<one> B ≅ B'' | validSnoc VΓ VAeq]) by irrValid.
    assert (VBeq2 : [_ ||-v<one> B' ≅ B'' | validSnoc VΓ VAeq]) by irrValid.
    assert (Vaeq : [_ ||-v<one> a ≅ a' : _ | _ | VAeq]) by irrValid.
    pose proof (substS VBeq0 Vaeq).
    pose proof (substS VBeq1 Vaeq).
    pose (VBaeq := substS VBeq2 Vaeq).
    assert (Vbeq : [_ ||-v<one> b ≅ b' : _ | _ | VBaeq]) by irrValid.
    epose (pairCongValid (gr:=gr) _ _ _ Vaeq Vbeq).
    econstructor.
    eapply irrValidTm; tea; unshelve eapply SigValid; irrValid.
    Unshelve. 1,3: tea. unshelve eapply SigValid; irrValid.
  Qed.

  Lemma FundTmEqSigEta : forall (Γ : context) (gr : grade) (A B p : term),
    FundTm Γ (tSig gr A B) p -> FundTmEq Γ (tSig gr A B) (tPair gr A B (tFst gr p) (tSnd gr p)) p.
  Proof.
  intros * [VΓ VΣ Vp]; econstructor.
  eapply sigEtaValid; irrValid.
  Unshelve.
  + tea.
  + now eapply validΣdom.
  + now eapply validΣcod.
  Qed.

  Lemma FundTmEqFstCong : forall (Γ : context) (gr : grade) (A B p p' : term),
    FundTmEq Γ (tSig gr A B) p p' -> FundTmEq Γ A (tFst gr p) (tFst gr p').
  Proof.
    intros * []; unshelve econstructor.
    3: eapply fstValid; irrValid.
    2: now eapply validΣdom.
    Unshelve. 2: eapply validΣcod.
  Qed.

  Lemma FundTmEqFstBeta : forall (Γ : context) (gr : grade) (A B a b : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b -> FundTmEq Γ A (tFst gr (tPair gr A B a b)) a.
  Proof.
    intros * [] [] [] [].
    unshelve econstructor.
    3: eapply pairFstValid; irrValid.
    2: irrValid.
    tea.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqSndCong : forall (Γ : context) (gr : grade) (A B p p' : term),
    FundTmEq Γ (tSig gr A B) p p' -> FundTmEq Γ B[(tFst gr p)..] (tSnd gr p) (tSnd gr p').
  Proof.
    intros * [? VΣ].
    assert (Vp : [_ ||-v<one> p ≅ p' : _ | _ | SigValid (gr:=gr) _ (validΣdom VΣ) (validΣcod VΣ)]) by irrValid.
    pose (t := sndValid _ _ _ Vp); set (VBfst := substS _ _) in t.
    econstructor. eapply irrValidTm; tea; irrValid.
    Unshelve. all: first [eassumption| irrValid].
  Qed.


  Lemma FundTmEqSndBeta : forall (Γ : context) (gr : grade) (A B a b : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b ->
    FundTmEq Γ B[(tFst gr (tPair gr A B a b))..] (tSnd gr (tPair gr A B a b)) b.
  Proof.
    intros * [] [] [] [].
    unshelve epose (Vsnd := pairSndValid (gr:=gr) (B:=B) (a:=a) (b:=b) _ VA _ _ _).
    1-3: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Vsnd).
    unshelve econstructor; [tea| irrValid|].
    unshelve eapply irrValidTm, pairSndValid.
    9: tea. 2: tea. 2-4: irrValid.
  Qed.

  Lemma FundTyId : forall (Γ : context) (A x y : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y -> FundTy Γ (tId A x y).
  Proof.
    intros * [] [] [].
    unshelve econstructor; tea.
    unshelve eapply IdValid; try irrValid.
  Qed.


  Lemma FundTmId : forall (Γ : context) (A x y : term),
    FundTm Γ U A -> FundTm Γ A x -> FundTm Γ A y -> FundTm Γ U (tId A x y).
  Proof.
      intros * [] [] [].
      unshelve econstructor; tea.
      1: eapply UValid.
      unshelve eapply IdValidU ; cycle 1; first [exact one| irrValid].
  Qed.

  Lemma FundTmRefl : forall (Γ : context) (A x y p : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y -> FundTm Γ (tPrf (tEq A x y)) p ->
    FundTm Γ (tId A x y) (tRefl A x y p).
  Proof.
    intros * [VΓ VA] [? ? Vx] [? ? Vy] [? VE Vp].
    assert (Vx0 : [Γ ||-v<one> x : A | VΓ | VA]) by irrValid.
    assert (Vy0 : [Γ ||-v<one> y : A | VΓ | VA]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEq A x y) | VΓ]) by irrValid.
    assert (Vp0 : [Γ ||-v<one> p : _ | VΓ | VE0]) by irrValid.
    pose (VId := IdValid VΓ VA Vx0 Vy0).
    exists VΓ VId; exact (reflValid VΓ VA VA VA Vx0 Vx0 Vy0 Vy0 VE0 Vp0 Vp0 VId).
  Qed.

  Lemma FundTmIdElim : forall (Γ : context) (A x P hr y e : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[(reflAt A x) .: x..] hr ->
    FundTm Γ A y -> FundTm Γ (tId A x y) e -> FundTm Γ P[e .: y..] (tIdElim A x P hr y e).
  Proof.
    intros * [] [?? Vx] [? VP] [?? Vhr] [?? Vy] [?? Ve].
    unshelve epose proof (Velim := IdElimValid (hr:=hr) (hr':=hr) _ _ _ _ VP _ _ _ Ve).
    1-4: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Velim).
    now unshelve econstructor.
  Qed.

  Lemma FundTyEqId : forall (Γ : context) (A A' x x' y y' : term),
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' -> FundTmEq Γ A y y' -> FundTyEq Γ (tId A x y) (tId A' x' y').
  Proof.
    intros * [] [] [].
    unshelve econstructor; tea.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdCong : forall (Γ : context) (A A' x x' y y' : term),
    FundTmEq Γ U A A' ->
    FundTmEq Γ A x x' -> FundTmEq Γ A y y' -> FundTmEq Γ U (tId A x y) (tId A' x' y').
  Proof.
    intros * [] [] []; unshelve econstructor.
    3: unshelve (eapply IdValidU; first [irrValid | tea]).
    all: first [exact one | eassumption | irrValid].
  Qed.

  Lemma FundTmEqReflCong : forall (Γ : context) (A A' x x' y y' p p' : term),
    FundTyEq Γ A A' -> FundTmEq Γ A x x' -> FundTmEq Γ A y y' ->
    FundTm Γ (tPrf (tEq A x y)) p -> FundTm Γ (tPrf (tEq A' x' y')) p' ->
    FundTmEq Γ (tId A x y) (tRefl A x y p) (tRefl A' x' y' p').
  Proof.
    intros * [VΓ0 VAA'] [VΓ VA Vx] [? ? Vy] [? VE Vp] [? VE' Vp'].
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (Vy0 : [Γ ||-v<one> y ≅ y' : A | VΓ | VA]) by irrValid.
    assert (Vxl : [Γ ||-v<one> x : A | VΓ | VA]) by irrValid.
    assert (Vyl : [Γ ||-v<one> y : A | VΓ | VA]) by irrValid.
    assert (Vx1 : [Γ ||-v<one> x ≅ x' : A | VΓ | VAA0]) by irrValid.
    assert (Vy1 : [Γ ||-v<one> y ≅ y' : A | VΓ | VAA0]) by irrValid.
    pose proof (VEE' := prfValid (eqValid (propSortValid VΓ) Vx1 Vy1)).
    assert (VE0 : [Γ ||-v<one> tPrf (tEq A x y) | VΓ]) by irrValid.
    assert (Vp0 : [Γ ||-v<one> p : _ | VΓ | VE0]) by irrValid.
    assert (Vp0' : [Γ ||-v<one> p' : _ | VΓ | VE0]) by irrValid.
    pose (VId := IdValid VΓ VA Vxl Vyl).
    exists VΓ VId; exact (reflValid VΓ VA VA VAA0 Vxl Vx Vyl Vy0 VE0 Vp0 Vp0' VId).
  Qed.

  Lemma FundTmEqIdElimCong : forall (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' ->
    FundTyEq ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
    FundTmEq Γ P[(reflAt A x) .: x..] hr hr' ->
    FundTmEq Γ A y y' ->
    FundTmEq Γ (tId A x y) e e' -> FundTmEq Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
  Proof.
    intros * [] [?? Vx] [? VA'] [?? Vx'] [? VP] [?? Vhr] [?? Vy] [?? Ve].
    unshelve epose proof (VΓext :=idElimMotiveCtxEq (x:=x) (x':=x') _ VA' _); [irrValid|].
    unfold idElimMotiveCtxEqStmt in *.
    assert (VPext : [ _ ||-v<one> P ≅ P' | VΓext]) by irrValid.
    unshelve epose proof (VId := IdValid (x:=x) (x':=x') (y:=y) (y':=y') _ VA' _ _).
    1-2: irrValid.
    assert (Ve' : [_ ||-v<one> e ≅ e' : _ | _ | VId]) by irrValid.
    unshelve epose proof (Velim := IdElimValid (hr:=hr) (hr':=hr') _ _ _ _ VPext _ _ VId Ve').
    1-4: irrValid.
    ltac2:(HoistLetIn.hoist_let_in @Velim).
    unshelve econstructor; tea.
    1: irrValid.
    eapply irrValidTm; tea.
    irrValid.
    Unshelve. tea.
  Qed.


  Lemma FundTmEqIdElimRefl : forall (Γ : context) (A x P hr y A' x' y' p : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A ⟩ (tRel 0)) P ->
    FundTm Γ P[(reflAt A x) .: x..] hr ->
    FundTm Γ A y ->
    FundTy Γ A' ->
    FundTm Γ A x' ->
    FundTm Γ A y' ->
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' ->
    FundTmEq Γ A y y' ->
    FundTm Γ (tPrf (tEq A x y)) p ->
    FundTmEq Γ P[(tRefl A' x' y' p) .: y..] (tIdElim A x P hr y (tRefl A' x' y' p))
      (idElimFord A x P hr y A' x' y' p).
  Proof.
    intros * [VΓ VA] [? ? Vx] [? VP] [? ? Vhr] [? ? Vy] _ _ _ [? VAA'] [? ? Vxx'] [? ? Vyy'] [? VE Vp].
    assert (Vx0 : [Γ ||-v<one> x : A | VΓ | VA]) by irrValid.
    pose (VΓext := idElimMotiveCtxEq VΓ VA Vx0).
    assert (VP0 : [_ ||-v<one> P | VΓext]) by (unfold VΓext, idElimMotiveCtxEqStmt in *; irrValid).
    assert (Vhr0 : [_ ||-v<one> hr : _ | _ |
      substIdElimMotive VΓ VA Vx0 VΓext VP0 Vx0 (IdValid VΓ VA Vx0 Vx0)
        (reflAtValid VΓ VA Vx0 (IdValid VΓ VA Vx0 Vx0))]) by irrValid.
    assert (Vy0 : [Γ ||-v<one> y : A | VΓ | VA]) by irrValid.
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (Vxx0 : [Γ ||-v<one> x ≅ x' : A | VΓ | VA]) by irrValid.
    assert (Vyy0 : [Γ ||-v<one> y ≅ y' : A | VΓ | VA]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEq A x y) | VΓ]) by irrValid.
    assert (Vp0 : [Γ ||-v<one> p : _ | VΓ | VE0]) by irrValid.
    econstructor; exact (IdElimReflValid VΓ VA Vx0 VΓext VP0 Vhr0 Vy0 VAA0 Vxx0 Vyy0 VE0 Vp0).
  Qed.


  (** Weak Σ types (graded fork, stage R2) *)

  Lemma FundTySigW : forall (Γ : context) (gr : grade) (A B : term),
  FundTy Γ A -> FundTy (Γ,, A) B -> FundTy Γ (tSigW gr A B).
  Proof.
    intros * [] []; unshelve econstructor; tea.
    unshelve eapply SigWValid; tea; irrValid.
  Qed.

  Lemma FundTmSigW : forall (Γ : context) (gr : grade) (A B : term),
    FundTm Γ U A ->
    FundTm (Γ,, A) U B -> FundTm Γ U (tSigW gr A B).
  Proof.
    intros * [] []; unshelve econstructor.
    3:eapply SigWValidU; irrValid.
    tea.
    Unshelve. 1: now eapply univValid. irrValid.
  Qed.

  Lemma FundTmPairW : forall (Γ : context) (gr : grade) (A B a b : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b -> FundTm Γ (tSigW gr A B) (tPairW gr A B a b).
  Proof.
    intros * [VΓ VA] [? VB] [?? Va] [?? Vb].
    assert (VB' : [Γ,, A ||-v<one> B | validSnoc VΓ VA]) by irrValid.
    assert (Va' : [Γ ||-v<one> a : A | VΓ | VA]) by irrValid.
    assert (Vb' : [Γ ||-v<one> b : B[a..] | VΓ | substS VB' Va']) by irrValid.
    pose (VΣ := SigWValid (gr:=gr) VΓ VA VB').
    econstructor; exact (pairWCongValid VΓ VA VB' VΣ VΣ Va' Vb').
  Qed.

  Lemma FundTmProdRec : forall (Γ : context) (r gr : grade) (A B C t u : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTy (Γ,, tSigW gr A B) C ->
    FundTm Γ (tSigW gr A B) t ->
    FundTm (Γ,, A,, B) (prodRecMotive gr A B C) u ->
    FundTm Γ C[t..] (tProdRec r gr C t u).
  Proof.
    intros * [VΓ VA] [? VB] [? VC] [?? Vt] [?? Vu].
    assert (VB' : [Γ,, A ||-v<one> B | validSnoc VΓ VA]) by irrValid.
    pose (VΣ := SigWValid (gr:=gr) VΓ VA VB').
    assert (VC' : [Γ,, tSigW gr A B ||-v<one> C | validSnoc VΓ VΣ]) by irrValid.
    assert (Vt' : [Γ ||-v<one> t : _ | VΓ | VΣ]) by irrValid.
    assert (Vu' : [_ ||-v<one> u : _ | _ | prodRecMotiveValid VΓ VA VB' VC']) by irrValid.
    econstructor; exact (prodRecCongValid (r:=r) VΓ VA VB' VC' Vt' Vu').
  Qed.

  Lemma FundTyEqSigWCong : forall (Γ : context) (gr : grade) (A B C D : term),
    FundTy Γ A ->
    FundTyEq Γ A B ->
    FundTyEq (Γ,, A) C D -> FundTyEq Γ (tSigW gr A C) (tSigW gr B D).
  Proof.
    intros * [] [] [].
    unshelve econstructor.
    2: eapply SigWValid; tea; try irrValid.
    tea. Unshelve. tea.
  Qed.

  Lemma FundTmEqSigWCong :forall (Γ : context) (gr : grade) (A A' B B' : term),
    FundTm Γ U A ->
    FundTmEq Γ U A A' ->
    FundTmEq (Γ,, A) U B B' -> FundTmEq Γ U (tSigW gr A B) (tSigW gr A' B').
  Proof.
    intros * [] [] []; unshelve econstructor.
    3: eapply SigWValidU ; tea; try irrValid.
    tea.
    Unshelve.
    + unshelve (eapply univValid; irrValid); irrValid.
    + irrValid.
  Qed.

  Lemma FundTmEqPairWCong : forall (Γ : context) (gr : grade) (A A' A'' B B' B'' a a' b b' : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTy Γ A' ->
    FundTy (Γ,, A') B' ->
    FundTy Γ A'' ->
    FundTy (Γ,, A'') B'' ->
    FundTyEq Γ (tSigW gr A B) (tSigW gr A' B') ->
    FundTyEq Γ (tSigW gr A B) (tSigW gr A'' B'') ->
    FundTmEq Γ A a a' ->
    FundTmEq Γ B[a..] b b' ->
    FundTm Γ A' a ->
    FundTm Γ B'[a..] b ->
    FundTm Γ A'' a' ->
    FundTm Γ B''[a'..] b' ->
    FundTmEq Γ (tSigW gr A B) (tPairW gr A' B' a b) (tPairW gr A'' B'' a' b').
  Proof.
    intros * [VΓ VA] [? VB] _ _ _ _ [? VΣ1] [? VΣ2] [?? Va] [?? Vb] _ _ _ _.
    assert (VB' : [Γ,, A ||-v<one> B | validSnoc VΓ VA]) by irrValid.
    assert (VΣ1' : [Γ ||-v<one> tSigW gr A B ≅ tSigW gr A' B' | VΓ]) by irrValid.
    assert (VΣ2' : [Γ ||-v<one> tSigW gr A B ≅ tSigW gr A'' B'' | VΓ]) by irrValid.
    assert (Va' : [Γ ||-v<one> a ≅ a' : A | VΓ | VA]) by irrValid.
    assert (Vb' : [Γ ||-v<one> b ≅ b' : B[a..] | VΓ | substS VB' Va']) by irrValid.
    econstructor; exact (pairWCongValid VΓ VA VB' VΣ1' VΣ2' Va' Vb').
  Qed.

  Lemma FundTmEqProdRecCong : forall (Γ : context) (r gr : grade) (A B C C' t t' u u' : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTyEq (Γ,, tSigW gr A B) C C' ->
    FundTmEq Γ (tSigW gr A B) t t' ->
    FundTmEq (Γ,, A,, B) (prodRecMotive gr A B C) u u' ->
    FundTmEq Γ C[t..] (tProdRec r gr C t u) (tProdRec r gr C' t' u').
  Proof.
    intros * [VΓ VA] [? VB] [? VC] [?? Vt] [?? Vu].
    assert (VB' : [Γ,, A ||-v<one> B | validSnoc VΓ VA]) by irrValid.
    pose (VΣ := SigWValid (gr:=gr) VΓ VA VB').
    assert (VC' : [Γ,, tSigW gr A B ||-v<one> C ≅ C' | validSnoc VΓ VΣ]) by irrValid.
    assert (Vt' : [Γ ||-v<one> t ≅ t' : _ | VΓ | VΣ]) by irrValid.
    assert (Vu' : [_ ||-v<one> u ≅ u' : _ | _ | prodRecMotiveValid VΓ VA VB' VC']) by irrValid.
    pose proof (Velim := prodRecCongValid (r:=r) VΓ VA VB' VC' Vt' Vu').
    unshelve econstructor; [exact VΓ| exact (lrefl (substS VC' Vt'))|].
    irrValid.
  Qed.

  Lemma FundTmEqProdRecBeta : forall (Γ : context) (r gr : grade) (A B C A' B' a b u : term),
    FundTy Γ A ->
    FundTy (Γ,, A) B ->
    FundTy (Γ,, tSigW gr A B) C ->
    FundTy Γ A' ->
    FundTy (Γ,, A') B' ->
    FundTyEq Γ (tSigW gr A B) (tSigW gr A' B') ->
    FundTm Γ A a ->
    FundTm Γ B[a..] b ->
    FundTm Γ A' a ->
    FundTm Γ B'[a..] b ->
    FundTm (Γ,, A,, B) (prodRecMotive gr A B C) u ->
    FundTmEq Γ C[(tPairW gr A' B' a b)..] (tProdRec r gr C (tPairW gr A' B' a b) u) u[b .: a..].
  Proof.
    intros * [VΓ VA] [? VB] [? VC] _ _ [? VΣ0] [?? Va] [?? Vb] _ _ [?? Vu].
    assert (VB' : [Γ,, A ||-v<one> B | validSnoc VΓ VA]) by irrValid.
    pose (VΣ := SigWValid (gr:=gr) VΓ VA VB').
    assert (VC' : [Γ,, tSigW gr A B ||-v<one> C | validSnoc VΓ VΣ]) by irrValid.
    assert (VΣ0' : [Γ ||-v<one> tSigW gr A B ≅ tSigW gr A' B' | VΓ]) by irrValid.
    assert (Va' : [Γ ||-v<one> a : A | VΓ | VA]) by irrValid.
    assert (Vb' : [Γ ||-v<one> b : B[a..] | VΓ | substS VB' Va']) by irrValid.
    assert (Vu' : [_ ||-v<one> u : _ | _ | prodRecMotiveValid VΓ VA VB' VC']) by irrValid.
    econstructor; exact (prodRecBetaValid (r:=r) VΓ VA VB' VC' VΣ0' Va' Vb' Vu').
  Qed.

  (** Lists (graded fork, stage I4) *)

  Lemma FundTyList : forall (Γ : context) (A : term), FundTy Γ A -> FundTy Γ (tList A).
  Proof.
    intros * [VΓ VA]; unshelve econstructor; [exact VΓ|]; exact (ListValid VΓ VA).
  Qed.

  Lemma FundTmList : forall (Γ : context) (A : term), FundTm Γ U A -> FundTm Γ U (tList A).
  Proof.
    intros * [VΓ ? VAU]; unshelve econstructor; [exact VΓ| exact (UValid VΓ)|].
    eapply ListValidU; irrValid.
  Qed.

  Lemma FundTmNil : forall (Γ : context) (A : term), FundTy Γ A -> FundTm Γ (tList A) (tNil A).
  Proof.
    intros * [VΓ VA]; unshelve econstructor; [exact VΓ| exact (ListValid VΓ VA)|].
    exact (nilValid VΓ VA VA VA).
  Qed.

  Lemma FundTmCons : forall (Γ : context) (A hd tl : term),
    FundTy Γ A -> FundTm Γ A hd -> FundTm Γ (tList A) tl -> FundTm Γ (tList A) (tCons A hd tl).
  Proof.
    intros * [VΓ VA] [?? Vhd] [?? Vtl].
    assert (Vhd' : [Γ ||-v<one> hd : A | VΓ | VA]) by irrValid.
    assert (Vtl' : [Γ ||-v<one> tl : tList A | VΓ | ListValid VΓ VA]) by irrValid.
    unshelve econstructor; [exact VΓ| exact (ListValid VΓ VA)|].
    exact (consValid VΓ VA VA VA Vhd' Vtl').
  Qed.

  Lemma FundTmListElim : forall (Γ : context) (gp gq gr : grade) (A P hn hc l : term),
    FundTy Γ A ->
    FundTy (Γ,, tList A) P ->
    FundTm Γ P[(tNil A)..] hn ->
    FundTm Γ (elimConsHypTy gp gq gr A P) hc ->
    FundTm Γ (tList A) l ->
    FundTm Γ P[l..] (tListElim gp gq gr A P hn hc l).
  Proof.
    intros * [VΓ VA] [? VP0] [?? Vhn0] [?? Vhc0] [?? Vl0].
    pose (VL := ListValid VΓ VA).
    assert (VP : [Γ,, tList A ||-v<one> P | validSnoc VΓ VL]) by irrValid.
    assert (Vl : [Γ ||-v<one> l : tList A | VΓ | VL]) by irrValid.
    assert (Vhn : [Γ ||-v<one> hn : P[(tNil A)..] | VΓ | substS VP (nilValidL VΓ VA)]) by irrValid.
    assert (Vhc : [Γ ||-v<one> hc : _ | VΓ | elimConsHypTyValid VΓ VA VP (gp:=gp) (gq:=gq) (gr:=gr)]) by irrValid.
    unshelve econstructor; [exact VΓ| exact (substS VP Vl)|].
    exact (listElimCongValid VΓ VA VP Vhn Vhc Vl).
  Qed.

  Lemma FundTyEqList : forall (Γ : context) (A A' : term),
    FundTyEq Γ A A' -> FundTyEq Γ (tList A) (tList A').
  Proof.
    intros * [VΓ VA]; unshelve econstructor; [exact VΓ|]; exact (ListValid VΓ VA).
  Qed.

  Lemma FundTmEqListCong : forall (Γ : context) (A A' : term),
    FundTmEq Γ U A A' -> FundTmEq Γ U (tList A) (tList A').
  Proof.
    intros * [VΓ ? VAU]; unshelve econstructor; [exact VΓ| exact (UValid VΓ)|].
    eapply ListValidU; irrValid.
  Qed.

  Lemma FundTmEqNilCong : forall (Γ : context) (A A' A'' : term),
    FundTy Γ A -> FundTyEq Γ A A' -> FundTyEq Γ A A'' ->
    FundTmEq Γ (tList A) (tNil A') (tNil A'').
  Proof.
    intros * [VΓ VA] [? VA'] [? VA''].
    unshelve econstructor; [exact VΓ| exact (ListValid VΓ VA)|].
    eapply nilValid; irrValid.
  Qed.

  Lemma FundTmEqConsCong : forall (Γ : context) (A A' A'' hd hd' tl tl' : term),
    FundTy Γ A -> FundTyEq Γ A A' -> FundTyEq Γ A A'' ->
    FundTmEq Γ A hd hd' -> FundTmEq Γ (tList A) tl tl' ->
    FundTmEq Γ (tList A) (tCons A' hd tl) (tCons A'' hd' tl').
  Proof.
    intros * [VΓ VA] [? VA'] [? VA''] [?? Vhd] [?? Vtl].
    assert (Vhd' : [Γ ||-v<one> hd ≅ hd' : A | VΓ | VA]) by irrValid.
    assert (Vtl' : [Γ ||-v<one> tl ≅ tl' : tList A | VΓ | ListValid VΓ VA]) by irrValid.
    unshelve econstructor; [exact VΓ| exact (ListValid VΓ VA)|].
    eapply consValid; [..|exact Vhd'|exact Vtl']; irrValid.
  Qed.

  Lemma FundTmEqListElimCong : forall (Γ : context) (gp gq gr : grade) (A A' P P' hn hn' hc hc' l l' : term),
    FundTy Γ A ->
    FundTyEq Γ A A' ->
    FundTyEq (Γ,, tList A) P P' ->
    FundTmEq Γ P[(tNil A)..] hn hn' ->
    FundTmEq Γ (elimConsHypTy gp gq gr A P) hc hc' ->
    FundTmEq Γ (tList A) l l' ->
    FundTmEq Γ P[l..] (tListElim gp gq gr A P hn hc l) (tListElim gp gq gr A' P' hn' hc' l').
  Proof.
    intros * [VΓ VA0] [? VAA'] [? VPP'] [?? Vhn0] [?? Vhc0] [?? Vl0].
    assert (VAc : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    pose (VL := ListValid VΓ VAc).
    assert (VP : [Γ,, tList A ||-v<one> P ≅ P' | validSnoc VΓ VL]) by irrValid.
    assert (Vl : [Γ ||-v<one> l ≅ l' : tList A | VΓ | VL]) by irrValid.
    assert (Vhn : [Γ ||-v<one> hn ≅ hn' : P[(tNil A)..] | VΓ | substS VP (nilValidL VΓ VAc)]) by irrValid.
    assert (Vhc : [Γ ||-v<one> hc ≅ hc' : _ | VΓ | elimConsHypTyValid VΓ VAc VP (gp:=gp) (gq:=gq) (gr:=gr)]) by irrValid.
    pose proof (Velim := listElimCongValid VΓ VAc VP Vhn Vhc Vl).
    pose proof (VPl := substS VP Vl).
    unshelve econstructor; [exact VΓ| irrValid |].
    eapply irrValidTm; [|exact Velim]; irrValid.
    Unshelve. all: first [exact one | irrValid].
  Qed.

  Lemma FundTmEqListElimNil : forall (Γ : context) (gp gq gr : grade) (A P hn hc A' : term),
    FundTy Γ A ->
    FundTy (Γ,, tList A) P ->
    FundTm Γ P[(tNil A)..] hn ->
    FundTm Γ (elimConsHypTy gp gq gr A P) hc ->
    FundTy Γ A' ->
    FundTyEq Γ A A' ->
    FundTmEq Γ P[(tNil A')..] (tListElim gp gq gr A P hn hc (tNil A')) hn.
  Proof.
    intros * [VΓ VA] [? VP0] [?? Vhn0] [?? Vhc0] _ [? VAA'].
    pose (VL := ListValid VΓ VA).
    assert (VP : [Γ,, tList A ||-v<one> P | validSnoc VΓ VL]) by irrValid.
    assert (Vhn : [Γ ||-v<one> hn : P[(tNil A)..] | VΓ | substS VP (nilValidL VΓ VA)]) by irrValid.
    assert (Vhc : [Γ ||-v<one> hc : _ | VΓ | elimConsHypTyValid VΓ VA VP (gp:=gp) (gq:=gq) (gr:=gr)]) by irrValid.
    assert (VAX : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    unshelve econstructor; [exact VΓ| exact (substS VP (nilValid VΓ VA VAX VAX))|].
    exact (listElimNilValid VΓ VA VP Vhn Vhc VAX).
  Qed.

  Lemma FundTmEqListElimCons : forall (Γ : context) (gp gq gr : grade) (A P hn hc A' hd tl : term),
    FundTy Γ A ->
    FundTy (Γ,, tList A) P ->
    FundTm Γ P[(tNil A)..] hn ->
    FundTm Γ (elimConsHypTy gp gq gr A P) hc ->
    FundTy Γ A' ->
    FundTyEq Γ A A' ->
    FundTm Γ A hd ->
    FundTm Γ (tList A) tl ->
    FundTmEq Γ P[(tCons A' hd tl)..] (tListElim gp gq gr A P hn hc (tCons A' hd tl))
      (tApp gr (tApp gq (tApp gp hc hd) tl) (tListElim gp gq gr A P hn hc tl)).
  Proof.
    intros * [VΓ VA] [? VP0] [?? Vhn0] [?? Vhc0] _ [? VAA'] [?? Vhd0] [?? Vtl0].
    pose (VL := ListValid VΓ VA).
    assert (VP : [Γ,, tList A ||-v<one> P | validSnoc VΓ VL]) by irrValid.
    assert (Vhn : [Γ ||-v<one> hn : P[(tNil A)..] | VΓ | substS VP (nilValidL VΓ VA)]) by irrValid.
    assert (Vhc : [Γ ||-v<one> hc : _ | VΓ | elimConsHypTyValid VΓ VA VP (gp:=gp) (gq:=gq) (gr:=gr)]) by irrValid.
    assert (VAX : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (Vhd : [Γ ||-v<one> hd : A | VΓ | VA]) by irrValid.
    assert (Vtl : [Γ ||-v<one> tl : tList A | VΓ | VL]) by irrValid.
    unshelve econstructor; [exact VΓ| exact (substS VP (consValid VΓ VA VAX VAX Vhd Vtl))|].
    exact (listElimConsValid VΓ VA VP Vhn Vhc VAX Vhd Vtl).
  Qed.


  (** *** Impredicative propositions and proofs (stage J) *)

  Lemma FundTyProp : forall Γ : context, FundCon Γ -> FundTy Γ tProp.
  Proof. intros ? VΓ; exists VΓ; eapply propSortValid. Qed.

  Lemma FundTyPrf : forall (Γ : context) (P : term), FundTm Γ tProp P -> FundTy Γ (tPrf P).
  Proof. intros * [VΓ VP VPP]; exists VΓ; now eapply prfValid. Qed.

  Lemma FundTmPrf : forall (Γ : context) (P : term), FundTm Γ tProp P -> FundTm Γ U (tPrf P).
  Proof. intros * [VΓ VP VPP]; exists VΓ (UValid VΓ); now eapply prfValidU. Qed.

  Lemma FundTmPall : forall (Γ : context) (A B : term),
    FundTy Γ A -> FundTm (Γ,, A) tProp B -> FundTm Γ tProp (tPall A B).
  Proof.
    intros * [VΓ VA] [VΓA VPA VB].
    pose proof (VPA0 := propSortValid (l:=one) (validSnoc VΓ VA)).
    assert (VB0 : [Γ,, A ||-v<one> B : tProp | validSnoc VΓ VA | VPA0]) by irrValid.
    exists VΓ (propSortValid VΓ); exact (pallValid VΓ VA _ VPA0 VB0).
  Qed.

  Lemma FundTmPlam : forall (Γ : context) (A B t : term),
    FundTy Γ A -> FundTm (Γ,, A) tProp B -> FundTm (Γ,, A) (tPrf B) t ->
    FundTm Γ (tPrf (tPall A B)) (tPlam A t).
  Proof.
    intros * [VΓ VA] [VΓA VPA VB] [VΓA' VPrfB Vt].
    pose proof (VPA0 := propSortValid (l:=one) (validSnoc VΓ VA)).
    assert (VB0 : [Γ,, A ||-v<one> B : tProp | validSnoc VΓ VA | VPA0]) by irrValid.
    pose proof (VPrfB0 := prfValid VB0).
    assert (Vt0 : [Γ,, A ||-v<one> t : tPrf B | validSnoc VΓ VA | VPrfB0]) by irrValid.
    pose proof (VPrf := prfValid (pallValid VΓ VA (propSortValid VΓ) VPA0 VB0)).
    exists VΓ VPrf; exact (plamValid VΓ VA VPA0 VB0 VPrfB0 Vt0 VPrf).
  Qed.

  Lemma FundTmPapp : forall (Γ : context) (f a A B : term),
    FundTy Γ A -> FundTm (Γ,, A) tProp B ->
    FundTm Γ (tPrf (tPall A B)) f -> FundTm Γ A a ->
    FundTm Γ (tPrf B[a..]) (tPapp f a).
  Proof.
    intros * [VΓ VA] [VΓA VPA VB] [VΓ1 VPi Vf] [VΓ2 VA2 Va].
    pose proof (VPA0 := propSortValid (l:=one) (validSnoc VΓ VA)).
    assert (VB0 : [Γ,, A ||-v<one> B : tProp | validSnoc VΓ VA | VPA0]) by irrValid.
    assert (VPi0 : [Γ ||-v<one> tPrf (tPall A B) | VΓ]) by irrValid.
    assert (Vf0 : [Γ ||-v<one> f : tPrf (tPall A B) | VΓ | VPi0]) by irrValid.
    assert (Va0 : [Γ ||-v<one> a : A | VΓ | VA]) by irrValid.
    pose proof (VBa := substSTm VΓ VA VPA0 Va0 VB0).
    assert (VBa0 : [Γ ||-v<one> B[a..] : tProp | VΓ | propSortValid VΓ])
      by (eapply irrValidTmRfl; [reflexivity|exact VBa]).
    pose proof (VPrfBa := prfValid VBa0).
    exists VΓ VPrfBa; exact (pappValid VΓ VA VPA0 VB0 VPi0 Vf0 Va0 VPrfBa).
  Qed.

  Lemma FundTmPAbsurd : forall (Γ : context) (A e : term),
    FundTy Γ A -> FundTm Γ (tPrf pFalse) e -> FundTm Γ A (tPAbsurd A e).
  Proof.
    intros * [VΓ VA] [VΓ1 VF Ve].
    assert (VF0 : [Γ ||-v<one> tPrf pFalse | VΓ]) by irrValid.
    assert (Ve0 : [Γ ||-v<one> e : tPrf pFalse | VΓ | VF0]) by irrValid.
    exists VΓ VA; exact (pabsurdValid VΓ VA VA VF0 Ve0 Ve0).
  Qed.

  Lemma FundTyEqPrfCong : forall (Γ : context) (P P' : term),
    FundTmEq Γ tProp P P' -> FundTyEq Γ (tPrf P) (tPrf P').
  Proof. intros * [VΓ VP VPP']; exists VΓ; now eapply prfValid. Qed.

  Lemma FundTmEqPrfCong : forall (Γ : context) (P P' : term),
    FundTmEq Γ tProp P P' -> FundTmEq Γ U (tPrf P) (tPrf P').
  Proof. intros * [VΓ VP VPP']; exists VΓ (UValid VΓ); now eapply prfValidU. Qed.

  Lemma FundTmEqPallCong : forall (Γ : context) (A A' B B' : term),
    FundTy Γ A -> FundTyEq Γ A A' -> FundTmEq (Γ,, A) tProp B B' ->
    FundTmEq Γ tProp (tPall A B) (tPall A' B').
  Proof.
    intros * [VΓ VA] [VΓ1 VAA'] [VΓA VPA VBB'].
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    pose proof (VPA0 := propSortValid (l:=one) (validSnoc VΓ VAA0)).
    assert (VB0 : [Γ,, A ||-v<one> B ≅ B' : tProp | validSnoc VΓ VAA0 | VPA0]) by irrValid.
    exists VΓ (propSortValid VΓ); exact (pallValid VΓ VAA0 _ VPA0 VB0).
  Qed.

  Lemma FundTmEqProofIrr : forall (Γ : context) (P t u : term),
    FundTm Γ tProp P -> FundTm Γ (tPrf P) t -> FundTm Γ (tPrf P) u ->
    FundTmEq Γ (tPrf P) t u.
  Proof.
    intros * [VΓ VP VPP] [VΓ1 VPrf Vt] [VΓ2 VPrf2 Vu].
    assert (Vu0 : [Γ ||-v<one> u : tPrf P | VΓ1 | VPrf]) by irrValid.
    exists VΓ1 VPrf; exact (proofIrrValid VΓ1 VPrf Vt Vu0).
  Qed.

  Lemma FundTmEqPAbsurdCong : forall (Γ : context) (A A' e e' : term),
    FundTy Γ A -> FundTyEq Γ A A' ->
    FundTm Γ (tPrf pFalse) e -> FundTm Γ (tPrf pFalse) e' ->
    FundTmEq Γ A (tPAbsurd A e) (tPAbsurd A' e').
  Proof.
    intros * [VΓ VA] [VΓ1 VAA'] [VΓ2 VF Ve] [VΓ3 VF3 Ve'].
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (VF0 : [Γ ||-v<one> tPrf pFalse | VΓ]) by irrValid.
    assert (Ve0 : [Γ ||-v<one> e : tPrf pFalse | VΓ | VF0]) by irrValid.
    assert (Ve0' : [Γ ||-v<one> e' : tPrf pFalse | VΓ | VF0]) by irrValid.
    exists VΓ VA; exact (pabsurdValid VΓ VAA0 VA VF0 Ve0 Ve0').
  Qed.

  (** ** Stage OB: observational equality *)

  Lemma FundTmOfEq {Γ A t} : FundTmEq Γ A t t -> FundTm Γ A t.
  Proof. intros [VΓ VA Vt]; exists VΓ VA; exact Vt. Qed.

  Lemma FundTyListPar {Γ A} : FundTy Γ (tList A) -> FundTy Γ A.
  Proof. intros [VΓ VL]; exists VΓ; exact (listParValid VL). Qed.

  Lemma FundTmObsEq : forall (Γ : context) (A a b : term),
    FundTy Γ A -> FundTm Γ A a -> FundTm Γ A b -> FundTm Γ tProp (tEq A a b).
  Proof.
    intros * [VΓ VA] [? ? Va] [? ? Vb].
    assert (Va' : [Γ ||-v<one> a : A | VΓ | VA]) by irrValid.
    assert (Vb' : [Γ ||-v<one> b : A | VΓ | VA]) by irrValid.
    exists VΓ (propSortValid VΓ); exact (eqValid _ Va' Vb').
  Qed.

  Lemma FundTmObsEqTy : forall (Γ : context) (A B : term),
    FundTy Γ A -> FundTy Γ B -> FundTm Γ tProp (tEqTy A B).
  Proof.
    intros * [VΓ VA] [? VB].
    assert (VB' : [Γ ||-v<one> B | VΓ]) by irrValid.
    exists VΓ (propSortValid VΓ); exact (eqTyValid _ VA VB').
  Qed.

  Lemma FundTmObsEqRefl : forall (Γ : context) (A a : term),
    FundTy Γ A -> FundTm Γ A a -> FundTm Γ (tPrf (tEq A a a)) (tEqRefl A a).
  Proof.
    intros * [VΓ VA] [? ? Va].
    assert (Va' : [Γ ||-v<one> a : A | VΓ | VA]) by irrValid.
    pose (VPrf := prfValid (eqValid (propSortValid VΓ) Va' Va')).
    exists VΓ VPrf; exact (eqReflValid Va' VPrf).
  Qed.

  Lemma FundTmObsEqTyRefl : forall (Γ : context) (A : term),
    FundTy Γ A -> FundTm Γ (tPrf (tEqTy A A)) (tEqTyRefl A).
  Proof.
    intros * [VΓ VA].
    pose (VPrf := prfValid (eqTyValid (propSortValid VΓ) VA VA)).
    exists VΓ VPrf; exact (eqTyReflValid VA VPrf).
  Qed.

  Lemma FundTmObsEqTransp : forall (Γ : context) (A a P b e d : term),
    FundTy Γ A -> FundTm Γ A a -> FundTm (Γ,, A) tProp P -> FundTm Γ A b ->
    FundTm Γ (tPrf (tEq A a b)) e -> FundTm Γ (tPrf P[a..]) d ->
    FundTm Γ (tPrf P[b..]) (tEqTransp A a P b e d).
  Proof.
    intros * [VΓ VA] [? ? Va] [? ? VP] [? ? Vb] [? VE Ve] [? VPa Vd].
    assert (Va' : [Γ ||-v<one> a : A | VΓ | VA]) by irrValid.
    assert (Vb' : [Γ ||-v<one> b : A | VΓ | VA]) by irrValid.
    pose proof (VPA0 := propSortValid (l:=one) (validSnoc VΓ VA)).
    assert (VP0 : [Γ,, A ||-v<one> P : tProp | validSnoc VΓ VA | VPA0]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEq A a b) | VΓ]) by irrValid.
    assert (Ve0 : [Γ ||-v<one> e : _ | VΓ | VE0]) by irrValid.
    assert (VPa0 : [Γ ||-v<one> tPrf P[a..] | VΓ]) by irrValid.
    assert (Vd0 : [Γ ||-v<one> d : _ | VΓ | VPa0]) by irrValid.
    pose proof (VPb := substSTm VΓ VA VPA0 Vb' VP0).
    assert (VPb0 : [Γ ||-v<one> P[b..] : tProp | VΓ | propSortValid VΓ])
      by (eapply irrValidTmRfl; [reflexivity|exact VPb]).
    pose proof (VPrfb := prfValid VPb0).
    exists VΓ VPrfb; exact (eqTranspValid Va' VP0 Vb' Ve0 Vd0 VPrfb).
  Qed.

  Lemma FundTmObsCast : forall (Γ : context) (A B e t : term),
    FundTy Γ A -> FundTy Γ B -> FundTm Γ (tPrf (tEqTy A B)) e -> FundTm Γ A t ->
    FundTm Γ B (tCast A B e t).
  Proof.
    intros * [VΓ VA] [? VB] [? VE Ve] [? ? Vt].
    assert (VB' : [Γ ||-v<one> B | VΓ]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEqTy A B) | VΓ]) by irrValid.
    assert (Ve0 : [Γ ||-v<one> e : _ | VΓ | VE0]) by irrValid.
    assert (Vt0 : [Γ ||-v<one> t : A | VΓ | VA]) by irrValid.
    exists VΓ VB'; exact (castValid VB' VB' Ve0 Ve0 Vt0).
  Qed.

  Lemma FundTmEqObsEqCong : forall (Γ : context) (A A' a a' b b' : term),
    FundTy Γ A -> FundTyEq Γ A A' -> FundTmEq Γ A a a' -> FundTmEq Γ A b b' ->
    FundTmEq Γ tProp (tEq A a b) (tEq A' a' b').
  Proof.
    intros * [VΓ VA] [? VAA'] [? ? Va] [? ? Vb].
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (Va' : [Γ ||-v<one> a ≅ a' : A | VΓ | VAA0]) by irrValid.
    assert (Vb' : [Γ ||-v<one> b ≅ b' : A | VΓ | VAA0]) by irrValid.
    exists VΓ (propSortValid VΓ); exact (eqValid _ Va' Vb').
  Qed.

  Lemma FundTmEqObsEqTyCong : forall (Γ : context) (A A' B B' : term),
    FundTy Γ A -> FundTy Γ B -> FundTyEq Γ A A' -> FundTyEq Γ B B' ->
    FundTmEq Γ tProp (tEqTy A B) (tEqTy A' B').
  Proof.
    intros * [VΓ VA] _ [? VAA'] [? VBB'].
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (VBB0 : [Γ ||-v<one> B ≅ B' | VΓ]) by irrValid.
    exists VΓ (propSortValid VΓ); exact (eqTyValid _ VAA0 VBB0).
  Qed.

  Lemma FundTmEqObsCastCong : forall (Γ : context) (A A' B B' e e' t t' : term),
    FundTy Γ A -> FundTy Γ B -> FundTyEq Γ A A' -> FundTyEq Γ B B' ->
    FundTm Γ (tPrf (tEqTy A B)) e -> FundTm Γ (tPrf (tEqTy A' B')) e' -> FundTmEq Γ A t t' ->
    FundTmEq Γ B (tCast A B e t) (tCast A' B' e' t').
  Proof.
    intros * [VΓ VA] [? VB] [? VAA'] [? VBB'] [? VE Ve] [? VE' Ve'] [? ? Vt].
    assert (VB0 : [Γ ||-v<one> B | VΓ]) by irrValid.
    assert (VAA0 : [Γ ||-v<one> A ≅ A' | VΓ]) by irrValid.
    assert (VBB0 : [Γ ||-v<one> B ≅ B' | VΓ]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEqTy A B) | VΓ]) by irrValid.
    assert (Ve0 : [Γ ||-v<one> e : _ | VΓ | VE0]) by irrValid.
    assert (VE0' : [Γ ||-v<one> tPrf (tEqTy A' B') | VΓ]) by irrValid.
    assert (Ve0' : [Γ ||-v<one> e' : _ | VΓ | VE0']) by irrValid.
    assert (Vt0 : [Γ ||-v<one> t ≅ t' : A | VΓ | VAA0]) by irrValid.
    exists VΓ VB0; exact (castValid VBB0 VB0 Ve0 Ve0' Vt0).
  Qed.

  Lemma FundTmEqObsCastRefl : forall (Γ : context) (A B e t : term),
    FundTy Γ A -> FundTy Γ B -> FundTyEq Γ A B -> FundTm Γ (tPrf (tEqTy A B)) e -> FundTm Γ A t ->
    FundTmEq Γ B (tCast A B e t) t.
  Proof.
    intros * [VΓ VA] [? VB] [? VAB] [? VE Ve] [? ? Vt].
    assert (VB0 : [Γ ||-v<one> B | VΓ]) by irrValid.
    assert (VAB0 : [Γ ||-v<one> A ≅ B | VΓ]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEqTy A B) | VΓ]) by irrValid.
    assert (Ve0 : [Γ ||-v<one> e : _ | VΓ | VE0]) by irrValid.
    assert (Vt0 : [Γ ||-v<one> t : A | VΓ | VA]) by irrValid.
    exists VΓ VB0; exact (castReflValid VB0 VAB0 Ve0 Vt0).
  Qed.

  (** A reflexivity proof whose parameters are only convertible to those of its type. *)
  Lemma FundTmObsReflGen : forall (Γ : context) (A A0 x x0 y y0 p : term),
    FundTy Γ A -> FundTyEq Γ A A0 -> FundTmEq Γ A x x0 -> FundTmEq Γ A y y0 ->
    FundTm Γ (tPrf (tEq A x y)) p -> FundTm Γ (tId A x y) (tRefl A0 x0 y0 p).
  Proof.
    intros * [VΓ VA] [? VAA0] [? ? Vx] [? ? Vy] [? VE Vp].
    assert (VAA0' : [Γ ||-v<one> A ≅ A0 | VΓ]) by irrValid.
    assert (Vx' : [Γ ||-v<one> x ≅ x0 : A | VΓ | VA]) by irrValid.
    assert (Vy' : [Γ ||-v<one> y ≅ y0 : A | VΓ | VA]) by irrValid.
    assert (Vxl : [Γ ||-v<one> x : A | VΓ | VA]) by irrValid.
    assert (Vyl : [Γ ||-v<one> y : A | VΓ | VA]) by irrValid.
    assert (VE0 : [Γ ||-v<one> tPrf (tEq A x y) | VΓ]) by irrValid.
    assert (Vp0 : [Γ ||-v<one> p : _ | VΓ | VE0]) by irrValid.
    pose (VId := IdValid VΓ VA Vxl Vyl).
    exists VΓ VId; exact (reflValid VΓ VA VAA0' VAA0' Vx' Vx' Vy' Vy' VE0 Vp0 Vp0 VId).
  Qed.

  (** *** Computation rules *)

  Lemma FundRedWhnf {Γ A t u} : FundTm Γ A t -> (forall σ, [t[σ] ⤳* u[σ]]) ->
    (forall σ, whnf u[σ]) -> FundTmEq Γ A t u.
  Proof. intros [VΓ VA Vt] r w; exists VΓ VA; exact (redWhnfValid Vt r w). Qed.

  Lemma FundRedFwd {Γ A t u} : FundTm Γ A t -> FundTm Γ A u -> (forall σ, [t[σ] ⤳* u[σ]]) ->
    FundTmEq Γ A t u.
  Proof.
    intros [VΓ VA Vt] [VΓ' VA' Vu] r.
    assert (Vu0 : [Γ ||-v<one> u : A | VΓ | VA]) by irrValid.
    exists VΓ VA; exact (redFwdValid Vt Vu0 r).
  Qed.

  Ltac obs_rw := rewrite ?pTrue_subst, ?pFalse_subst, ?pIff_subst, ?pAnd_subst, ?eqPi_subst,
    ?eqSigLike_subst, ?castPi_subst, ?castSig_subst, ?castSigW_subst, ?castIdProof_subst.
  Ltac obs_red := intros ?σ; cbn; obs_rw; apply red1; constructor.
  Ltac obs_wh := intros ?σ; cbn; obs_rw;
    unfold pTrue, pFalse, pIff, pAnd, eqPi, eqSigLike, castPi, castSig, castSigW; constructor.

  Lemma FundTmEqObsEqUnivRed : forall (Γ : context) (a b : term),
    FundTm Γ U a -> FundTm Γ U b -> FundTmEq Γ tProp (tEq U a b) (tEqTy a b).
  Proof.
    intros * fa fb; pose proof (FundTm.VΓ fa) as fΓ.
    eapply FundRedFwd; [| |obs_red].
    - exact (FundTmObsEq Γ U a b (FundTyU Γ fΓ) fa fb).
    - exact (FundTmObsEqTy Γ a b (FundTyUniv Γ a fa) (FundTyUniv Γ b fb)).
  Qed.

  Lemma FundTmEqObsEqPropRed : forall (Γ : context) (a b : term),
    FundTm Γ tProp a -> FundTm Γ tProp b -> FundTmEq Γ tProp (tEq tProp a b) (pIff a b).
  Proof.
    intros * fa fb; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ tProp a b (FundTyProp Γ (FundTm.VΓ fa)) fa fb).
  Qed.

  Lemma FundTmEqObsEqPrfRed : forall (Γ : context) (P a b : term),
    FundTm Γ tProp P -> FundTm Γ (tPrf P) a -> FundTm Γ (tPrf P) b ->
    FundTmEq Γ tProp (tEq (tPrf P) a b) pTrue.
  Proof.
    intros * fP fa fb; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ a b (FundTyPrf Γ P fP) fa fb).
  Qed.

  Lemma FundTmEqObsEqEmptyRed : forall (Γ : context) (a b : term),
    FundTm Γ tEmpty a -> FundTm Γ tEmpty b -> FundTmEq Γ tProp (tEq tEmpty a b) pTrue.
  Proof.
    intros * fa fb; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ a b (FundTyEmpty Γ (FundTm.VΓ fa)) fa fb).
  Qed.

  Lemma FundTmEqObsEqIdRed : forall (Γ : context) (A x y a b : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y -> FundTm Γ (tId A x y) a -> FundTm Γ (tId A x y) b ->
    FundTmEq Γ tProp (tEq (tId A x y) a b) pTrue.
  Proof.
    intros * fA fx fy fa fb; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ a b (FundTyId Γ A x y fA fx fy) fa fb).
  Qed.

  Lemma FundTmEqObsEqPiRed : forall (Γ : context) (gr : grade) (A B f g : term),
    FundTy Γ A -> FundTy (Γ,, A) B -> FundTm Γ (tProd gr A B) f -> FundTm Γ (tProd gr A B) g ->
    FundTmEq Γ tProp (tEq (tProd gr A B) f g) (eqPi gr A B f g).
  Proof.
    intros * fA fB ff fg; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ f g (FundTyPi (gr := gr) Γ A B fA fB) ff fg).
  Qed.

  Lemma FundTmEqObsEqSigRed : forall (Γ : context) (gr : grade) (A B u v : term),
    FundTy Γ A -> FundTy (Γ,, A) B -> FundTm Γ (tSig gr A B) u -> FundTm Γ (tSig gr A B) v ->
    FundTmEq Γ tProp (tEq (tSig gr A B) u v)
      (eqSigLike A B (tFst gr u) (tSnd gr u) (tFst gr v) (tSnd gr v)).
  Proof.
    intros * fA fB fu fv; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ u v (FundTySig Γ gr A B fA fB) fu fv).
  Qed.

  Lemma FundTmEqObsEqNatZZ : forall (Γ : context),
    FundCon Γ -> FundTmEq Γ tProp (tEq tNat tZero tZero) pTrue.
  Proof.
    intros * fΓ; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ _ _ (FundTyNat Γ fΓ) (FundTmZero Γ fΓ) (FundTmZero Γ fΓ)).
  Qed.

  Lemma FundTmEqObsEqNatZS : forall (Γ : context) (n : term),
    FundTm Γ tNat n -> FundTmEq Γ tProp (tEq tNat tZero (tSucc n)) pFalse.
  Proof.
    intros * fn; pose proof (FundTm.VΓ fn) as fΓ; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ _ _ (FundTyNat Γ fΓ) (FundTmZero Γ fΓ) (FundTmSucc Γ n fn)).
  Qed.

  Lemma FundTmEqObsEqNatSZ : forall (Γ : context) (m : term),
    FundTm Γ tNat m -> FundTmEq Γ tProp (tEq tNat (tSucc m) tZero) pFalse.
  Proof.
    intros * fm; pose proof (FundTm.VΓ fm) as fΓ; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ _ _ (FundTyNat Γ fΓ) (FundTmSucc Γ m fm) (FundTmZero Γ fΓ)).
  Qed.

  Lemma FundTmEqObsEqNatSS : forall (Γ : context) (m n : term),
    FundTm Γ tNat m -> FundTm Γ tNat n -> FundTmEq Γ tProp (tEq tNat (tSucc m) (tSucc n)) (tEq tNat m n).
  Proof.
    intros * fm fn; pose proof (FundTm.VΓ fm) as fΓ; eapply FundRedFwd; [| |obs_red].
    - exact (FundTmObsEq Γ _ _ _ (FundTyNat Γ fΓ) (FundTmSucc Γ m fm) (FundTmSucc Γ n fn)).
    - exact (FundTmObsEq Γ _ _ _ (FundTyNat Γ fΓ) fm fn).
  Qed.

  Lemma FundTmEqObsEqListNN : forall (Γ : context) (A A1 A2 : term),
    FundTy Γ A -> FundTm Γ (tList A) (tNil A1) -> FundTm Γ (tList A) (tNil A2) ->
    FundTmEq Γ tProp (tEq (tList A) (tNil A1) (tNil A2)) pTrue.
  Proof.
    intros * fA f1 f2; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ _ _ (FundTyList Γ A fA) f1 f2).
  Qed.

  Lemma FundTmEqObsEqListNC : forall (Γ : context) (A A1 A2 h t : term),
    FundTy Γ A -> FundTm Γ (tList A) (tNil A1) -> FundTm Γ (tList A) (tCons A2 h t) ->
    FundTmEq Γ tProp (tEq (tList A) (tNil A1) (tCons A2 h t)) pFalse.
  Proof.
    intros * fA f1 f2; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ _ _ (FundTyList Γ A fA) f1 f2).
  Qed.

  Lemma FundTmEqObsEqListCN : forall (Γ : context) (A A1 A2 h t : term),
    FundTy Γ A -> FundTm Γ (tList A) (tCons A1 h t) -> FundTm Γ (tList A) (tNil A2) ->
    FundTmEq Γ tProp (tEq (tList A) (tCons A1 h t) (tNil A2)) pFalse.
  Proof.
    intros * fA f1 f2; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsEq Γ _ _ _ (FundTyList Γ A fA) f1 f2).
  Qed.

  Lemma FundTmEqObsEqListCC : forall (Γ : context) (A A1 A2 h t h' t' : term),
    FundTy Γ A -> FundTy Γ A1 -> FundTyEq Γ A A1 -> FundTm Γ A h -> FundTm Γ (tList A) t ->
    FundTy Γ A2 -> FundTyEq Γ A A2 -> FundTm Γ A h' -> FundTm Γ (tList A) t' ->
    FundTmEq Γ tProp (tEq (tList A) (tCons A1 h t) (tCons A2 h' t'))
      (pAnd (tEq A h h') (tEq (tList A) t t')).
  Proof.
    intros * fA _ fA1 fh ft _ fA2 fh' ft'; eapply FundRedWhnf; [|obs_red|obs_wh].
    refine (FundTmObsEq Γ _ _ _ (FundTyList Γ A fA) (FundTmOfEq _) (FundTmOfEq _)).
    - exact (FundTmEqConsCong Γ A A1 A1 h h t t fA fA1 fA1 (FundTmEqRefl _ _ _ fh) (FundTmEqRefl _ _ _ ft)).
    - exact (FundTmEqConsCong Γ A A2 A2 h' h' t' t' fA fA2 fA2 (FundTmEqRefl _ _ _ fh')
        (FundTmEqRefl _ _ _ ft')).
  Qed.

  Lemma FundTmEqObsEqSigWRed : forall (Γ : context) (gr : grade) (A B A1 B1 a1 a2 A2 B2 b1 b2 : term),
    FundTy Γ A -> FundTy (Γ,, A) B -> FundTy Γ A1 -> FundTy (Γ,, A1) B1 ->
    FundTy Γ A2 -> FundTy (Γ,, A2) B2 ->
    FundTyEq Γ (tSigW gr A B) (tSigW gr A1 B1) -> FundTyEq Γ (tSigW gr A B) (tSigW gr A2 B2) ->
    FundTm Γ A a1 -> FundTm Γ B[a1..] a2 -> FundTm Γ A1 a1 -> FundTm Γ B1[a1..] a2 ->
    FundTm Γ A b1 -> FundTm Γ B[b1..] b2 -> FundTm Γ A2 b1 -> FundTm Γ B2[b1..] b2 ->
    FundTmEq Γ tProp (tEq (tSigW gr A B) (tPairW gr A1 B1 a1 a2) (tPairW gr A2 B2 b1 b2))
      (eqSigLike A B a1 a2 b1 b2).
  Proof.
    intros * fA fB fA1 fB1 fA2 fB2 fS1 fS2 fa1 fa2 fa1' fa2' fb1 fb2 fb1' fb2'.
    eapply FundRedWhnf; [|obs_red|obs_wh].
    refine (FundTmObsEq Γ _ _ _ (FundTySigW Γ gr A B fA fB) (FundTmOfEq _) (FundTmOfEq _)).
    - exact (FundTmEqPairWCong Γ gr A A1 A1 B B1 B1 a1 a1 a2 a2 fA fB fA1 fB1 fA1 fB1 fS1 fS1
        (FundTmEqRefl _ _ _ fa1) (FundTmEqRefl _ _ _ fa2) fa1' fa2' fa1' fa2').
    - exact (FundTmEqPairWCong Γ gr A A2 A2 B B2 B2 b1 b1 b2 b2 fA fB fA2 fB2 fA2 fB2 fS2 fS2
        (FundTmEqRefl _ _ _ fb1) (FundTmEqRefl _ _ _ fb2) fb1' fb2' fb1' fb2').
  Qed.

  Lemma FundTmEqObsEqTyRed : forall (Γ : context) (A B : term),
    isHeadType A -> isHeadType B -> FundTy Γ A -> FundTy Γ B ->
    FundTmEq Γ tProp (tEqTy A B) (eqTyRed A B).
  Proof.
    intros * hA hB fA fB.
    pose proof (FundTmObsEqTy Γ A B fA fB) as fL.
    assert (red : forall σ, [(tEqTy A B)[σ] ⤳* (eqTyRed A B)[σ]]).
    { intros σ; rewrite eqTyRed_subst by tea; cbn; apply red1; constructor; now apply isHeadType_subst. }
    destruct hA as [| | | | | | |A1| |]; destruct hB as [| | | | | | |B1| |];
      try solve [eapply FundRedWhnf; [exact fL|exact red|]; intros σ; rewrite eqTyRed_subst by constructor;
        cbn; try (destruct (Nat.eqb _ _));
        unfold pTrue, pFalse, pIff, pAnd, eqTyPi, eqTySig, eqTyId; constructor].
    eapply FundRedFwd; [exact fL| |exact red].
    exact (FundTmObsEqTy Γ A1 B1 (FundTyListPar fA) (FundTyListPar fB)).
  Qed.

  Lemma FundTmEqObsCastPiRed : forall (Γ : context) (gr : grade) (A B A' B' e f : term),
    FundTy Γ A -> FundTy (Γ,, A) B -> FundTy Γ A' -> FundTy (Γ,, A') B' ->
    FundTm Γ (tPrf (tEqTy (tProd gr A B) (tProd gr A' B'))) e -> FundTm Γ (tProd gr A B) f ->
    FundTmEq Γ (tProd gr A' B') (tCast (tProd gr A B) (tProd gr A' B') e f) (castPi gr A B A' B' e f).
  Proof.
    intros * fA fB fA' fB' fe ff; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsCast Γ _ _ e f (FundTyPi (gr := gr) Γ A B fA fB) (FundTyPi (gr := gr) Γ A' B' fA' fB')
      fe ff).
  Qed.

  Lemma FundTmEqObsCastSigRed : forall (Γ : context) (gr : grade) (A B A' B' e t : term),
    FundTy Γ A -> FundTy (Γ,, A) B -> FundTy Γ A' -> FundTy (Γ,, A') B' ->
    FundTm Γ (tPrf (tEqTy (tSig gr A B) (tSig gr A' B'))) e -> FundTm Γ (tSig gr A B) t ->
    FundTmEq Γ (tSig gr A' B') (tCast (tSig gr A B) (tSig gr A' B') e t) (castSig gr A B A' B' e t).
  Proof.
    intros * fA fB fA' fB' fe ft; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsCast Γ _ _ e t (FundTySig Γ gr A B fA fB) (FundTySig Γ gr A' B' fA' fB') fe ft).
  Qed.

  Lemma FundTmEqObsCastSigWRed : forall (Γ : context) (gr : grade) (A B A' B' e A0 B0 a b : term),
    FundTy Γ A -> FundTy (Γ,, A) B -> FundTy Γ A' -> FundTy (Γ,, A') B' ->
    FundTy Γ A0 -> FundTy (Γ,, A0) B0 -> FundTyEq Γ (tSigW gr A B) (tSigW gr A0 B0) ->
    FundTm Γ (tPrf (tEqTy (tSigW gr A B) (tSigW gr A' B'))) e ->
    FundTm Γ A a -> FundTm Γ B[a..] b -> FundTm Γ A0 a -> FundTm Γ B0[a..] b ->
    FundTmEq Γ (tSigW gr A' B') (tCast (tSigW gr A B) (tSigW gr A' B') e (tPairW gr A0 B0 a b))
      (castSigW gr A B A' B' e a b).
  Proof.
    intros * fA fB fA' fB' fA0 fB0 fS0 fe fa fb fa' fb'; eapply FundRedWhnf; [|obs_red|obs_wh].
    refine (FundTmObsCast Γ _ _ e _ (FundTySigW Γ gr A B fA fB) (FundTySigW Γ gr A' B' fA' fB') fe
      (FundTmOfEq _)).
    exact (FundTmEqPairWCong Γ gr A A0 A0 B B0 B0 a a b b fA fB fA0 fB0 fA0 fB0 fS0 fS0
      (FundTmEqRefl _ _ _ fa) (FundTmEqRefl _ _ _ fb) fa' fb' fa' fb').
  Qed.

  Lemma FundTmEqObsCastListNilRed : forall (Γ : context) (A A' e A0 : term),
    FundTy Γ A -> FundTy Γ A' -> FundTm Γ (tPrf (tEqTy (tList A) (tList A'))) e ->
    FundTy Γ A0 -> FundTyEq Γ A A0 ->
    FundTmEq Γ (tList A') (tCast (tList A) (tList A') e (tNil A0)) (tNil A').
  Proof.
    intros * fA fA' fe _ fA0; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsCast Γ _ _ e _ (FundTyList Γ A fA) (FundTyList Γ A' fA') fe
      (FundTmOfEq (FundTmEqNilCong Γ A A0 A0 fA fA0 fA0))).
  Qed.

  Lemma FundTmEqObsCastListConsRed : forall (Γ : context) (A A' e A0 h tl : term),
    FundTy Γ A -> FundTy Γ A' -> FundTm Γ (tPrf (tEqTy (tList A) (tList A'))) e ->
    FundTy Γ A0 -> FundTyEq Γ A A0 -> FundTm Γ A h -> FundTm Γ (tList A) tl ->
    FundTmEq Γ (tList A') (tCast (tList A) (tList A') e (tCons A0 h tl))
      (tCons A' (tCast A A' e h) (tCast (tList A) (tList A') e tl)).
  Proof.
    intros * fA fA' fe _ fA0 fh ftl; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsCast Γ _ _ e _ (FundTyList Γ A fA) (FundTyList Γ A' fA') fe
      (FundTmOfEq (FundTmEqConsCong Γ A A0 A0 h h tl tl fA fA0 fA0 (FundTmEqRefl _ _ _ fh)
        (FundTmEqRefl _ _ _ ftl)))).
  Qed.

  Lemma FundTmEqObsCastIdReflRed : forall (Γ : context) (A x y A' x' y' e A0 x0 y0 p : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y ->
    FundTy Γ A' -> FundTm Γ A' x' -> FundTm Γ A' y' ->
    FundTm Γ (tPrf (tEqTy (tId A x y) (tId A' x' y'))) e ->
    FundTy Γ A0 -> FundTm Γ A x0 -> FundTm Γ A y0 ->
    FundTyEq Γ A A0 -> FundTmEq Γ A x x0 -> FundTmEq Γ A y y0 ->
    FundTm Γ (tPrf (tEq A x y)) p ->
    FundTmEq Γ (tId A' x' y') (tCast (tId A x y) (tId A' x' y') e (tRefl A0 x0 y0 p))
      (tRefl A' x' y' (castIdProof A x y A' x' y' e p)).
  Proof.
    intros * fA fx fy fA' fx' fy' fe _ _ _ fA0 fx0 fy0 fp; eapply FundRedWhnf; [|obs_red|obs_wh].
    exact (FundTmObsCast Γ _ _ e _ (FundTyId Γ A x y fA fx fy) (FundTyId Γ A' x' y' fA' fx' fy') fe
      (FundTmObsReflGen Γ A A0 x x0 y y0 p fA fA0 fx0 fy0 fp)).
  Qed.



Lemma Fundamental : (forall Γ : context, [ |-[ de ] Γ ] -> FundCon (ta := ta) Γ)
    × (forall (Γ : context) (A : term), [Γ |-[ de ] A] -> FundTy (ta := ta) Γ A)
    × (forall (Γ : context) (A t : term), [Γ |-[ de ] t : A] -> FundTm (ta := ta) Γ A t)
    × (forall (Γ : context) (A B : term), [Γ |-[ de ] A ≅ B] -> FundTyEq (ta := ta) Γ A B)
    × (forall (Γ : context) (A t u : term), [Γ |-[ de ] t ≅ u : A] -> FundTmEq (ta := ta) Γ A t u).
  Proof.
  apply WfDeclInduction.
  + intros; now apply FundConNil.
  + intros; now apply FundConCons.
  + intros; now apply FundTyU.
  + intros; now apply FundTyPi.
  + intros; now apply FundTyNat.
  + intros; now apply FundTyEmpty.
  + intros; now apply FundTySig.
  + intros; now apply FundTyId.
  + intros; now apply FundTySigW.
  + intros; now apply FundTyList.
  + intros; now apply FundTyProp.
  + intros; now apply FundTyPrf.
  + intros; now apply FundTyUniv.
  + intros; now apply FundTmVar.
  + intros; now apply FundTmProd.
  + intros; now apply FundTmLambda.
  + intros; now eapply FundTmApp.
  + intros; now apply FundTmNat.
  + intros; now apply FundTmZero.
  + intros; now apply FundTmSucc.
  + intros; now apply FundTmNatElim.
  + intros; now apply FundTmEmpty.
  + intros; now apply FundTmEmptyElim.
  + intros; now apply FundTmSig.
  + intros; now apply FundTmPair.
  + intros; now eapply FundTmFst.
  + intros; now eapply FundTmSnd.
  + intros; now eapply FundTmId.
  + intros; now eapply FundTmRefl.
  + intros; now eapply FundTmIdElim.
  + intros; now apply FundTmSigW.
  + intros; now apply FundTmPairW.
  + intros; now eapply FundTmProdRec.
  + intros; now apply FundTmList.
  + intros; now apply FundTmNil.
  + intros; now apply FundTmCons.
  + intros; now apply FundTmListElim.
  + intros; now apply FundTmPrf.
  + intros; now apply FundTmPall.
  + intros; now apply FundTmPlam.
  + intros; now eapply FundTmPapp.
  + intros; now apply FundTmPAbsurd.
  + intros; now apply FundTmObsEq.
  + intros; now apply FundTmObsEqTy.
  + intros; now apply FundTmObsEqRefl.
  + intros; now apply FundTmObsEqTyRefl.
  + intros; now apply FundTmObsEqTransp.
  + intros; now apply FundTmObsCast.
  + intros; now eapply FundTmConv.
  + intros; now apply FundTyEqPiCong.
  + intros; now apply FundTyEqSigCong.
  + intros; now eapply FundTyEqId.
  + intros; now apply FundTyEqSigWCong.
  + intros; now apply FundTyEqList.
  + intros; now apply FundTyEqPrfCong.
  + intros; now apply FundTyEqRefl.
  + intros; now apply FundTyEqUniv.
  + intros; now apply FundTyEqSym.
  + intros; now eapply FundTyEqTrans.
  + intros; now apply FundTmEqBRed.
  + intros; now apply FundTmEqPiCong.
  + intros; now eapply FundTmEqAppCong.
  + intros; now apply FundTmEqLambdaCong.
  + intros; now apply FundTmEqFunEta.
  + intros; now apply FundTmEqSuccCong.
  + intros; now apply FundTmEqNatElimCong.
  + intros; now apply FundTmEqNatElimZero.
  + intros; now apply FundTmEqNatElimSucc.
  + intros; now apply FundTmEqEmptyElimCong.
  + intros; now apply FundTmEqSigCong.
  + intros; now apply FundTmEqPairCong.
  + intros; now apply FundTmEqSigEta.
  + intros; now eapply FundTmEqFstCong.
  + intros; now apply FundTmEqFstBeta.
  + intros; now eapply FundTmEqSndCong.
  + intros; now apply FundTmEqSndBeta.
  + intros; now apply FundTmEqIdCong.
  + intros; now apply FundTmEqReflCong.
  + intros; now apply FundTmEqIdElimCong.
  + intros; now apply FundTmEqIdElimRefl.
  + intros; now apply FundTmEqSigWCong.
  + intros; now apply FundTmEqPairWCong.
  + intros; now eapply FundTmEqProdRecCong.
  + intros Γ r gr A B C A' B' a b u **; eapply (FundTmEqProdRecBeta Γ r gr A B C A' B' a b u); tea.
  + intros; now apply FundTmEqListCong.
  + intros; now apply FundTmEqNilCong.
  + intros; now apply FundTmEqConsCong.
  + intros; now apply FundTmEqListElimCong.
  + intros; now apply FundTmEqListElimNil.
  + intros; now apply FundTmEqListElimCons.
  + intros; now apply FundTmEqPrfCong.
  + intros; now apply FundTmEqPallCong.
  + intros; now apply FundTmEqProofIrr.
  + intros; now apply FundTmEqPAbsurdCong.
  + intros; now apply FundTmEqObsEqCong.
  + intros; now apply FundTmEqObsEqTyCong.
  + intros; now apply FundTmEqObsCastCong.
  + intros; now apply FundTmEqObsCastRefl.
  + intros; now apply FundTmEqObsEqUnivRed.
  + intros; now apply FundTmEqObsEqPropRed.
  + intros; now apply FundTmEqObsEqPrfRed.
  + intros; now apply FundTmEqObsEqEmptyRed.
  + intros; now apply FundTmEqObsEqIdRed.
  + intros; now apply FundTmEqObsEqPiRed.
  + intros; now apply FundTmEqObsEqSigRed.
  + intros; now apply FundTmEqObsEqNatZZ.
  + intros; now apply FundTmEqObsEqNatZS.
  + intros; now apply FundTmEqObsEqNatSZ.
  + intros; now apply FundTmEqObsEqNatSS.
  + intros; now apply FundTmEqObsEqListNN.
  + intros; now apply FundTmEqObsEqListNC.
  + intros; now apply FundTmEqObsEqListCN.
  + intros; now apply FundTmEqObsEqListCC.
  + intros; now apply FundTmEqObsEqSigWRed.
  + intros; now apply FundTmEqObsEqTyRed.
  + intros; now apply FundTmEqObsCastPiRed.
  + intros; now apply FundTmEqObsCastSigRed.
  + intros; now apply FundTmEqObsCastSigWRed.
  + intros; now apply FundTmEqObsCastListNilRed.
  + intros; now apply FundTmEqObsCastListConsRed.
  + intros; now apply FundTmEqObsCastIdReflRed.
  + intros; now apply FundTmEqRefl.
  + intros; now eapply FundTmEqConv.
  + intros; now apply FundTmEqSym.
  + intros; now eapply FundTmEqTrans.
  Qed.

(** ** Well-typed substitutions are also valid *)

  Corollary Fundamental_subst Γ Δ σ (wfΓ : [|-[ta] Γ ]) :
    [|-[de] Δ] ->
    [Γ |-[de]s σ : Δ] ->
    FundSubst Γ Δ wfΓ σ.
  Proof.
    intros HΔ.
    induction 1 as [|σ Δ A Hσ IH Hσ0].
    - exists validEmpty.
      now constructor.
    - inversion HΔ as [|?? HΔ' HA] ; subst ; clear HΔ ; refold.
      destruct IH ; tea.
      apply Fundamental in Hσ0 as [?? Hσ0].
      eapply Fundamental in HA as [].
      unshelve econstructor.
      1: now eapply validSnoc.
      unshelve econstructor.
      + now eapply irrelevanceSubst.
      + now eapply redValidTm'.
  Qed.

  Corollary Fundamental_subst_conv Γ Δ σ σ' (wfΓ : [|-[ta] Γ ]) :
    [|-[de] Δ] ->
    [Γ |-[de]s σ ≅ σ' : Δ] ->
    FundSubstConv Γ Δ wfΓ σ σ'.
  Proof.
    intros HΔ.
    induction 1 as [|σ τ Δ A Hσ IH Hσ0].
    - unshelve econstructor.
      1: eapply validEmpty.
      all: now econstructor.
    - inversion HΔ as [|?? HΔ' HA] ; subst ; clear HΔ ; refold.
      destruct IH ; tea.
      apply Fundamental in Hσ0 as [?? Hστ] ; cbn in *.
      eapply Fundamental in HA as [? HA].
      unshelve econstructor.
      + now eapply validSnoc.
      + unshelve econstructor.
        1: now eapply irrelevanceSubst.
        eapply irrLREq; [reflexivity| now eapply redValidTm].
  Qed.

End Fundamental.
