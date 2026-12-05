(** * LogRel.Fundamental: declarative typing implies the logical relation, for any generic instance. *)
From LogRel Require Import Utils Syntax.All GenericTyping DeclarativeTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.Validity Require Import Validity Irrelevance Properties ValidityTactics.
From LogRel.Validity.Introductions Require Import Application Universe Pi Lambda Var Nat Empty SimpleArr Sigma Id SigmaW List PropSort.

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

  Lemma FundTmRefl : forall (Γ : context) (A x : term),
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ (tId A x x) (tRefl A x).
  Proof.
    intros * [] []; unshelve econstructor.
    3: now eapply reflValid.
    now eapply IdValid.
  Qed.

  Lemma FundTmIdElim : forall (Γ : context) (A x P hr y e : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr ->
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

  Lemma FundTmEqReflCong : forall (Γ : context) (A A' x x' : term),
    FundTyEq Γ A A' -> FundTmEq Γ A x x' -> FundTmEq Γ (tId A x x) (tRefl A x) (tRefl A' x').
  Proof.
    intros * [] []; unshelve econstructor; tea.
    2: eapply reflValid; try irrValid.
    eapply IdValid; irrValid.
    Unshelve. all: irrValid.
  Qed.

  Lemma FundTmEqIdElimCong : forall (Γ : context) (A A' x x' P P' hr hr' y y' e e' : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTyEq Γ A A' ->
    FundTmEq Γ A x x' ->
    FundTyEq ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
    FundTmEq Γ P[tRefl A x .: x..] hr hr' ->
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


  Lemma FundTmEqIdElimRefl : forall (Γ : context) (A x P hr y A' z : term),
    FundTy Γ A ->
    FundTm Γ A x ->
    FundTy ((Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A ⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr ->
    FundTm Γ A y ->
    FundTy Γ A' ->
    FundTm Γ A z ->
    FundTyEq Γ A A' ->
    FundTmEq Γ A x y ->
    FundTmEq Γ A x z -> FundTmEq Γ P[tRefl A' z .: y..] (tIdElim A x P hr y (tRefl A' z)) hr.
  Proof.
    intros * [] [] [] [] [] [] [] [? VAA'] [] [].
    pose (VA' := urefl VAA').
    assert [_ ||-v<one> x ≅ z : _ | _ | VA'] by irrValid.
    assert [_ ||-v<one> y ≅ z : _ | _ | VA'] by irrValid.
    econstructor.
    eapply IdElimReflValid; irrValid.
    Unshelve.
      1: tea. 1,2: irrValid.
      + unshelve eapply idElimMotiveCtxEq; tea; first [exact one |irrValid].
      + irrValid.
      + unshelve (eapply IdValid; irrValid); irrValid.
      + eapply irrValidTm.
        2: eapply reflValid, urefl; tea.
        1: eapply IdValid; irrValid.
        exact one.
    Unshelve.
      2: tea. 3: irrValid.
      2:eapply IdValid; now symmetry.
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
