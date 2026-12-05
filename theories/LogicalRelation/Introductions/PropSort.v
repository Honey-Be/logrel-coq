(** * LogRel.LogicalRelation.Introductions.PropSort : introduction lemmas for the sort of
  impredicative propositions [tProp], proof types [tPrf P], propositions and proofs (stage J). *)
From LogRel Require Import Utils Syntax.All GenericTyping LogicalRelation.
From LogRel.LogicalRelation Require Import Properties.
From LogRel.LogicalRelation.Introductions Require Import Universe.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section PropSort.
Context `{GenericTypingProperties}.

(** ** The sort of propositions *)

Lemma propSortRedTy {Γ} : [|- Γ] -> [Γ ||-Prop tProp ≅ tProp].
Proof. intros; constructor; eapply redtywf_refl; now eapply wft_propsort. Defined.

Lemma propSortRed {Γ l} : [|- Γ] -> [Γ ||-<l> tProp].
Proof. intros; now apply LRPropSort_, propSortRedTy. Defined.

(** A proposition in weak-head normal form is reducible as soon as it is well typed;
  the relation is the same at every reducibility proof of [tProp]. *)
Lemma propTmEq_whnf {Γ l t u B} (RP : [Γ ||-<l> tProp ≅ B]) :
  isProp t -> isProp u ->
  [Γ |- t : tProp] -> [Γ |- u : tProp] -> [Γ |- t ≅ u : tProp] -> PropNfEq Γ t u ->
  [RP | Γ ||- t ≅ u : tProp].
Proof.
  intros pt pu wt wu conv sh.
  assert (wfΓ : [|- Γ]) by (eapply wfc_wft; now escape).
  eapply (irrLR (LRPropSort_ l (propSortRedTy wfΓ)) RP); cbn.
  exists t u; tea; now eapply redtmwf_refl.
Qed.

Lemma propTmEq_red {Γ l t u t' u' B} (RP : [Γ ||-<l> tProp ≅ B]) :
  [Γ |- t :⤳*: t' : tProp] -> [Γ |- u :⤳*: u' : tProp] ->
  isProp t' -> isProp u' -> [Γ |- t' ≅ u' : tProp] -> PropNfEq Γ t' u' ->
  [RP | Γ ||- t ≅ u : tProp].
Proof.
  intros rt ru pt pu conv sh.
  assert (wfΓ : [|- Γ]) by (eapply wfc_wft; now escape).
  eapply (irrLR (LRPropSort_ l (propSortRedTy wfΓ)) RP); cbn.
  now exists t' u'.
Qed.

(** ** Proof types *)

Lemma prfRedTy {Γ P P'} :
  [Γ |- P : tProp] -> [Γ |- P' : tProp] -> [Γ |- P ≅ P' : tProp] ->
  [Γ ||-Prf tPrf P ≅ tPrf P'].
Proof.
  intros wP wP' eqP.
  unshelve eapply (@Build_PrfRedTy _ _ _ _ _ _ _ _ P P'); tea.
  all: eapply redtywf_refl, wft_term; now eapply ty_prf.
Defined.

Lemma prfRed {Γ l P P'} :
  [Γ |- P : tProp] -> [Γ |- P' : tProp] -> [Γ |- P ≅ P' : tProp] ->
  [Γ ||-<l> tPrf P ≅ tPrf P'].
Proof. intros; now apply LRPrf_, prfRedTy. Defined.

Lemma prfURedTm {Γ l P} : [Γ |- P : tProp] -> URedTm l Γ (tPrf P).
Proof.
  intros; exists (tPrf P); [|constructor].
  eapply redtmwf_refl; now eapply ty_prf.
Defined.

Lemma prfTermRed {Γ P P'} (wfΓ : [|- Γ]) :
  [Γ |- P : tProp] -> [Γ |- P' : tProp] -> [Γ |- P ≅ P' : tProp] ->
  [Γ ||-<one> tPrf P ≅ tPrf P' : U | LRU_ (redUOneCtx wfΓ)].
Proof.
  intros wP wP' eqP.
  unshelve eexists (prfURedTm wP) (prfURedTm wP'); cbn.
  1: now eapply convtm_prf.
  now eapply (prfRed (l:=zero)).
Defined.

(** A proof in weak-head normal form is reducible as soon as it is well typed (and, when it is
  neutral, convertible to itself as a neutral): the relation on proofs relates any two such
  proofs of the same proposition. *)
Lemma prfTmEq_red {Γ l P B t u t' u'} (RA : [Γ ||-<l> tPrf P ≅ B]) :
  [Γ |- t :⤳*: t' : tPrf P] -> [Γ |- u :⤳*: u' : tPrf P] ->
  whnf t' -> whnf u' ->
  (whne t' -> [Γ |- t' ~ t' : tPrf P]) -> (whne u' -> [Γ |- u' ~ u' : tPrf P]) ->
  [RA | Γ ||- t ≅ u : tPrf P].
Proof.
  intros rt ru wt wu nt nu.
  destruct (invLREqL RA redIdAlg (PrfType (P:=P))) as [h [-> hP]]; cbn in hP.
  exists t' u'; tea; change (PrfRedTy.outTy h) with (tPrf (PrfRedTy.propL h)); now rewrite hP.
Qed.

Lemma prfTmEq_whnf {Γ l P B t u} (RA : [Γ ||-<l> tPrf P ≅ B]) :
  [Γ |- t : tPrf P] -> [Γ |- u : tPrf P] -> whnf t -> whnf u ->
  (whne t -> [Γ |- t ~ t : tPrf P]) -> (whne u -> [Γ |- u ~ u : tPrf P]) ->
  [RA | Γ ||- t ≅ u : tPrf P].
Proof.
  intros; eapply (prfTmEq_red (t':=t) (u':=u)); tea; now eapply redtmwf_refl.
Qed.

(** Any two reducible proofs of the same proposition are related. *)
Lemma prfTmEq_irr {Γ l P B t t' u u'} (RA : [Γ ||-<l> tPrf P ≅ B]) :
  [RA | Γ ||- t ≅ t' : tPrf P] -> [RA | Γ ||- u ≅ u' : tPrf P] ->
  [RA | Γ ||- t ≅ u' : tPrf P].
Proof.
  destruct (invLREqL RA redIdAlg (PrfType (P:=P))) as [h [-> hP]]; cbn in hP.
  intros [nt nt' rt rt' wt wt' et et'] [nu nu' ru ru' wu wu' eu eu'].
  exists nt nu'; tea.
Qed.

End PropSort.
