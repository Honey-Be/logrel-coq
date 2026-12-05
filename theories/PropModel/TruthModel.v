(** * LogRel.PropModel.TruthModel: a truth model of stage J (impredicative [Prop]).

    The logical relation of stage J says nothing about proofs: a reducible proof is just a
    well-typed one.  So it gives normalisation and decidability, but not consistency.  This
    file builds a second, closed model in which a proposition is a Rocq proposition, and
    derives consistency and canonicity from it.

    The model is a PER model on terms (realisability style): a type is interpreted as a
    relation on pairs (term, information).  The information is what a term carries beyond
    its reduction behaviour:
    - a proposition carries a Rocq proposition (its truth value),
    - a small type (a code in [U]) carries the relation that interprets it,
    - a function into such things carries a function on (term, information) pairs,
    - pairs and lists carry pairs and sequences of information,
    - everything else carries nothing.
    The shape of the information is a skeleton [sk]; [Sem k] is the Rocq type of the
    information of skeleton [k].  The skeleton of the elements of a type is computed from
    its syntax by [esk]: large types (those built with [Prop] or [U]) are never the result
    of a computation, since only codes of [U] are, and codes carry no information.

    Propositions are interpreted as ¬¬-stable Rocq propositions (Girard's reducibility
    candidates degenerate to truth values, since proofs are irrelevant and never compute).
    With stable truth values the model also validates the law of excluded middle, so it
    gives consistency and canonicity of J with [lem] assumed.

    Data are interpreted by their terms: [ℕ] relates two terms that reduce (weak-head,
    untyped) to the same numeral; [Id A x y] relates terms that reduce to [refl] when [x]
    and [y] are related; [Σʷ] and [List] likewise.  The model uses only untyped weak-head
    reduction (its determinism), not the logical relation of the fork. *)
From Stdlib Require Import Eqdep_dec.
From LogRel Require Import Utils Syntax.All.

(** ** Skeletons and their information *)

Inductive sk : Set := kN | kP | kT (a : sk) | kA (a b : sk) | kS (a b : sk) | kL (a : sk).

Definition sk_eq_dec (a b : sk) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Fixpoint Sem (k : sk) : Type :=
  match k with
  | kN => unit
  | kP => Prop
  | kT a => term -> Sem a -> term -> Sem a -> Prop
  | kA a b => term -> Sem a -> Sem b
  | kS a b => prod (Sem a) (Sem b)
  | kL a => nat -> Sem a
  end.

Fixpoint dflt (k : sk) : Sem k :=
  match k as k0 return Sem k0 with
  | kN => tt
  | kP => True
  | kT a => fun _ _ _ _ => False
  | kA a b => fun _ _ => dflt b
  | kS a b => (dflt a, dflt b)
  | kL a => fun _ => dflt a
  end.

Definition D : Type := sigT Sem.
Definition dN : D := existT Sem kN tt.

Definition as_ (k : sk) (d : D) : Sem k :=
  match sk_eq_dec (projT1 d) k with
  | left e => eq_rect _ Sem (projT2 d) _ e
  | right _ => dflt k
  end.

Lemma as_self k (v : Sem k) : as_ k (existT Sem k v) = v.
Proof.
  unfold as_; cbn [projT1 projT2].
  destruct (sk_eq_dec k k) as [e|n]; [|now destruct n].
  now rewrite (UIP_dec sk_eq_dec e eq_refl).
Qed.

Lemma as_other k (d : D) : projT1 d <> k -> as_ k d = dflt k.
Proof.
  intros n; unfold as_; destruct (sk_eq_dec (projT1 d) k); [contradiction|reflexivity].
Qed.

Lemma as_eta (d : D) : existT Sem (projT1 d) (as_ (projT1 d) d) = d.
Proof. destruct d as [k v]; cbn [projT1]; now rewrite as_self. Qed.

(** Smart constructors: a function into, a pair of, or a list of information-free things
    is information-free. *)
Definition isN (k : sk) : bool := match k with kN => true | _ => false end.
Definition mkA (a b : sk) : sk := if isN b then kN else kA a b.
Definition mkS (a b : sk) : sk := if andb (isN a) (isN b) then kN else kS a b.
Definition mkL (a : sk) : sk := if isN a then kN else kL a.

Definition dapp (d : D) (t : term) (x : D) : D :=
  match d with
  | existT _ (kA a b) g => existT Sem b (g t (as_ a x))
  | _ => dN
  end.

Definition dlam (a b : sk) (f : term -> Sem a -> Sem b) : D :=
  if isN b then dN else existT Sem (kA a b) f.

Definition dfst (d : D) : D :=
  match d with
  | existT _ (kS a b) p => existT Sem a (fst p)
  | _ => dN
  end.

Definition dsnd (d : D) : D :=
  match d with
  | existT _ (kS a b) p => existT Sem b (snd p)
  | _ => dN
  end.

Definition dpair (a b : sk) (x y : D) : D :=
  if andb (isN a) (isN b) then dN else existT Sem (kS a b) (as_ a x, as_ b y).

Definition delem (d : D) (n : nat) : D :=
  match d with
  | existT _ (kL a) f => existT Sem a (f n)
  | _ => dN
  end.

Definition dtail (d : D) : D :=
  match d with
  | existT _ (kL a) f => existT Sem (kL a) (fun n => f (S n))
  | _ => dN
  end.

Definition dnil (a : sk) : D := if isN a then dN else existT Sem (kL a) (fun _ => dflt a).

Definition dcons (a : sk) (hd tl : D) : D :=
  if isN a then dN else
  existT Sem (kL a) (fun n => match n with 0 => as_ a hd | S m => as_ (kL a) tl m end).

Definition dty (k : sk) (R : Sem (kT k)) : D := existT Sem (kT k) R.

(** ** Extensional equality of information *)

Fixpoint SE (k : sk) : Sem k -> Sem k -> Prop :=
  match k as k0 return Sem k0 -> Sem k0 -> Prop with
  | kN => fun _ _ => True
  | kP => fun P Q => P <-> Q
  | kT a => fun R R' => forall t x x' u y y', SE a x x' -> SE a y y' -> (R t x u y <-> R' t x' u y')
  | kA a b => fun f g => forall t x x', SE a x x' -> SE b (f t x) (g t x')
  | kS a b => fun p q => SE a (fst p) (fst q) /\ SE b (snd p) (snd q)
  | kL a => fun f g => forall n, SE a (f n) (g n)
  end.

Lemma SE_sym_trans k :
  (forall x y, SE k x y -> SE k y x) /\ (forall x y z, SE k x y -> SE k y z -> SE k x z).
Proof.
  induction k as [| |a IHa|a IHa b IHb|a IHa b IHb|a IHa]; cbn; split.
  - easy.
  - easy.
  - intros ?? []; now split.
  - intros ??? [] []; split; eauto.
  - intros R R' H t x x' u y y' hx hy.
    symmetry; apply H; now apply IHa.
  - intros R R' R'' H H' t x x' u y y' hx hy.
    assert (SE a x x) by (eapply (proj2 IHa); [exact hx|now apply (proj1 IHa)]).
    assert (SE a y y) by (eapply (proj2 IHa); [exact hy|now apply (proj1 IHa)]).
    etransitivity; [now apply H|now apply H'].
  - intros f g H t x x' hx. apply (proj1 IHb), H, (proj1 IHa), hx.
  - intros f g h H H' t x x' hx.
    assert (SE a x x) by (eapply (proj2 IHa); [exact hx|now apply (proj1 IHa)]).
    eapply (proj2 IHb); [now apply H|now apply H'].
  - intros p q []; split; [now apply IHa|now apply IHb].
  - intros p q r [] []; split; [eapply (proj2 IHa)|eapply (proj2 IHb)]; eassumption.
  - intros f g H n; now apply IHa.
  - intros f g h H H' n; eapply (proj2 IHa); [apply H|apply H'].
Qed.

Lemma SE_sym k x y : SE k x y -> SE k y x.
Proof. apply (SE_sym_trans k). Qed.

Lemma SE_trans k x y z : SE k x y -> SE k y z -> SE k x z.
Proof. apply (SE_sym_trans k). Qed.

Lemma SE_l k x y : SE k x y -> SE k x x.
Proof. intros H; eapply SE_trans; [exact H|now apply SE_sym]. Qed.

Lemma SE_r k x y : SE k x y -> SE k y y.
Proof. intros H; eapply SE_trans; [apply SE_sym; exact H|exact H]. Qed.

Lemma dflt_SE k : SE k (dflt k) (dflt k).
Proof. induction k; cbn; try easy; try now split. Qed.

(** Extensional equality of packed information: same skeleton, and equal at every
    skeleton (at skeletons other than its own, both sides are the default). *)
Definition DE (d d' : D) : Prop := projT1 d = projT1 d' /\ forall k, SE k (as_ k d) (as_ k d').

Lemma DE_sym d d' : DE d d' -> DE d' d.
Proof. intros [e H]; split; [easy|intros k; now apply SE_sym]. Qed.

Lemma DE_trans d d' d'' : DE d d' -> DE d' d'' -> DE d d''.
Proof. intros [e H] [e' H']; split; [congruence|intros k; eapply SE_trans; eauto]. Qed.

Lemma DE_l d d' : DE d d' -> DE d d.
Proof. intros H; eapply DE_trans; [exact H|now apply DE_sym]. Qed.

Lemma DE_existT k v v' : SE k v v' -> DE (existT Sem k v) (existT Sem k v').
Proof.
  intros H; split; [reflexivity|intros k'].
  destruct (sk_eq_dec k k') as [<-|n].
  - now rewrite !as_self.
  - rewrite !as_other by easy; apply dflt_SE.
Qed.

Lemma DE_as k d d' : DE d d' -> SE k (as_ k d) (as_ k d').
Proof. intros [_ H]; apply H. Qed.

Lemma DE_inv k v v' : DE (existT Sem k v) (existT Sem k v') -> SE k v v'.
Proof. intros H; pose proof (DE_as k _ _ H) as H'; now rewrite !as_self in H'. Qed.

Lemma dN_DE : DE dN dN.
Proof. now apply DE_existT. Qed.

Lemma isN_true k : isN k = true -> k = kN.
Proof. destruct k; cbn; intros; congruence. Qed.

Lemma dapp_DE d d' t x x' : DE d d' -> DE x x' -> DE (dapp d t x) (dapp d' t x').
Proof.
  destruct d as [k v], d' as [k' v']; intros [e H] hx; cbn in e; subst k'.
  pose proof (H k) as Hk; rewrite !as_self in Hk.
  destruct k; cbn; try apply dN_DE.
  apply DE_existT; apply Hk, DE_as, hx.
Qed.

Lemma dfst_DE d d' : DE d d' -> DE (dfst d) (dfst d').
Proof.
  destruct d as [k v], d' as [k' v']; intros [e H]; cbn in e; subst k'.
  pose proof (H k) as Hk; rewrite !as_self in Hk.
  destruct k; cbn; try apply dN_DE.
  apply DE_existT, Hk.
Qed.

Lemma dsnd_DE d d' : DE d d' -> DE (dsnd d) (dsnd d').
Proof.
  destruct d as [k v], d' as [k' v']; intros [e H]; cbn in e; subst k'.
  pose proof (H k) as Hk; rewrite !as_self in Hk.
  destruct k; cbn; try apply dN_DE.
  apply DE_existT, Hk.
Qed.

Lemma dpair_DE a b x x' y y' : DE x x' -> DE y y' -> DE (dpair a b x y) (dpair a b x' y').
Proof.
  intros hx hy; unfold dpair; destruct (andb (isN a) (isN b)); [apply dN_DE|].
  apply DE_existT; split; cbn; now apply DE_as.
Qed.

Lemma dlam_DE a b f f' : SE (kA a b) f f' -> DE (dlam a b f) (dlam a b f').
Proof. intros H; unfold dlam; destruct (isN b); [apply dN_DE|now apply DE_existT]. Qed.

Lemma delem_DE d d' n : DE d d' -> DE (delem d n) (delem d' n).
Proof.
  destruct d as [k v], d' as [k' v']; intros [e H]; cbn in e; subst k'.
  pose proof (H k) as Hk; rewrite !as_self in Hk.
  destruct k; cbn; try apply dN_DE.
  apply DE_existT, Hk.
Qed.

Lemma dtail_DE d d' : DE d d' -> DE (dtail d) (dtail d').
Proof.
  destruct d as [k v], d' as [k' v']; intros [e H]; cbn in e; subst k'.
  pose proof (H k) as Hk; rewrite !as_self in Hk.
  destruct k; cbn; try apply dN_DE.
  apply DE_existT; intros n; apply Hk.
Qed.

Lemma dnil_DE a : DE (dnil a) (dnil a).
Proof.
  unfold dnil; destruct (isN a); [apply dN_DE|].
  apply DE_existT; intros n; apply dflt_SE.
Qed.

Lemma dcons_DE a x x' y y' : DE x x' -> DE y y' -> DE (dcons a x y) (dcons a x' y').
Proof.
  intros hx hy; unfold dcons; destruct (isN a); [apply dN_DE|].
  apply DE_existT; intros [|n]; cbn.
  - now apply DE_as.
  - now apply (DE_as (kL a)).
Qed.

(** ** Description: the information singled out by a relation *)

Fixpoint selR (k : sk) : (Sem k -> Prop) -> Sem k :=
  match k as k0 return (Sem k0 -> Prop) -> Sem k0 with
  | kN => fun _ => tt
  | kP => fun Rel => forall v : Prop, Rel v -> v
  | kT a => fun Rel t x u y => forall v : Sem (kT a), Rel v -> v t x u y
  | kA a b => fun Rel t x => selR b (fun w => exists v : Sem (kA a b), Rel v /\ w = v t x)
  | kS a b => fun Rel =>
      (selR a (fun w => exists v : Sem (kS a b), Rel v /\ w = fst v),
       selR b (fun w => exists v : Sem (kS a b), Rel v /\ w = snd v))
  | kL a => fun Rel n => selR a (fun w => exists v : Sem (kL a), Rel v /\ w = v n)
  end.

(** Two relations that correspond (each member of one is equal to a member of the other)
    and have proper members describe equal information. *)
Definition Corr k (Rel Rel' : Sem k -> Prop) : Prop :=
  (forall v, Rel v -> SE k v v /\ exists v', Rel' v' /\ SE k v v') /\
  (forall v', Rel' v' -> SE k v' v' /\ exists v, Rel v /\ SE k v v').

Lemma selR_corr k Rel Rel' : Corr k Rel Rel' -> SE k (selR k Rel) (selR k Rel').
Proof.
  induction k as [| |a IHa|a IHa b IHb|a IHa b IHb|a IHa] in Rel, Rel' |- *;
    cbn; intros [H1 H2].
  - easy.
  - split.
    + intros h v' hv'. destruct (H2 v' hv') as [_ [v [hv e]]]. apply e, h, hv.
    + intros h v hv. destruct (H1 v hv) as [_ [v' [hv' e]]]. apply e, h, hv'.
  - intros t x x' u y y' hx hy; split.
    + intros h v' hv'. destruct (H2 v' hv') as [_ [v [hv e]]].
      apply (e t x x' u y y' hx hy), h, hv.
    + intros h v hv. destruct (H1 v hv) as [_ [v' [hv' e]]].
      apply (e t x x' u y y' hx hy), h, hv'.
  - intros t x x' hx; apply IHb; split.
    + intros w [v [hv ->]]. destruct (H1 v hv) as [hvv [v' [hv' e]]].
      split; [apply hvv; now apply SE_l in hx|].
      exists (v' t x'); split; [now exists v'|now apply e].
    + intros w [v' [hv' ->]]. destruct (H2 v' hv') as [hvv [v [hv e]]].
      split; [apply hvv; now apply SE_r in hx|].
      exists (v t x); split; [now exists v|now apply e].
  - split; [apply IHa|apply IHb]; split.
    + intros w [v [hv ->]]. destruct (H1 v hv) as [[] [v' [hv' []]]].
      split; [easy|]. exists (fst v'); split; [now exists v'|easy].
    + intros w [v' [hv' ->]]. destruct (H2 v' hv') as [[] [v [hv []]]].
      split; [easy|]. exists (fst v); split; [now exists v|easy].
    + intros w [v [hv ->]]. destruct (H1 v hv) as [[] [v' [hv' []]]].
      split; [easy|]. exists (snd v'); split; [now exists v'|easy].
    + intros w [v' [hv' ->]]. destruct (H2 v' hv') as [[] [v [hv []]]].
      split; [easy|]. exists (snd v); split; [now exists v|easy].
  - intros n; apply IHa; split.
    + intros w [v [hv ->]]. destruct (H1 v hv) as [hvv [v' [hv' e]]].
      split; [apply hvv|]. exists (v' n); split; [now exists v'|apply e].
    + intros w [v' [hv' ->]]. destruct (H2 v' hv') as [hvv [v [hv e]]].
      split; [apply hvv|]. exists (v n); split; [now exists v|apply e].
Qed.

Lemma selR_single k Rel v0 : (forall v, Rel v <-> v = v0) -> SE k v0 v0 -> SE k (selR k Rel) v0.
Proof.
  induction k as [| |a IHa|a IHa b IHb|a IHa b IHb|a IHa] in Rel, v0 |- *; cbn; intros H hv0.
  - easy.
  - split.
    + intros h; apply h, H; reflexivity.
    + intros h v hv; apply H in hv; now subst.
  - intros t x x' u y y' hx hy; split.
    + intros h. apply (hv0 t x x' u y y' hx hy), h, H; reflexivity.
    + intros h v hv; apply H in hv; subst.
      apply (hv0 t x x' u y y' hx hy), h.
  - intros t x x' hx.
    eapply SE_trans; [apply (IHb _ (v0 t x))|now apply hv0].
    + intros w; split; [intros [v [hv ->]]; apply H in hv; now subst|intros ->; exists v0; split; [now apply H|easy]].
    + apply hv0. now apply SE_l in hx.
  - destruct hv0 as [h1 h2]; split.
    + apply IHa; [|easy]. intros w; split; [intros [v [hv ->]]; apply H in hv; now subst|intros ->; exists v0; split; [now apply H|easy]].
    + apply IHb; [|easy]. intros w; split; [intros [v [hv ->]]; apply H in hv; now subst|intros ->; exists v0; split; [now apply H|easy]].
  - intros n; apply IHa; [|apply hv0].
    intros w; split; [intros [v [hv ->]]; apply H in hv; now subst|intros ->; exists v0; split; [now apply H|easy]].
Qed.

(** ** Skeleton of the elements of a type *)

Fixpoint esk (t : term) : sk :=
  match t with
  | tSort _ => kT kN
  | tProp => kP
  | tProd _ A B => mkA (esk A) (esk B)
  | tSig _ A B => mkS (esk A) (esk B)
  | tSigW _ A B => mkS (esk A) (esk B)
  | tList A => mkL (esk A)
  | _ => kN
  end.

(** ** Ingredients of the interpretation *)

Definition rd (t u : term) : Prop := inhabited (RedClosureAlg t u).

(** Truth values: ¬¬-stable propositions. *)
Definition Stable (C : Prop) : Prop := ~ ~ C -> C.

(** A good interpretation of a type: a proper partial equivalence relation, closed under
    weak-head expansion.  Only proper information matters: the interpretation of a term
    is always proper, and the conditions say nothing about improper information. *)
Definition PERok {k} (R : Sem (kT k)) : Prop :=
  SE (kT k) R R /\
  (forall t x u y, SE k x x -> SE k y y -> R t x u y -> R u y t x) /\
  (forall t x u y v z, SE k x x -> SE k y y -> SE k z z -> R t x u y -> R u y v z -> R t x v z) /\
  (forall t t' x u y, SE k x x -> SE k y y -> OneRedAlg t' t -> R t x u y -> R t' x u y).

Inductive NatR : term -> term -> Prop :=
| natR0 t u : rd t tZero -> rd u tZero -> NatR t u
| natRS t u t1 u1 : rd t (tSucc t1) -> rd u (tSucc u1) -> NatR t1 u1 -> NatR t u.

Section Iter.
  Context {k : sk}.

  Inductive NatIter (z : Sem k) (st : term -> Sem k -> Sem k) : term -> Sem k -> Prop :=
  | ni_zero t : rd t tZero -> NatIter z st t z
  | ni_succ t t1 w : rd t (tSucc t1) -> NatIter z st t1 w -> NatIter z st t (st t1 w).

  Inductive ListIter (nl : Sem k) (st : term -> D -> term -> D -> Sem k -> Sem k) :
    term -> D -> Sem k -> Prop :=
  | li_nil l d A1 : rd l (tNil A1) -> ListIter nl st l d nl
  | li_cons l d A1 h tl w : rd l (tCons A1 h tl) -> ListIter nl st tl (dtail d) w ->
      ListIter nl st l d (st h (delem d 0) tl (dtail d) w).
End Iter.

Inductive ListR {a : sk} (RA : Sem (kT a)) : term -> D -> term -> D -> Prop :=
| lr_nil l d l' d' A1 A1' : rd l (tNil A1) -> rd l' (tNil A1') -> ListR RA l d l' d'
| lr_cons l d l' d' A1 h tl A1' h' tl' : rd l (tCons A1 h tl) -> rd l' (tCons A1' h' tl') ->
    RA h (as_ a (delem d 0)) h' (as_ a (delem d' 0)) -> ListR RA tl (dtail d) tl' (dtail d') ->
    ListR RA l d l' d'.

(** Interpretations of the type formers. *)

Definition NatRel : Sem (kT kN) := fun t _ u _ => NatR t u.
Definition EmptyRel : Sem (kT kN) := fun _ _ _ _ => False.
Definition URel : Sem (kT (kT kN)) := fun _ R _ R' => @PERok kN R /\ @PERok kN R' /\ SE (kT kN) R R'.
Definition PropRel : Sem (kT kP) := fun _ C _ C' => Stable C /\ Stable C' /\ (C <-> C').
Definition PrfRel (C : Prop) : Sem (kT kN) := fun _ _ _ _ => C.

Definition PiR ka kb gr (RA : Sem (kT ka)) (RB : term -> D -> Sem (kT kb)) : Sem (kT (mkA ka kb)) :=
  fun f g f' g' => forall a va a' va', SE ka va va -> SE ka va' va' -> RA a va a' va' ->
    RB a (existT Sem ka va)
      (tApp gr f a) (as_ kb (dapp (existT Sem (mkA ka kb) g) a (existT Sem ka va)))
      (tApp gr f' a') (as_ kb (dapp (existT Sem (mkA ka kb) g') a' (existT Sem ka va'))).

Definition SigR ka kb gr (RA : Sem (kT ka)) (RB : term -> D -> Sem (kT kb)) : Sem (kT (mkS ka kb)) :=
  fun p v p' v' =>
    RA (tFst gr p) (as_ ka (dfst (existT Sem (mkS ka kb) v)))
       (tFst gr p') (as_ ka (dfst (existT Sem (mkS ka kb) v'))) /\
    RB (tFst gr p) (dfst (existT Sem (mkS ka kb) v))
       (tSnd gr p) (as_ kb (dsnd (existT Sem (mkS ka kb) v)))
       (tSnd gr p') (as_ kb (dsnd (existT Sem (mkS ka kb) v'))).

Definition SigWR ka kb (RA : Sem (kT ka)) (RB : term -> D -> Sem (kT kb)) : Sem (kT (mkS ka kb)) :=
  fun p v p' v' =>
    exists g1 A1 B1 a b g1' A1' B1' a' b',
      rd p (tPairW g1 A1 B1 a b) /\ rd p' (tPairW g1' A1' B1' a' b') /\
      RA a (as_ ka (dfst (existT Sem (mkS ka kb) v))) a' (as_ ka (dfst (existT Sem (mkS ka kb) v'))) /\
      RB a (dfst (existT Sem (mkS ka kb) v))
        b (as_ kb (dsnd (existT Sem (mkS ka kb) v))) b' (as_ kb (dsnd (existT Sem (mkS ka kb) v'))).

Definition IdR ka (RA : Sem (kT ka)) x vx y vy : Sem (kT kN) :=
  fun e _ e' _ =>
    (exists A1 z, rd e (tRefl A1 z)) /\ (exists A1 z, rd e' (tRefl A1 z)) /\ RA x vx y vy.

Definition ListRel ka (RA : Sem (kT ka)) : Sem (kT (mkL ka)) :=
  fun l v l' v' => ListR RA l (existT Sem (mkL ka) v) l' (existT Sem (mkL ka) v').

Definition PallP ka (RA : Sem (kT ka)) (PB : term -> D -> Prop) : Prop :=
  forall a va, SE ka va va -> RA a va a va -> PB a (existT Sem ka va).

(** ** The interpretation

    [ev t σ ξ]: the information of [t] when its free variables stand for the terms [σ]
    with the information [ξ].  For a type, the information is the relation interpreting
    it. *)
Fixpoint ev (t : term) (σ : nat -> term) (ξ : nat -> D) {struct t} : D :=
  match t with
  | tRel n => ξ n
  | tSort _ => dty (kT kN) URel
  | tProd gr A B =>
      dty (mkA (esk A) (esk B)) (PiR (esk A) (esk B) gr (as_ (kT (esk A)) (ev A σ ξ))
        (fun a d => as_ (kT (esk B)) (ev B (a .: σ) (d .: ξ))))
  | tLambda gr A t =>
      let kb := projT1 (ev t (tRel 0 .: σ) (existT Sem (esk A) (dflt (esk A)) .: ξ)) in
      dlam (esk A) kb (fun a va => as_ kb (ev t (a .: σ) (existT Sem (esk A) va .: ξ)))
  | tApp gr f a => dapp (ev f σ ξ) a[σ] (ev a σ ξ)
  | tNat => dty kN NatRel
  | tZero => dN
  | tSucc _ => dN
  | tNatElim gp gq P hz hs n =>
      existT Sem (esk P) (selR (esk P)
        (NatIter (as_ (esk P) (ev hz σ ξ))
          (fun t1 w => as_ (esk P) (dapp (dapp (ev hs σ ξ) t1 dN)
             (tNatElim gp gq P[up_term_term σ] hz[σ] hs[σ] t1) (existT Sem (esk P) w)))
          n[σ]))
  | tEmpty => dty kN EmptyRel
  | tEmptyElim P _ => existT Sem (esk P) (dflt (esk P))
  | tSig gr A B =>
      dty (mkS (esk A) (esk B)) (SigR (esk A) (esk B) gr (as_ (kT (esk A)) (ev A σ ξ))
        (fun a d => as_ (kT (esk B)) (ev B (a .: σ) (d .: ξ))))
  | tPair _ A B a b => dpair (esk A) (esk B) (ev a σ ξ) (ev b σ ξ)
  | tFst _ p => dfst (ev p σ ξ)
  | tSnd _ p => dsnd (ev p σ ξ)
  | tId A x y =>
      dty kN (IdR (esk A) (as_ (kT (esk A)) (ev A σ ξ))
        x[σ] (as_ (esk A) (ev x σ ξ)) y[σ] (as_ (esk A) (ev y σ ξ)))
  | tRefl _ _ => dN
  | tIdElim _ _ _ hr _ _ => ev hr σ ξ
  | tSigW gr A B =>
      dty (mkS (esk A) (esk B)) (SigWR (esk A) (esk B) (as_ (kT (esk A)) (ev A σ ξ))
        (fun a d => as_ (kT (esk B)) (ev B (a .: σ) (d .: ξ))))
  | tPairW _ A B a b => dpair (esk A) (esk B) (ev a σ ξ) (ev b σ ξ)
  | tProdRec _ _ C t u =>
      existT Sem (esk C) (selR (esk C) (fun v => exists g1 A1 B1 a b,
        rd t[σ] (tPairW g1 A1 B1 a b) /\
        v = as_ (esk C) (ev u (b .: (a .: σ)) (dsnd (ev t σ ξ) .: (dfst (ev t σ ξ) .: ξ)))))
  | tList A => dty (mkL (esk A)) (ListRel (esk A) (as_ (kT (esk A)) (ev A σ ξ)))
  | tNil A => dnil (esk A)
  | tCons A hd tl => dcons (esk A) (ev hd σ ξ) (ev tl σ ξ)
  | tListElim gp gq gr A P hn hc l =>
      existT Sem (esk P) (selR (esk P)
        (ListIter (as_ (esk P) (ev hn σ ξ))
          (fun h dh tl dtl w => as_ (esk P) (dapp (dapp (dapp (ev hc σ ξ) h dh) tl dtl)
             (tListElim gp gq gr A[σ] P[up_term_term σ] hn[σ] hc[σ] tl) (existT Sem (esk P) w)))
          l[σ] (ev l σ ξ)))
  | tProp => dty kP PropRel
  | tPrf P => dty kN (PrfRel (as_ kP (ev P σ ξ)))
  | tPall A B =>
      existT Sem kP (PallP (esk A) (as_ (kT (esk A)) (ev A σ ξ))
        (fun a d => as_ kP (ev B (a .: σ) (d .: ξ))))
  | tPlam _ _ => dN
  | tPapp _ _ => dN
  | tPAbsurd A _ => existT Sem (esk A) (dflt (esk A))
  end.

(** ** Properness of the builders *)

Lemma SE_rel {a} (R R' : Sem (kT a)) t x x' u y y' :
  SE (kT a) R R' -> SE a x x' -> SE a y y' -> R t x u y -> R' t x' u y'.
Proof. intros H hx hy; apply H; assumption. Qed.

Lemma SE_rel_inv {a} (R R' : Sem (kT a)) t x x' u y y' :
  SE (kT a) R R' -> SE a x x' -> SE a y y' -> R' t x' u y' -> R t x u y.
Proof. intros H hx hy; apply H; assumption. Qed.

Definition FamSE ka kb (RA : Sem (kT ka)) (RB RB' : term -> D -> Sem (kT kb)) : Prop :=
  forall a d d' a' y, projT1 d = ka -> DE d d' -> SE ka y y -> RA a (as_ ka d) a' y -> SE (kT kb) (RB a d) (RB' a d').

Lemma dfst_mkS_sk ka kb v : projT1 (dfst (existT Sem (mkS ka kb) v)) = ka.
Proof. destruct ka, kb; reflexivity. Qed.

Lemma PiR_SE ka kb gr RA RA' RB RB' :
  SE (kT ka) RA RA' -> FamSE ka kb RA RB RB' ->
  SE (kT (mkA ka kb)) (PiR ka kb gr RA RB) (PiR ka kb gr RA' RB').
Proof.
  intros hA hB f g g2 f' g' g2' hg hg'; unfold PiR; split.
  - intros H a va a' va' hva hva' hA'.
    assert (hA0 : RA a va a' va') by (eapply SE_rel_inv; eauto).
    assert (hd : DE (existT Sem ka va) (existT Sem ka va)) by now apply DE_existT.
    specialize (H a va a' va' hva hva' hA0).
    unshelve eapply (SE_rel _ _ _ _ _ _ _ _ _ _ _ H).
    + eapply hB; [reflexivity|exact hd|exact hva'|rewrite as_self; exact hA0].
    + apply DE_as, dapp_DE; [now apply DE_existT|exact hd].
    + apply DE_as, dapp_DE; now apply DE_existT.
  - intros H a va a' va' hva hva' hA0.
    assert (hA' : RA' a va a' va') by (eapply SE_rel; eauto).
    assert (hd : DE (existT Sem ka va) (existT Sem ka va)) by now apply DE_existT.
    specialize (H a va a' va' hva hva' hA').
    unshelve eapply (SE_rel_inv _ _ _ _ _ _ _ _ _ _ _ H).
    + eapply hB; [reflexivity|exact hd|exact hva'|rewrite as_self; exact hA0].
    + apply DE_as, dapp_DE; [now apply DE_existT|exact hd].
    + apply DE_as, dapp_DE; now apply DE_existT.
Qed.

Lemma SigR_SE ka kb gr RA RA' RB RB' :
  SE (kT ka) RA RA' -> FamSE ka kb RA RB RB' ->
  SE (kT (mkS ka kb)) (SigR ka kb gr RA RB) (SigR ka kb gr RA' RB').
Proof.
  intros hA hB p v v2 p' v' v2' hv hv'; unfold SigR.
  set (d1 := dfst (existT Sem (mkS ka kb) v)); set (d1' := dfst (existT Sem (mkS ka kb) v')).
  set (e1 := dfst (existT Sem (mkS ka kb) v2)); set (e1' := dfst (existT Sem (mkS ka kb) v2')).
  set (d2 := dsnd (existT Sem (mkS ka kb) v)); set (d2' := dsnd (existT Sem (mkS ka kb) v')).
  set (e2 := dsnd (existT Sem (mkS ka kb) v2)); set (e2' := dsnd (existT Sem (mkS ka kb) v2')).
  assert (h1 : DE d1 e1) by (apply dfst_DE, DE_existT, hv).
  assert (h1' : DE d1' e1') by (apply dfst_DE, DE_existT, hv').
  assert (h2 : DE d2 e2) by (apply dsnd_DE, DE_existT, hv).
  assert (h2' : DE d2' e2') by (apply dsnd_DE, DE_existT, hv').
  pose proof (DE_as ka _ _ h1) as s1; pose proof (DE_as ka _ _ h1') as s1'.
  pose proof (DE_as kb _ _ h2) as s2; pose proof (DE_as kb _ _ h2') as s2'.
  split; intros [H1 H2].
  - pose proof (SE_rel _ _ _ _ _ _ _ _ hA s1 s1' H1) as H1'.
    split; [exact H1'|].
    exact (SE_rel _ _ _ _ _ _ _ _ (hB _ _ _ _ _ (dfst_mkS_sk ka kb v) h1 (SE_l _ _ _ s1') H1) s2 s2' H2).
  - pose proof (SE_rel_inv _ _ _ _ _ _ _ _ hA s1 s1' H1) as H1'.
    split; [exact H1'|].
    exact (SE_rel_inv _ _ _ _ _ _ _ _ (hB _ _ _ _ _ (dfst_mkS_sk ka kb v) h1 (SE_l _ _ _ s1') H1') s2 s2' H2).
Qed.

Lemma SigWR_SE ka kb RA RA' RB RB' :
  SE (kT ka) RA RA' -> FamSE ka kb RA RB RB' ->
  SE (kT (mkS ka kb)) (SigWR ka kb RA RB) (SigWR ka kb RA' RB').
Proof.
  intros hA hB p v v2 p' v' v2' hv hv'; unfold SigWR.
  set (d1 := dfst (existT Sem (mkS ka kb) v)); set (d1' := dfst (existT Sem (mkS ka kb) v')).
  set (e1 := dfst (existT Sem (mkS ka kb) v2)); set (e1' := dfst (existT Sem (mkS ka kb) v2')).
  set (d2 := dsnd (existT Sem (mkS ka kb) v)); set (d2' := dsnd (existT Sem (mkS ka kb) v')).
  set (e2 := dsnd (existT Sem (mkS ka kb) v2)); set (e2' := dsnd (existT Sem (mkS ka kb) v2')).
  assert (h1 : DE d1 e1) by (apply dfst_DE, DE_existT, hv).
  assert (h1' : DE d1' e1') by (apply dfst_DE, DE_existT, hv').
  assert (h2 : DE d2 e2) by (apply dsnd_DE, DE_existT, hv).
  assert (h2' : DE d2' e2') by (apply dsnd_DE, DE_existT, hv').
  pose proof (DE_as ka _ _ h1) as s1; pose proof (DE_as ka _ _ h1') as s1'.
  pose proof (DE_as kb _ _ h2) as s2; pose proof (DE_as kb _ _ h2') as s2'.
  split; intros (g1&A1&B1&a&b&g1'&A1'&B1'&a'&b'&r&r'&H1&H2);
    exists g1, A1, B1, a, b, g1', A1', B1', a', b'; (split; [exact r|split; [exact r'|]]).
  - pose proof (SE_rel _ _ _ _ _ _ _ _ hA s1 s1' H1) as H1'.
    split; [exact H1'|].
    exact (SE_rel _ _ _ _ _ _ _ _ (hB _ _ _ _ _ (dfst_mkS_sk ka kb v) h1 (SE_l _ _ _ s1') H1) s2 s2' H2).
  - pose proof (SE_rel_inv _ _ _ _ _ _ _ _ hA s1 s1' H1) as H1'.
    split; [exact H1'|].
    exact (SE_rel_inv _ _ _ _ _ _ _ _ (hB _ _ _ _ _ (dfst_mkS_sk ka kb v) h1 (SE_l _ _ _ s1') H1') s2 s2' H2).
Qed.

Lemma IdR_SE ka RA RA' x vx vx' y vy vy' :
  SE (kT ka) RA RA' -> SE ka vx vx' -> SE ka vy vy' ->
  SE (kT kN) (IdR ka RA x vx y vy) (IdR ka RA' x vx' y vy').
Proof.
  intros hA hx hy e i1 i2 e' j1 j2 k1 k2; unfold IdR; split; intros (?&?&H).
  - do 2 (split; [assumption|]); eapply SE_rel; eauto.
  - do 2 (split; [assumption|]); eapply SE_rel_inv; eauto.
Qed.

Lemma ListR_SE ka RA RA' l d d2 l' d' d2' :
  SE (kT ka) RA RA' -> DE d d2 -> DE d' d2' -> ListR RA l d l' d' -> ListR RA' l d2 l' d2'.
Proof.
  intros hA hd hd' H; induction H in d2, d2', hd, hd' |- *.
  - eapply lr_nil; eassumption.
  - eapply lr_cons; try eassumption.
    + eapply SE_rel; [exact hA| | |eassumption]; apply DE_as, delem_DE; assumption.
    + apply IHListR; now apply dtail_DE.
Qed.

Lemma ListRel_SE ka RA RA' :
  SE (kT ka) RA RA' -> SE (kT (mkL ka)) (ListRel ka RA) (ListRel ka RA').
Proof.
  intros hA l v v2 l' v' v2' hv hv'; unfold ListRel; split; intros H.
  - refine (ListR_SE _ _ _ _ _ _ _ _ _ hA _ _ H); now apply DE_existT.
  - refine (ListR_SE _ _ _ _ _ _ _ _ _ _ _ _ H).
    + exact (SE_sym _ _ _ hA).
    + now apply DE_existT, SE_sym.
    + now apply DE_existT, SE_sym.
Qed.

Lemma PallP_iff ka RA RA' PB PB' :
  SE (kT ka) RA RA' ->
  (forall a d d' a' y, projT1 d = ka -> DE d d' -> SE ka y y -> RA a (as_ ka d) a' y -> (PB a d <-> PB' a d')) ->
  (PallP ka RA PB <-> PallP ka RA' PB').
Proof.
  intros hA hB; unfold PallP; split; intros H a va hva hA0.
  - assert (hA1 : RA a va a va) by (eapply SE_rel_inv; eauto).
    eapply (hB _ (existT Sem ka va)); [reflexivity|now apply DE_existT|exact hva|rewrite as_self; exact hA1|now apply H].
  - assert (hA1 : RA' a va a va) by (eapply SE_rel; eauto).
    eapply (hB _ (existT Sem ka va)); [reflexivity|now apply DE_existT|exact hva|rewrite as_self; exact hA0|now apply H].
Qed.

Lemma NatRel_SE : SE (kT kN) NatRel NatRel.
Proof. intros; cbn; easy. Qed.

Lemma EmptyRel_SE : SE (kT kN) EmptyRel EmptyRel.
Proof. intros; cbn; easy. Qed.

Lemma PrfRel_SE C C' : (C <-> C') -> SE (kT kN) (PrfRel C) (PrfRel C').
Proof. intros H; cbn; intros; unfold PrfRel; exact H. Qed.

Lemma PropRel_SE : SE (kT kP) PropRel PropRel.
Proof.
  cbn; intros t x x' u y y' hx hy; unfold PropRel, Stable; split; intros (h1&h2&h3).
  - split; [intros nn; apply hx, h1; intros n; apply nn; intros c; apply n, hx, c|].
    split; [intros nn; apply hy, h2; intros n; apply nn; intros c; apply n, hy, c|].
    split; intros c; [apply hy, h3, hx, c|apply hx, h3, hy, c].
  - split; [intros nn; apply hx, h1; intros n; apply nn; intros c; apply n, hx, c|].
    split; [intros nn; apply hy, h2; intros n; apply nn; intros c; apply n, hy, c|].
    split; intros c; [apply hy, h3, hx, c|apply hx, h3, hy, c].
Qed.

Lemma PERok_SE k (R R' : Sem (kT k)) : SE (kT k) R R' -> @PERok k R -> @PERok k R'.
Proof.
  intros H (h0&h1&h2&h3).
  assert (H' : SE (kT k) R' R) by now apply SE_sym.
  assert (HR' : SE (kT k) R' R') by (eapply SE_trans; [exact H'|exact H]).
  split; [exact HR'|split; [|split]].
  - intros t x u y hx hy r; eapply SE_rel; [exact H|exact hy|exact hx|].
    apply h1; [exact hx|exact hy|]; eapply SE_rel; [exact H'|exact hx|exact hy|exact r].
  - intros t x u y v z hx hy hz r r'; eapply SE_rel; [exact H|exact hx|exact hz|].
    eapply h2; [exact hx|exact hy|exact hz| |];
      (eapply SE_rel; [exact H'| | |]); eassumption.
  - intros t t' x u y hx hy o r; eapply SE_rel; [exact H|exact hx|exact hy|].
    eapply h3; [exact hx|exact hy|exact o|]; eapply SE_rel; [exact H'|exact hx|exact hy|exact r].
Qed.

(** ** Skeletons under renaming and substitution *)

Lemma esk_ren t (ρ : nat -> nat) : esk (ren_term ρ t) = esk t.
Proof.
  induction t in ρ |- *; cbn; try reflexivity.
  all: now rewrite ?IHt1, ?IHt2, ?IHt.
Qed.

Definition sk_free (τ : nat -> term) : Prop := forall x, esk (τ x) = kN.

Lemma sk_free_up τ : sk_free τ -> sk_free (up_term_term τ).
Proof.
  intros H [|x]; cbn; [reflexivity|].
  unfold funcomp; rewrite esk_ren; apply H.
Qed.

Lemma esk_subst t τ : sk_free τ -> esk (subst_term τ t) = esk t.
Proof.
  induction t in τ |- *; intros H; cbn; try reflexivity.
  1: apply H.
  all: rewrite ?IHt1, ?IHt2, ?IHt; try reflexivity; try assumption; now apply sk_free_up.
Qed.

Lemma sk_free_scons t τ : esk t = kN -> sk_free τ -> sk_free (t .: τ).
Proof. intros h H [|x]; cbn; [exact h|apply H]. Qed.

Lemma sk_free_ids : sk_free tRel.
Proof. intros x; reflexivity. Qed.

(** ** The interpretation under renaming *)

Lemma ren_subst_ext t (ρ : nat -> nat) σ σ' : (forall x, σ (ρ x) = σ' x) -> (ren_term ρ t)[σ] = t[σ'].
Proof. intros H; asimpl; apply ext_term; intros x; apply H. Qed.

Lemma ren_up_ext ρ σ σ' : (forall x, σ (ρ x) = σ' x) ->
  forall x, (up_term_term σ) (upRen_term_term ρ x) = up_term_term σ' x.
Proof. intros H [|x]; cbn; [reflexivity|unfold funcomp; now rewrite H]. Qed.

Lemma ren_scons_ext (ρ : nat -> nat) (σ σ' : nat -> term) (a : term) : (forall x, σ (ρ x) = σ' x) ->
  forall x, (a .: σ) (upRen_term_term ρ x) = (a .: σ') x.
Proof. intros H [|x]; cbn; [reflexivity|apply H]. Qed.

Lemma ren_sconsD_ext (ρ : nat -> nat) (ξ ξ' : nat -> D) d d' : (forall x, DE (ξ (ρ x)) (ξ' x)) -> DE d d' ->
  forall x, DE ((d .: ξ) (upRen_term_term ρ x)) ((d' .: ξ') x).
Proof. intros H h [|x]; cbn; [exact h|apply H]. Qed.

Lemma NatIter_corr k z z' st st' t :
  SE k z z' -> (forall t1 w w', SE k w w' -> SE k (st t1 w) (st' t1 w')) ->
  Corr k (NatIter z st t) (NatIter z' st' t).
Proof.
  intros hz hst; split.
  - intros v H; induction H as [t r|t t1 w r H [IH1 [w' [IH2 IH3]]]].
    + split; [now apply SE_l in hz|exists z'; split; [now constructor|exact hz]].
    + split; [eapply SE_l; now apply hst|].
      exists (st' t1 w'); split; [econstructor; eassumption|now apply hst].
  - intros v H; induction H as [t r|t t1 w r H [IH1 [w' [IH2 IH3]]]].
    + split; [now apply SE_r in hz|exists z; split; [now constructor|exact hz]].
    + split; [eapply SE_r; apply hst; exact IH3|].
      exists (st t1 w'); split; [econstructor; eassumption|apply hst; exact IH3].
Qed.

Lemma ListIter_corr k (z z' : Sem k) st st' l d d' :
  SE k z z' -> DE d d' ->
  (forall h e e' tl f f' w w', DE e e' -> DE f f' -> SE k w w' ->
     SE k (st h e tl f w) (st' h e' tl f' w')) ->
  Corr k (ListIter z st l d) (ListIter z' st' l d').
Proof.
  intros hz hd hst; split.
  - intros v H; induction H as [l d A1 r|l d A1 h tl w r H IH] in d', hd |- *.
    + split; [now apply SE_l in hz|exists z'; split; [now econstructor|exact hz]].
    + destruct (IH (dtail d') (dtail_DE _ _ hd)) as [IH1 [w' [IH2 IH3]]].
      split; [eapply SE_l; apply hst; [apply delem_DE, hd|apply dtail_DE, hd|exact IH3]|].
      exists (st' h (delem d' 0) tl (dtail d') w'); split; [econstructor; eassumption|].
      apply hst; [apply delem_DE, hd|apply dtail_DE, hd|exact IH3].
  - intros v H; induction H as [l d' A1 r|l d' A1 h tl w r H IH] in d, hd |- *.
    + split; [now apply SE_r in hz|exists z; split; [now econstructor|exact hz]].
    + destruct (IH (dtail d) (dtail_DE _ _ hd)) as [IH1 [w' [IH2 IH3]]].
      split; [eapply SE_r; apply hst; [apply delem_DE, hd|apply dtail_DE, hd|exact IH3]|].
      exists (st h (delem d 0) tl (dtail d) w'); split; [econstructor; eassumption|].
      apply hst; [apply delem_DE, hd|apply dtail_DE, hd|exact IH3].
Qed.

Lemma PR_corr k tt (F F' : term -> term -> Sem k) :
  (forall a b, SE k (F a b) (F' a b)) ->
  Corr k (fun v => exists g1 A1 B1 a b, rd tt (tPairW g1 A1 B1 a b) /\ v = F a b)
         (fun v => exists g1 A1 B1 a b, rd tt (tPairW g1 A1 B1 a b) /\ v = F' a b).
Proof.
  intros h; split.
  - intros v (g1&A1&B1&a&b&r&->).
    split; [eapply SE_l; now apply h|].
    exists (F' a b); split; [now exists g1, A1, B1, a, b|now apply h].
  - intros v (g1&A1&B1&a&b&r&->).
    split; [eapply SE_r; now apply h|].
    exists (F a b); split; [now exists g1, A1, B1, a, b|now apply h].
Qed.

Lemma dlam_DE2 ka kb kb' (g g' : term -> Sem ka -> D) : kb = kb' ->
  (forall a x x', SE ka x x' -> DE (g a x) (g' a x')) ->
  DE (dlam ka kb (fun a x => as_ kb (g a x))) (dlam ka kb' (fun a x => as_ kb' (g' a x))).
Proof.
  intros <- H; apply dlam_DE; intros a x x' hx; apply DE_as, H, hx.
Qed.

Lemma URel_SE : SE (kT (kT kN)) URel URel.
Proof.
  intros t x x' u y y' hx hy; unfold URel; split; intros (h1&h2&h3).
  - split; [eapply PERok_SE; [exact hx|exact h1]|].
    split; [eapply PERok_SE; [exact hy|exact h2]|].
    eapply SE_trans; [apply SE_sym; exact hx|]; eapply SE_trans; [exact h3|exact hy].
  - split; [eapply PERok_SE; [apply SE_sym; exact hx|exact h1]|].
    split; [eapply PERok_SE; [apply SE_sym; exact hy|exact h2]|].
    eapply SE_trans; [exact hx|]; eapply SE_trans; [exact h3|apply SE_sym; exact hy].
Qed.

Ltac ind_term t :=
  induction t as [n|s|g A IHA B IHB|g A IHA t IHt|g f IHf a IHa| | |n IHn
    |gp gq P IHP hz IHhz hs IHhs n IHn| |P IHP e IHe|g A IHA B IHB|g A IHA B IHB a IHa b IHb
    |g p IHp|g p IHp|A IHA x IHx y IHy|A IHA x IHx|A IHA x IHx P IHP hr IHhr y IHy e IHe
    |g A IHA B IHB|g A IHA B IHB a IHa b IHb|r g C IHC t IHt u IHu|A IHA|A IHA
    |A IHA hd IHhd tl IHtl|gp gq gr A IHA P IHP hn IHhn hc IHhc l IHl| |P IHP|A IHA B IHB
    |A IHA t IHt|f IHf a IHa|A IHA e IHe].

Lemma ev_ren_gen t : forall (ρ : nat -> nat) σ ξ σ' ξ',
  (forall x, σ (ρ x) = σ' x) -> (forall x, DE (ξ (ρ x)) (ξ' x)) ->
  DE (ev (ren_term ρ t) σ ξ) (ev t σ' ξ').
Proof.
  ind_term t; intros ρ σ ξ σ' ξ' Hσ Hξ; cbn [ren_term ev]; rewrite ?esk_ren.
  all: try (apply dN_DE).
  - apply Hξ.
  - apply DE_existT, URel_SE.
  - apply DE_existT, PiR_SE; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply DE_as, IHB; [now apply ren_scons_ext|now apply ren_sconsD_ext].
  - apply dlam_DE2.
    + apply IHt; [now apply ren_scons_ext|apply ren_sconsD_ext; [assumption|apply DE_existT, dflt_SE]].
    + intros a' x x' hx; apply IHt;
        [now apply ren_scons_ext|apply ren_sconsD_ext; [assumption|now apply DE_existT]].
  - rewrite (ren_subst_ext a ρ σ σ' Hσ); apply dapp_DE; [apply IHf|apply IHa]; assumption.
  - apply DE_existT, NatRel_SE.
  - rewrite (ren_subst_ext n ρ σ σ' Hσ), (ren_subst_ext hz ρ σ σ' Hσ), (ren_subst_ext hs ρ σ σ' Hσ),
      (ren_subst_ext P _ _ _ (ren_up_ext _ _ _ Hσ)).
    apply DE_existT, selR_corr, NatIter_corr; [apply DE_as, IHhz; assumption|].
    intros t1 w w' hw; apply DE_as, dapp_DE; [apply dapp_DE; [now apply IHhs|apply dN_DE]|].
    now apply DE_existT.
  - apply DE_existT, EmptyRel_SE.
  - apply DE_existT, dflt_SE.
  - apply DE_existT, SigR_SE; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply DE_as, IHB; [now apply ren_scons_ext|now apply ren_sconsD_ext].
  - apply dpair_DE; [apply IHa|apply IHb]; assumption.
  - apply dfst_DE, IHp; assumption.
  - apply dsnd_DE, IHp; assumption.
  - rewrite (ren_subst_ext x ρ σ σ' Hσ), (ren_subst_ext y ρ σ σ' Hσ).
    apply DE_existT, IdR_SE; apply DE_as; [apply IHA|apply IHx|apply IHy]; assumption.
  - apply IHhr; assumption.
  - apply DE_existT, SigWR_SE; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply DE_as, IHB; [now apply ren_scons_ext|now apply ren_sconsD_ext].
  - apply dpair_DE; [apply IHa|apply IHb]; assumption.
  - rewrite (ren_subst_ext t ρ σ σ' Hσ).
    apply DE_existT, selR_corr, PR_corr; intros a b.
    apply DE_as, IHu.
    + intros [|[|x]]; cbn; [reflexivity|reflexivity|apply Hσ].
    + intros [|[|x]]; cbn; [apply dsnd_DE, IHt; assumption|apply dfst_DE, IHt; assumption|apply Hξ].
  - apply DE_existT, ListRel_SE, DE_as, IHA; assumption.
  - apply dnil_DE.
  - apply dcons_DE; [apply IHhd|apply IHtl]; assumption.
  - rewrite (ren_subst_ext l ρ σ σ' Hσ), (ren_subst_ext hn ρ σ σ' Hσ), (ren_subst_ext hc ρ σ σ' Hσ),
      (ren_subst_ext A ρ σ σ' Hσ), (ren_subst_ext P _ _ _ (ren_up_ext _ _ _ Hσ)).
    apply DE_existT, selR_corr, ListIter_corr; [apply DE_as, IHhn; assumption|apply IHl; assumption|].
    intros h e e' tl f f' w w' he hf hw; apply DE_as, dapp_DE;
      [apply dapp_DE; [apply dapp_DE; [now apply IHhc|exact he]|exact hf]|now apply DE_existT].
  - apply DE_existT, PropRel_SE.
  - apply DE_existT, PrfRel_SE, (DE_as kP), IHP; assumption.
  - apply DE_existT; cbn [SE]; apply PallP_iff; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply (DE_as kP), IHB; [now apply ren_scons_ext|now apply ren_sconsD_ext].
  - apply DE_existT, dflt_SE.
Qed.

Corollary ev_ext t σ ξ σ' ξ' :
  (forall x, σ x = σ' x) -> (forall x, DE (ξ x) (ξ' x)) -> DE (ev t σ ξ) (ev t σ' ξ').
Proof.
  intros H H'; pose proof (ev_ren_gen t id σ ξ σ' ξ' H H') as h.
  now rewrite rinstId'_term in h.
Qed.

Corollary ev_proper t σ ξ : (forall x, DE (ξ x) (ξ x)) -> DE (ev t σ ξ) (ev t σ ξ).
Proof. intros H; now apply ev_ext. Qed.

Corollary ev_ren t (ρ : nat -> nat) σ ξ : (forall x, DE (ξ x) (ξ x)) ->
  DE (ev (ren_term ρ t) σ ξ) (ev t (ρ >> σ) (ρ >> ξ)).
Proof. intros H; apply ev_ren_gen; [reflexivity|intros x; apply H]. Qed.

(** ** The interpretation under substitution *)

Lemma subst_subst_ext t τ σ σ' : (forall x, (τ x)[σ] = σ' x) -> (subst_term τ t)[σ] = t[σ'].
Proof. intros H; asimpl; apply ext_term; intros x; unfold funcomp; apply H. Qed.

Lemma subst_up_ext τ σ σ' : (forall x, (τ x)[σ] = σ' x) ->
  forall x, (up_term_term τ x)[up_term_term σ] = up_term_term σ' x.
Proof. intros H [|x]; cbn; [reflexivity|unfold funcomp; rewrite <- H; now asimpl]. Qed.

Lemma subst_scons_ext τ σ σ' a : (forall x, (τ x)[σ] = σ' x) ->
  forall x, (up_term_term τ x)[a .: σ] = (a .: σ') x.
Proof.
  intros H [|x]; cbn; [reflexivity|unfold funcomp; rewrite <- H].
  apply ren_subst_ext; intros y; reflexivity.
Qed.

Lemma subst_sconsD_ext τ σ ξ ξ' a d d' : (forall x, DE (ξ x) (ξ x)) ->
  (forall x, DE (ev (τ x) σ ξ) (ξ' x)) -> DE d d' ->
  forall x, DE (ev (up_term_term τ x) (a .: σ) (d .: ξ)) ((d' .: ξ') x).
Proof.
  intros Hp H h [|x]; cbn; [exact h|unfold funcomp].
  eapply DE_trans; [|apply H].
  apply ev_ren_gen; [reflexivity|intros y; apply Hp].
Qed.

Lemma prop_scons (ξ : nat -> D) d : (forall x, DE (ξ x) (ξ x)) -> DE d d -> forall x, DE ((d .: ξ) x) ((d .: ξ) x).
Proof. intros H h [|x]; cbn; [exact h|apply H]. Qed.

Lemma ev_subst_gen t : forall τ σ ξ σ' ξ', sk_free τ -> (forall x, DE (ξ x) (ξ x)) ->
  (forall x, (τ x)[σ] = σ' x) -> (forall x, DE (ev (τ x) σ ξ) (ξ' x)) ->
  DE (ev (subst_term τ t) σ ξ) (ev t σ' ξ').
Proof.
  ind_term t; intros τ σ ξ σ' ξ' Hτ Hp Hσ Hξ; cbn [subst_term ev];
    rewrite ?esk_subst by (repeat apply sk_free_up; exact Hτ).
  all: try (apply dN_DE).
  - apply Hξ.
  - apply DE_existT, URel_SE.
  - apply DE_existT, PiR_SE; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply DE_as, IHB;
      [now apply sk_free_up|apply prop_scons; [assumption|eapply DE_l; exact hd]
      |now apply subst_scons_ext|now apply subst_sconsD_ext].
  - apply dlam_DE2.
    + apply IHt; [now apply sk_free_up|apply prop_scons; [assumption|apply DE_existT, dflt_SE]
      |now apply subst_scons_ext|apply subst_sconsD_ext; [assumption|assumption|apply DE_existT, dflt_SE]].
    + intros a' x x' hx; apply IHt;
        [now apply sk_free_up|apply prop_scons; [assumption|apply DE_existT; eapply SE_l; exact hx]
        |now apply subst_scons_ext|apply subst_sconsD_ext; [assumption|assumption|now apply DE_existT]].
  - rewrite (subst_subst_ext a τ σ σ' Hσ); apply dapp_DE; [apply IHf|apply IHa]; assumption.
  - apply DE_existT, NatRel_SE.
  - rewrite (subst_subst_ext n τ σ σ' Hσ), (subst_subst_ext hz τ σ σ' Hσ), (subst_subst_ext hs τ σ σ' Hσ),
      (subst_subst_ext P _ _ _ (subst_up_ext _ _ _ Hσ)).
    apply DE_existT, selR_corr, NatIter_corr; [apply DE_as, IHhz; assumption|].
    intros t1 w w' hw; apply DE_as, dapp_DE; [apply dapp_DE; [now apply IHhs|apply dN_DE]|].
    now apply DE_existT.
  - apply DE_existT, EmptyRel_SE.
  - apply DE_existT, dflt_SE.
  - apply DE_existT, SigR_SE; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply DE_as, IHB;
      [now apply sk_free_up|apply prop_scons; [assumption|eapply DE_l; exact hd]
      |now apply subst_scons_ext|now apply subst_sconsD_ext].
  - apply dpair_DE; [apply IHa|apply IHb]; assumption.
  - apply dfst_DE, IHp; assumption.
  - apply dsnd_DE, IHp; assumption.
  - rewrite (subst_subst_ext x τ σ σ' Hσ), (subst_subst_ext y τ σ σ' Hσ).
    apply DE_existT, IdR_SE; apply DE_as; [apply IHA|apply IHx|apply IHy]; assumption.
  - apply IHhr; assumption.
  - apply DE_existT, SigWR_SE; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply DE_as, IHB;
      [now apply sk_free_up|apply prop_scons; [assumption|eapply DE_l; exact hd]
      |now apply subst_scons_ext|now apply subst_sconsD_ext].
  - apply dpair_DE; [apply IHa|apply IHb]; assumption.
  - rewrite (subst_subst_ext t τ σ σ' Hσ).
    assert (ht : DE (ev (subst_term τ t) σ ξ) (ev t σ' ξ')) by (apply IHt; assumption).
    apply DE_existT, selR_corr, PR_corr; intros a b.
    apply DE_as, IHu.
    + now do 2 apply sk_free_up.
    + apply prop_scons; [apply prop_scons; [assumption|]|]; eapply DE_l;
        [apply dfst_DE, ht|apply dsnd_DE, ht].
    + apply subst_scons_ext, subst_scons_ext, Hσ.
    + apply subst_sconsD_ext; [apply prop_scons; [assumption|eapply DE_l, dfst_DE, ht]| |apply dsnd_DE, ht].
      apply subst_sconsD_ext; [assumption|assumption|apply dfst_DE, ht].
  - apply DE_existT, ListRel_SE, DE_as, IHA; assumption.
  - apply dnil_DE.
  - apply dcons_DE; [apply IHhd|apply IHtl]; assumption.
  - rewrite (subst_subst_ext l τ σ σ' Hσ), (subst_subst_ext hn τ σ σ' Hσ), (subst_subst_ext hc τ σ σ' Hσ),
      (subst_subst_ext A τ σ σ' Hσ), (subst_subst_ext P _ _ _ (subst_up_ext _ _ _ Hσ)).
    apply DE_existT, selR_corr, ListIter_corr; [apply DE_as, IHhn; assumption|apply IHl; assumption|].
    intros h e e' tl f f' w w' he hf hw; apply DE_as, dapp_DE;
      [apply dapp_DE; [apply dapp_DE; [now apply IHhc|exact he]|exact hf]|now apply DE_existT].
  - apply DE_existT, PropRel_SE.
  - apply DE_existT, PrfRel_SE, (DE_as kP), IHP; assumption.
  - apply DE_existT; cbn [SE]; apply PallP_iff; [apply DE_as, IHA; assumption|].
    intros a' d d' a'' y _ hd _ _; apply (DE_as kP), IHB;
      [now apply sk_free_up|apply prop_scons; [assumption|eapply DE_l; exact hd]
      |now apply subst_scons_ext|now apply subst_sconsD_ext].
  - apply DE_existT, dflt_SE.
Qed.

Corollary ev_subst t τ σ ξ : sk_free τ -> (forall x, DE (ξ x) (ξ x)) ->
  DE (ev (subst_term τ t) σ ξ) (ev t (fun x => (τ x)[σ]) (fun x => ev (τ x) σ ξ)).
Proof.
  intros Hτ Hp; apply ev_subst_gen; try assumption; [reflexivity|].
  intros x; apply ev_proper, Hp.
Qed.
