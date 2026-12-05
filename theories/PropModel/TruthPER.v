(** * Stage J7: the truth model, part 2: the type formers give good interpretations

    Every type former turns good interpretations (proper partial equivalence relations
    closed under weak-head expansion, [PERok]) into a good interpretation.  For the
    dependent formers the family must be good on related arguments and send related
    arguments to equal relations ([FamOK]). *)
From LogRel Require Import Utils Syntax.All.
From LogRel.PropModel Require Import TruthModel.

(** ** Reduction facts *)

Lemma rd_refl t : rd t t.
Proof. constructor; constructor. Qed.

Lemma rd_step t t' u : OneRedAlg t' t -> rd t u -> rd t' u.
Proof. intros h [r]; constructor; econstructor; eassumption. Qed.

Lemma rd_trans t u v : rd t u -> rd u v -> rd t v.
Proof. intros [r] [r']; constructor; etransitivity; eassumption. Qed.

Lemma rd_whnf_det t u u' : whnf u -> whnf u' -> rd t u -> rd t u' -> u = u'.
Proof. intros h h' [r] [r']; eapply whred_det; eassumption. Qed.

Lemma rd_zero_succ t n : rd t tZero -> rd t (tSucc n) -> False.
Proof.
  intros h h'; assert (e : tZero = tSucc n) by (eapply rd_whnf_det; [constructor|constructor|exact h|exact h']).
  discriminate.
Qed.

Lemma rd_succ_inj t n m : rd t (tSucc n) -> rd t (tSucc m) -> n = m.
Proof.
  intros h h'; assert (e : tSucc n = tSucc m) by (eapply rd_whnf_det; [constructor|constructor|exact h|exact h']).
  now injection e.
Qed.

Lemma rd_nil_cons t A1 A2 h tl : rd t (tNil A1) -> rd t (tCons A2 h tl) -> False.
Proof.
  intros r r'; assert (e : tNil A1 = tCons A2 h tl) by (eapply rd_whnf_det; [constructor|constructor|exact r|exact r']).
  discriminate.
Qed.

Lemma rd_cons_inj t A1 h tl A2 h' tl' : rd t (tCons A1 h tl) -> rd t (tCons A2 h' tl') -> h = h' /\ tl = tl'.
Proof.
  intros r r'; assert (e : tCons A1 h tl = tCons A2 h' tl') by (eapply rd_whnf_det; [constructor|constructor|exact r|exact r']).
  now injection e.
Qed.

Lemma rd_pairW_inj t g A B a b g' A' B' a' b' :
  rd t (tPairW g A B a b) -> rd t (tPairW g' A' B' a' b') -> a = a' /\ b = b'.
Proof.
  intros r r'; assert (e : tPairW g A B a b = tPairW g' A' B' a' b')
    by (eapply rd_whnf_det; [constructor|constructor|exact r|exact r']).
  now injection e.
Qed.

(** ** Using a good interpretation *)

Section PERlemmas.
  Context {k : sk} (R : Sem (kT k)) (HR : PERok R).

  Lemma per_se : SE (kT k) R R.
  Proof. apply HR. Qed.

  Lemma per_sym t x u y : SE k x x -> SE k y y -> R t x u y -> R u y t x.
  Proof. apply HR. Qed.

  Lemma per_trans t x u y v z : SE k x x -> SE k y y -> SE k z z -> R t x u y -> R u y v z -> R t x v z.
  Proof. apply HR. Qed.

  Lemma per_red t t' x u y : SE k x x -> SE k y y -> OneRedAlg t' t -> R t x u y -> R t' x u y.
  Proof. apply HR. Qed.

  Lemma per_rd_l t t' x u y : SE k x x -> SE k y y -> rd t' t -> R t x u y -> R t' x u y.
  Proof.
    intros hx hy [r]; induction r as [|t0 t1 u0 o r IH]; intros H; [exact H|].
    eapply per_red; [exact hx|exact hy|exact o|now apply IH].
  Qed.

  Lemma per_rd_r t x u u' y : SE k x x -> SE k y y -> rd u' u -> R t x u y -> R t x u' y.
  Proof.
    intros hx hy r H; apply per_sym; [exact hy|exact hx|].
    eapply per_rd_l; [exact hy|exact hx|exact r|]; apply per_sym; assumption.
  Qed.

  Lemma per_l t x u y : SE k x x -> SE k y y -> R t x u y -> R t x t x.
  Proof.
    intros hx hy H; eapply per_trans; [exact hx|exact hy|exact hx|exact H|].
    apply per_sym; assumption.
  Qed.

  Lemma per_r t x u y : SE k x x -> SE k y y -> R t x u y -> R u y u y.
  Proof.
    intros hx hy H; eapply per_trans; [exact hy|exact hx|exact hy| |exact H].
    apply per_sym; assumption.
  Qed.

  Lemma per_SE R' : SE (kT k) R R' -> PERok R'.
  Proof. intros H; eapply PERok_SE; [exact H|exact HR]. Qed.
End PERlemmas.

(** ** Information of components *)

Lemma dfst_sk ka kb (v : Sem (mkS ka kb)) : projT1 (dfst (existT Sem (mkS ka kb) v)) = ka.
Proof. destruct ka, kb; reflexivity. Qed.

Lemma dsnd_sk ka kb (v : Sem (mkS ka kb)) : projT1 (dsnd (existT Sem (mkS ka kb) v)) = kb.
Proof. destruct ka, kb; reflexivity. Qed.

Lemma dapp_sk ka kb (g : Sem (mkA ka kb)) t x : projT1 (dapp (existT Sem (mkA ka kb) g) t x) = kb.
Proof. destruct kb; reflexivity. Qed.

Lemma D_eta k (d : D) : projT1 d = k -> d = existT Sem k (as_ k d).
Proof. destruct d as [k' v]; cbn; intros <-; now rewrite as_self. Qed.

Lemma DE_eta k (d : D) : projT1 d = k -> DE d d -> DE d (existT Sem k (as_ k d)).
Proof. intros e h; now rewrite <- (D_eta k d e). Qed.

Lemma SE_as_self k d : DE d d -> SE k (as_ k d) (as_ k d).
Proof. apply DE_as. Qed.

Lemma DE_existT_inv k v : DE (existT Sem k v) (existT Sem k v) -> SE k v v.
Proof. apply DE_inv. Qed.

(** ** Families *)

Definition FamOK ka kb (RA : Sem (kT ka)) (RB : term -> D -> Sem (kT kb)) : Prop :=
  (forall a d d', DE d d' -> SE (kT kb) (RB a d) (RB a d')) /\
  (forall a d a' d', DE d d -> DE d' d' -> projT1 d = ka -> projT1 d' = ka ->
     RA a (as_ ka d) a' (as_ ka d') -> PERok (RB a d) /\ SE (kT kb) (RB a d) (RB a' d')).

Lemma FamOK_SE ka kb RA RB : FamOK ka kb RA RB -> FamSE ka kb RA RB RB.
Proof. intros [H _] a d d' a' y _ hd _ _; now apply H. Qed.

Lemma FamOK_ex ka kb RA RB a va a' va' : FamOK ka kb RA RB ->
  SE ka va va -> SE ka va' va' -> RA a va a' va' ->
  PERok (RB a (existT Sem ka va)) /\ SE (kT kb) (RB a (existT Sem ka va)) (RB a' (existT Sem ka va')).
Proof.
  intros [_ H] h h' r; apply H; [now apply DE_existT|now apply DE_existT|reflexivity|reflexivity|].
  now rewrite !as_self.
Qed.

Lemma FamOK_D ka kb RA RB a d a' d' : FamOK ka kb RA RB ->
  DE d d -> DE d' d' -> projT1 d = ka -> projT1 d' = ka -> RA a (as_ ka d) a' (as_ ka d') ->
  PERok (RB a d) /\ SE (kT kb) (RB a d) (RB a' d').
Proof. intros [_ H]; apply H. Qed.

(** ** The formers *)

Lemma NatR_sym t u : NatR t u -> NatR u t.
Proof. induction 1; [now constructor|eapply natRS; eassumption]. Qed.

Lemma NatR_trans t u v : NatR t u -> NatR u v -> NatR t v.
Proof.
  intros H; induction H as [t u h h'|t u t1 u1 h h' H IH] in v |- *; intros H'.
  - inversion H' as [? ? g g'|? ? u2 v2 g g' H2]; subst.
    + now constructor.
    + exfalso; exact (rd_zero_succ _ _ h' g).
  - inversion H' as [? ? g g'|? ? u2 v2 g g' H2]; subst.
    + exfalso; exact (rd_zero_succ _ _ g h').
    + pose proof (rd_succ_inj _ _ _ h' g) as <-.
      eapply natRS; [exact h|exact g'|now apply IH].
Qed.

Lemma NatR_red t t' u : OneRedAlg t' t -> NatR t u -> NatR t' u.
Proof.
  intros o H; inversion H; subst; [apply natR0|eapply natRS]; try eassumption; eapply rd_step; eassumption.
Qed.

Lemma NatR_rd t t' u : rd t' t -> NatR t u -> NatR t' u.
Proof.
  intros h H; inversion H; subst; [apply natR0|eapply natRS]; try eassumption; eapply rd_trans; eassumption.
Qed.

Lemma NatRel_PER : PERok NatRel.
Proof.
  split; [|split; [|split]].
  - intros t x x' u y y' _ _; reflexivity.
  - intros t x u y _ _; apply NatR_sym.
  - intros t x u y v z _ _ _; apply NatR_trans.
  - intros t t' x u y _ _; apply NatR_red.
Qed.

Lemma EmptyRel_PER : PERok EmptyRel.
Proof.
  split; [|split; [|split]].
  - intros t x x' u y y' _ _; reflexivity.
  - intros t x u y _ _ [].
  - intros t x u y v z _ _ _ [].
  - intros t t' x u y _ _ _ [].
Qed.

Lemma URel_PER : PERok URel.
Proof.
  split; [|split; [|split]].
  - apply URel_SE.
  - intros t x u y _ _ (h1&h2&h3); split; [exact h2|split; [exact h1|now apply SE_sym]].
  - intros t x u y v z _ _ _ (h1&h2&h3) (h1'&h2'&h3'); split; [exact h1|split; [exact h2'|]].
    eapply SE_trans; eassumption.
  - intros t t' x u y _ _ _ H; exact H.
Qed.

Lemma PropRel_PER : PERok PropRel.
Proof.
  split; [|split; [|split]].
  - apply PropRel_SE.
  - intros t x u y _ _ (h1&h2&h3); unfold PropRel; tauto.
  - intros t x u y v z _ _ _ (h1&h2&h3) (h1'&h2'&h3'); unfold PropRel; tauto.
  - intros t t' x u y _ _ _ H; exact H.
Qed.

Lemma PrfRel_PER C : PERok (PrfRel C).
Proof.
  split; [|split; [|split]].
  - apply PrfRel_SE; reflexivity.
  - intros t x u y _ _ H; exact H.
  - intros t x u y v z _ _ _ H _; exact H.
  - intros t t' x u y _ _ _ H; exact H.
Qed.

Lemma IdR_PER ka RA x vx y vy : PERok RA -> SE ka vx vx -> SE ka vy vy -> PERok (IdR ka RA x vx y vy).
Proof.
  intros HA hx hy; split; [|split; [|split]].
  - apply IdR_SE; [apply (per_se _ HA)|assumption|assumption].
  - intros t i u j _ _ (h1&h2&h3); unfold IdR; tauto.
  - intros t i u j v l _ _ _ (h1&h2&h3) (h1'&h2'&h3'); unfold IdR; tauto.
  - intros t t' i u j _ _ o ((A1&z&r)&h2&h3); split; [exists A1, z; eapply rd_step; eassumption|].
    split; assumption.
Qed.

Lemma IdR_SE2 ka RA RA' x vx y vy x' vx' y' vy' : PERok RA -> SE (kT ka) RA RA' ->
  SE ka vx vx -> SE ka vx' vx' -> SE ka vy vy -> SE ka vy' vy' ->
  RA x vx x' vx' -> RA y vy y' vy' ->
  SE (kT kN) (IdR ka RA x vx y vy) (IdR ka RA' x' vx' y' vy').
Proof.
  intros HA hA hx hx' hy hy' rx ry e i i' e' j j' _ _; unfold IdR; split; intros (h1&h2&h3);
    (split; [exact h1|split; [exact h2|]]).
  - eapply (SE_rel _ _ _ _ _ _ _ _ hA hx' hy').
    eapply (per_trans _ HA); [exact hx'|exact hx|exact hy'|apply (per_sym _ HA); [exact hx|exact hx'|exact rx]|].
    eapply (per_trans _ HA); [exact hx|exact hy|exact hy'|exact h3|exact ry].
  - eapply (SE_rel_inv _ _ _ _ _ _ _ _ hA hx' hy') in h3.
    eapply (per_trans _ HA); [exact hx|exact hx'|exact hy|exact rx|].
    eapply (per_trans _ HA); [exact hx'|exact hy'|exact hy|exact h3|apply (per_sym _ HA); assumption].
Qed.

Section Pi.
  Context ka kb (gr : grade) (RA : Sem (kT ka)) (RB : term -> D -> Sem (kT kb)).
  Context (HA : PERok RA) (HB : FamOK ka kb RA RB).

  Let hap g a va : SE (mkA ka kb) g g -> SE ka va va ->
    SE kb (as_ kb (dapp (existT Sem (mkA ka kb) g) a (existT Sem ka va)))
          (as_ kb (dapp (existT Sem (mkA ka kb) g) a (existT Sem ka va))).
  Proof. intros h h'; apply DE_as, dapp_DE; now apply DE_existT. Qed.

  Lemma PiR_PER : PERok (PiR ka kb gr RA RB).
  Proof.
    split; [|split; [|split]].
    - apply PiR_SE; [apply (per_se _ HA)|now apply FamOK_SE].
    - intros f g f' g' hg hg' H a va a' va' hva hva' r.
      assert (r' : RA a' va' a va) by (apply (per_sym _ HA); assumption).
      destruct (FamOK_ex _ _ _ _ _ _ _ _ HB hva' hva r') as [Hp' Hs'].
      specialize (H a' va' a va hva' hva r').
      eapply (SE_rel _ _ _ _ _ _ _ _ Hs'); [apply hap; assumption|apply hap; assumption|].
      apply (per_sym _ Hp'); [apply hap; assumption|apply hap; assumption|exact H].
    - intros f g f' g' f'' g'' hg hg' hg'' H1 H2 a va a' va' hva hva' r.
      destruct (FamOK_ex _ _ _ _ _ _ _ _ HB hva hva' r) as [Hp Hs].
      assert (r' : RA a' va' a' va') by (eapply (per_r _ HA); [exact hva|exact hva'|exact r]).
      specialize (H1 a va a' va' hva hva' r); specialize (H2 a' va' a' va' hva' hva' r').
      eapply (per_trans _ Hp); [..|exact H1|eapply (SE_rel_inv _ _ _ _ _ _ _ _ Hs);
        [apply hap; assumption|apply hap; assumption|exact H2]]; apply hap; assumption.
    - intros t t' g u g' hg hg' o H a va a' va' hva hva' r.
      destruct (FamOK_ex _ _ _ _ _ _ _ _ HB hva hva' r) as [Hp _].
      eapply (per_red _ Hp (tApp gr t a)); [apply hap; assumption|apply hap; assumption|apply appSubst; exact o|].
      now apply H.
  Qed.
End Pi.

Ltac se_auto :=
  match goal with
  | |- SE _ (as_ _ _) (as_ _ _) => apply DE_as; se_auto
  | |- DE (dfst _) (dfst _) => apply dfst_DE; se_auto
  | |- DE (dsnd _) (dsnd _) => apply dsnd_DE; se_auto
  | |- DE (existT _ _ _) (existT _ _ _) => apply DE_existT; se_auto
  | |- DE (dapp _ _ _) (dapp _ _ _) => apply dapp_DE; se_auto
  | |- DE (delem _ _) (delem _ _) => apply delem_DE; se_auto
  | |- DE (dtail _) (dtail _) => apply dtail_DE; se_auto
  | |- _ => assumption
  end.

Lemma FamOK_pair ka kb RA RB a v a' v' : FamOK ka kb RA RB ->
  SE (mkS ka kb) v v -> SE (mkS ka kb) v' v' ->
  RA a (as_ ka (dfst (existT Sem (mkS ka kb) v))) a' (as_ ka (dfst (existT Sem (mkS ka kb) v'))) ->
  PERok (RB a (dfst (existT Sem (mkS ka kb) v))) /\
  SE (kT kb) (RB a (dfst (existT Sem (mkS ka kb) v))) (RB a' (dfst (existT Sem (mkS ka kb) v'))).
Proof.
  intros HB hv hv' r; apply (FamOK_D _ _ _ _ _ _ _ _ HB);
    [apply dfst_DE, DE_existT, hv|apply dfst_DE, DE_existT, hv'|apply dfst_sk|apply dfst_sk|exact r].
Qed.

Section Sig.
  Context ka kb (RA : Sem (kT ka)) (RB : term -> D -> Sem (kT kb)).
  Context (HA : PERok RA) (HB : FamOK ka kb RA RB).

  Lemma SigR_PER (gr : grade) : PERok (SigR ka kb gr RA RB).
  Proof.
    split; [|split; [|split]].
    - apply SigR_SE; [apply (per_se _ HA)|now apply FamOK_SE].
    - intros p v p' v' hv hv' [H1 H2].
      destruct (FamOK_pair _ _ _ _ _ _ _ _ HB hv hv' H1) as [Hp Hs].
      split; [apply (per_sym _ HA); [se_auto|se_auto|exact H1]|].
      eapply (SE_rel _ _ _ _ _ _ _ _ Hs); [..|apply (per_sym _ Hp); [..|exact H2]; se_auto]; se_auto.
    - intros p v p' v' p'' v'' hv hv' hv'' [H1 H2] [H1' H2'].
      destruct (FamOK_pair _ _ _ _ _ _ _ _ HB hv hv' H1) as [Hp Hs].
      split; [eapply (per_trans _ HA); [..|exact H1|exact H1']; se_auto|].
      eapply (per_trans _ Hp); [..|exact H2|eapply (SE_rel_inv _ _ _ _ _ _ _ _ Hs);
        [..|exact H2']; se_auto]; se_auto.
    - intros t t' v u v' hv hv' o [H1 H2].
      assert (o1 : OneRedAlg (tFst gr t') (tFst gr t)) by (now apply fstSubst).
      assert (o2 : OneRedAlg (tSnd gr t') (tSnd gr t)) by (now apply sndSubst).
      assert (r1 : RA (tFst gr t) (as_ ka (dfst (existT Sem (mkS ka kb) v)))
                      (tFst gr t') (as_ ka (dfst (existT Sem (mkS ka kb) v)))).
      { eapply (per_rd_r _ HA); [se_auto|se_auto|eapply rd_step; [exact o1|apply rd_refl]|].
        eapply (per_l _ HA); [..|exact H1]; se_auto. }
      destruct (FamOK_pair _ _ _ _ _ _ _ _ HB hv hv r1) as [Hp Hs].
      split; [eapply (per_red _ HA); [..|exact o1|exact H1]; se_auto|].
      eapply (SE_rel _ _ _ _ _ _ _ _ Hs); [..|eapply (per_red _ Hp); [..|exact o2|exact H2]; se_auto]; se_auto.
  Qed.

  Lemma SigWR_PER : PERok (SigWR ka kb RA RB).
  Proof.
    split; [|split; [|split]].
    - apply SigWR_SE; [apply (per_se _ HA)|now apply FamOK_SE].
    - intros p v p' v' hv hv' (g1&A1&B1&a&b&g1'&A1'&B1'&a'&b'&r&r'&H1&H2).
      destruct (FamOK_pair _ _ _ _ _ _ _ _ HB hv hv' H1) as [Hp Hs].
      exists g1', A1', B1', a', b', g1, A1, B1, a, b; split; [exact r'|split; [exact r|]].
      split; [apply (per_sym _ HA); [se_auto|se_auto|exact H1]|].
      eapply (SE_rel _ _ _ _ _ _ _ _ Hs); [..|apply (per_sym _ Hp); [..|exact H2]; se_auto]; se_auto.
    - intros p v p' v' p'' v'' hv hv' hv''
        (g1&A1&B1&a&b&g1'&A1'&B1'&a'&b'&r&r'&H1&H2) (g2&A2&B2&a2&b2&g2'&A2'&B2'&a2'&b2'&q&q'&H1'&H2').
      destruct (rd_pairW_inj _ _ _ _ _ _ _ _ _ _ _ r' q) as [<- <-].
      destruct (FamOK_pair _ _ _ _ _ _ _ _ HB hv hv' H1) as [Hp Hs].
      exists g1, A1, B1, a, b, g2', A2', B2', a2', b2'; split; [exact r|split; [exact q'|]].
      split; [eapply (per_trans _ HA); [..|exact H1|exact H1']; se_auto|].
      eapply (per_trans _ Hp); [..|exact H2|eapply (SE_rel_inv _ _ _ _ _ _ _ _ Hs);
        [..|exact H2']; se_auto]; se_auto.
    - intros t t' v u v' hv hv' o (g1&A1&B1&a&b&g1'&A1'&B1'&a'&b'&r&r'&H1&H2).
      exists g1, A1, B1, a, b, g1', A1', B1', a', b'; split; [eapply rd_step; eassumption|].
      split; [exact r'|split; assumption].
  Qed.
End Sig.

Section List.
  Context ka (RA : Sem (kT ka)) (HA : PERok RA).

  Lemma ListR_sym l d l' d' : DE d d -> DE d' d' -> ListR RA l d l' d' -> ListR RA l' d' l d.
  Proof.
    intros hd hd' H; induction H as [|l d l' d' A1 h tl A1' h' tl' r r' Hh Ht IH].
    - eapply lr_nil; eassumption.
    - eapply lr_cons; [exact r'|exact r| |apply IH; apply dtail_DE; assumption].
      apply (per_sym _ HA); [apply DE_as, delem_DE; assumption|apply DE_as, delem_DE; assumption|exact Hh].
  Qed.

  Lemma ListR_trans l d l' d' l'' d'' : DE d d -> DE d' d' -> DE d'' d'' ->
    ListR RA l d l' d' -> ListR RA l' d' l'' d'' -> ListR RA l d l'' d''.
  Proof.
    intros hd hd' hd'' H; induction H as [l d l' d' A1 A1' r r'|l d l' d' A1 h tl A1' h' tl' r r' Hh Ht IH]
      in l'', d'', hd, hd', hd'' |- *; intros H'.
    - inversion H' as [? ? ? ? B1 B1' q q'|? ? ? ? B1 h2 tl2 B1' h2' tl2' q q' _ _]; subst.
      + eapply lr_nil; eassumption.
      + exfalso; exact (rd_nil_cons _ _ _ _ _ r' q).
    - inversion H' as [? ? ? ? B1 B1' q q'|? ? ? ? B1 h2 tl2 B1' h2' tl2' q q' Hh' Ht']; subst.
      + exfalso; exact (rd_nil_cons _ _ _ _ _ q r').
      + destruct (rd_cons_inj _ _ _ _ _ _ _ r' q) as [<- <-].
        eapply lr_cons; [exact r|exact q'| |].
        * eapply (per_trans _ HA); [..|exact Hh|exact Hh']; apply DE_as, delem_DE; assumption.
        * eapply IH; [apply dtail_DE; assumption..|exact Ht'].
  Qed.

  Lemma ListR_red l l0 d l' d' : OneRedAlg l0 l -> ListR RA l d l' d' -> ListR RA l0 d l' d'.
  Proof.
    intros o H; inversion H; subst; [eapply lr_nil|eapply lr_cons]; try eassumption;
      eapply rd_step; eassumption.
  Qed.

  Lemma ListRel_PER : PERok (ListRel ka RA).
  Proof.
    split; [|split; [|split]].
    - apply ListRel_SE, (per_se _ HA).
    - intros l v l' v' hv hv'; apply ListR_sym; now apply DE_existT.
    - intros l v l' v' l'' v'' hv hv' hv''; apply ListR_trans; now apply DE_existT.
    - intros l l0 v l' v' _ _; apply ListR_red.
  Qed.
End List.
