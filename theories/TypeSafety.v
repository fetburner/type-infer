From mathcomp Require Import boot.
Require Import Util Types Term Typing.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Lemma typed_rename M G t T :
  typed M G t T ->
  forall G' r,
  (forall x, onth G x = onth G' (r x)) ->
  typed M G' (rename r t) T.
Proof.
  elim => {G t T}
    [ ? | ? ? ? ? ? ? | ? ? ? ? ? | ? ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 ] /= ? ? Hr; eauto.
  - apply /typed_var => //.
    by rewrite -Hr.
  - apply /typed_abs; eauto.
    by apply /IHt => [ [ | ? ] ] /=.
  - apply /typed_let_poly; eauto.
    + by rewrite value_rename.
    + by apply /IHt2 => [ [ | ? ] ] /=.
  - apply /typed_let_mono; eauto.
    by apply /IHt2 => [ [ | ? ] ] /=.
Qed.

Lemma typed_subst_up M G G' s T0 :
  ( forall x T, onth G x = Some T ->
    exists (L : seq _), forall s',
    renaming_avoids s' L ->
    typed M G' (s x) (typ_open s' T) ) ->
  forall x T, onth (T0 :: G) x = Some T ->
    exists (L : seq _), forall s',
    renaming_avoids s' L ->
    typed M (T0 :: G') (up s x) (typ_open s' T).
Proof.
  move => HG [ ? /= [ -> ] | ? ? /= /HG [ L ? ] ].
  - exists [::] => ? Hs. apply /typed_var => //= x. by case: (Hs x) => ? ->.
  - exists L => ? ?. apply /typed_rename; eauto.
Qed.

Lemma typed_subst M G t T :
  typed M G t T ->
  forall s G',
  ( forall x T, onth G x = Some T ->
    exists (L : seq _), forall s',
    renaming_avoids s' L ->
    typed M G' (s x) (typ_open s' T) ) ->
  typed M G' (subst s t) T.
Proof.
  elim => {G t T}
    [ ? | ? ? s T Hx Hs | ? ? ? ? ? | ? ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 ] /= ? G' HG; eauto.
  - move: (HG _ _ Hx) => [ L Hs' ].
    move: (maximum (env_fv M ++ env_fv G' ++ typ_fv T ++ L)) (maximum_sup (env_fv M ++ env_fv G' ++ typ_fv T ++ L)) => k Hk.
    rewrite -(env_subst_fvar M) -(env_subst_fvar G') -(typ_subst_fvar T)
    -!(env_subst_ext (fun x => if x <= k then typ_fvar x else s (x - k).-1) typ_fvar) => [ | ? Hin | ? Hin ].
    + rewrite -(typ_subst_ext (fun x => if x <= k then typ_fvar x else s (x - k).-1)) => [ | ? Hin ].
      { rewrite -(typ_open_ext (typ_subst (fun x => if x <= k then typ_fvar x else s (x - k).-1) \o (typ_fvar \o addn k.+1))) => [ | ? /typ_bv_subst_elim [ ? | [ ? ] ] /= ].
        - rewrite -typ_subst_open_distr => [ | ? ? ? ].
          + apply /typed_subst_typ => [ | ? ? ].
            * apply: Hs' => y. apply: ex_intro2 => //. apply: fresh_notin => ? Hin.
              apply: Hk. by rewrite !mem_cat Hin !orbT.
            * by rewrite 3!fun_if /= Hs if_same.
          + by rewrite 3!fun_if /= Hs if_same.
        - by rewrite addSn ltnNge leq_addr /= subSKn addnC addnK.
        - by rewrite 3!fun_if /= Hs if_same. }
      by rewrite Hk // !mem_cat Hin !orbT.
    + by rewrite Hk // !mem_cat Hin !orbT.
    + by rewrite Hk // !mem_cat Hin.
  - apply /typed_abs; eauto.
    exact /IHt /typed_subst_up.
  - apply /typed_let_poly; eauto.
    + exact /value_subst.
    + exact /IHt2 /typed_subst_up.
  - apply /typed_let_mono; eauto.
    exact /IHt2 /typed_subst_up.
Qed.

Corollary typed_subst_single {M G t t0 T T0} :
  typed M (T0 :: G) t T ->
  forall (L : seq _),
  (forall s',
    renaming_avoids s' L ->
    typed M G t0 (typ_open s' T0)) ->
  typed M G (subst (scons t0 var) t) T.
Proof.
  move => /typed_subst Hsubst ? ?.
  apply /Hsubst => [ [ ? /= [ <- ] | /= ? ? ? ] ]; eauto.
  exists [::] => ? Hs.
  apply /typed_var => // x.
  by case: (Hs x) => ? ->.
Qed.

Notation store_typed M G H :=
  (size H = size M /\ forall i, typed M G (nth trm_unit H i) (nth typ_unit M i)).

Lemma preservation :
  forall H M G,
  store_typed M G H ->
  forall t H' t',
  cbv H t H' t' ->
  forall T,
  typed M G t T ->
  exists M', [/\ typed M' G t' T, store_ext M M' & store_typed M' G H'].
Proof.
  move => H M ? [ Hsize ? ] t H' t'.
  elim => {t H' t'}
    [ ? ? ? | ? ? ? ? ? IH | ? ? ? ? ? ? IH
    | ? ? | ? ? ? ? IH | ? ? Hl | ? ? ? ? IH
    | l ? ? | ? ? ? ? ? IH | ? ? ? ? ? ? IH
    | ? ? Hv | ? ? ? ? Hc IH ] ? /typed_inv /=.
  - case => ? /typed_inv [ ? [ ? [ [ <- <- ] HT1 Ht11 ] ] ] ?.
    exists M; split => //.
    apply /(typed_subst_single Ht11 [::]) => ? _.
    by rewrite typ_open_bvar_eq => // ?; rewrite HT1.
  - case => ? /IH [ M' [ Ht1' HM' ? ] ] Ht2.
    exists M'; split => //.
    exact: typed_app Ht1' (typed_weaken_store Ht2 _ HM').
  - case => ? Ht1 /IH [ M' [ Ht2' HM' ? ] ].
    exists M'; split => //.
    exact: typed_app (typed_weaken_store Ht1 _ HM') Ht2'.
  - case => T0 -> Hv'.
    have ? : store_ext M (rcons M T0).
    { move => ? ? Hx.
      by rewrite -cats1 onth_cat -onthTE Hx. }
    exists (rcons M T0); (do !split) => // [ | | ? ].
    + apply /typed_loc; first exact: typed_closed Hv'.
      by rewrite -cats1 onth_cat Hsize ltnn subnn.
    + by rewrite !size_rcons Hsize.
    + rewrite !nth_rcons -Hsize.
      by case: ltngtP => // _; apply /(typed_weaken_store (M := M)).
  - case => ? -> /IH [ M' [ ? ? ? ] ].
    by exists M'; split => //; apply /typed_ref.
  - case /typed_inv => ? [ [ <- ] _ /(onth_nth typ_unit) <- ].
    move: Hl => /(onth_nth trm_unit) <-.
    by exists M.
  - case /IH => M' [ ? ? ? ].
    by exists M'; split => //; apply /typed_deref.
  - case => ? [ -> /typed_inv [ ? [ [ <- ] _ HlM ] ] ? ].
    exists M; (do !split) => // [ | l' ].
    + rewrite size_set_nth Hsize.
      apply /maxn_idPr.
      by rewrite -onthTE HlM.
    + rewrite nth_set_nth /=.
      case: (@eqP _ l' l) => [ -> | _ ] //.
      by move: HlM => /(onth_nth typ_unit) ->.
  - case => ? [ -> /IH [ M' [ Ht1' HM' ? ] ] Ht2 ].
    exists M'; split => //.
    exact: typed_update Ht1' (typed_weaken_store Ht2 _ HM').
  - case => ? [ -> Ht1 /IH [ M' [ Ht2' HM' ? ] ] ].
    exists M'; split => //.
    exact: typed_update (typed_weaken_store Ht1 _ HM') Ht2'.
  - rewrite Hv => -[ L [ ? [ Ht1 Ht2 ] ] ].
    exists M; split => //.
    exact: typed_subst_single Ht2 L Ht1.
  - rewrite (cbv_valueF Hc) => -[ ? [ /IH [ M' [ Ht1' HM' ? ] ] Ht2 ] ].
    exists M'; split => //.
    exact: typed_let_mono Ht1' (typed_weaken_store Ht2 _ HM').
Qed.

Lemma canonical_arrow : forall {v M T1 T2},
  value v ->
  typed M [::] v (typ_arrow T1 T2) ->
  exists t, v = trm_abs t.
Proof.
  case => // [ | ? | t ] ? ? ? _ /typed_inv //=; last by exists t.
  by case => ? [ ].
Qed.

Lemma canonical_ref : forall {v M T},
  value v ->
  typed M [::] v (typ_ref T) ->
  exists l, v = trm_loc l.
Proof.
  case => // [ | l | ? ] ? ? _ /typed_inv //=; first by exists l.
  by case => ? [ ? [ ] ].
Qed.

Lemma progress H M :
  store_typed M [::] H ->
  forall t T,
  typed M [::] t T ->
  value t \/ exists H' t', cbv H t H' t'.
Proof.
  move => [ Hsize ? ] t.
  elim: t => [ | ? | ? | ? ? | ? IHt1 ? IHt2 | ? IHt | ? IHt | ? IHt1 ? IHt2 | ? IHt1 ? ? ]
    ? /typed_inv /=; eauto.
  - by case => ? [ ? [ ] ]; rewrite onth0n.
  - case => ? Ht1 Ht2.
    move: (IHt1 _ Ht1) => [ /(canonical_arrow^~Ht1) [ ? -> ] | [ ? [ ? ? ] ] ]; eauto.
    move: (IHt2 _ Ht2) => [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case => ? _ /IHt [ ? | [ ? [ ? ? ] ] ]; eauto.
  - move => Ht.
    case: (IHt _ Ht) => [ /(canonical_ref^~Ht) [ l Hl ] | [ ? [ ? ? ] ] ]; last by eauto.
    move: Ht; rewrite Hl => /typed_inv /= [ ? [ _ _ HlM ] ].
    right. exists H, (nth trm_unit H l). apply /cbv_deref.
    by rewrite onthE (nth_map trm_unit) // Hsize -onthTE HlM.
  - case => ? [ _ Ht1 Ht2 ].
    move: (IHt1 _ Ht1) => [ /(canonical_ref^~Ht1) [ l -> ] | [ ? [ ? ? ] ] ]; eauto.
    move: (IHt2 _ Ht2) => [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case: ifP => [ ? _ | _ [ ? [ /IHt1 [ ? | [ ? [ ? ? ] ] ] _ ] ] ]; eauto.
Qed.
