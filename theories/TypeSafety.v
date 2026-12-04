From mathcomp Require Import boot.
Require Import Util Types Term Typing.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Lemma typed_rename M G t T :
  typed M G t T ->
  forall G' r,
  (forall d x, nth d G x = nth d G' (r x)) ->
  typed M G' (rename r t) T.
Proof.
  elim => {G t T}
    [ ? | ? ? ? ? Hnth' ? | ? ? ? ? ? | ? ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 ] /= ? ? Hnth; eauto.
  - apply /typed_var => // ?.
    by rewrite -Hnth Hnth'.
  - apply /typed_abs; eauto.
    by apply /IHt => ? [ | ? ] /=.
  - apply /typed_let_poly; eauto.
    + by rewrite value_rename.
    + by apply /IHt2 => ? [ | ? ] /=.
  - apply /typed_let_mono; eauto.
    by apply /IHt2 => ? [ | ? ] /=.
Qed.

Lemma typed_subst_up M G G' s T0 :
  ( forall x T, (forall d, nth d G x = T) ->
    exists (L : seq _), forall s',
    (forall x, exists2 y, s' x = typ_fvar y & y \notin L) ->
    typed M G' (s x) (typ_open s' T) ) ->
  forall x T, (forall d, nth d (T0 :: G) x = T) ->
    exists (L : seq _), forall s',
    (forall x, exists2 y, s' x = typ_fvar y & y \notin L) ->
    typed M (T0 :: G') (up s x) (typ_open s' T).
Proof.
  move => Hnth [ ? /(_ (typ_fvar 0)) /= -> | ? ? /= /Hnth [ L ? ] ].
  - exists [::] => ? Hs. apply /typed_var => //= x. by case: (Hs x) => ? ->.
  - exists L => ? ?. apply /typed_rename; eauto.
Qed.

Lemma typed_subst M G t T :
  typed M G t T ->
  forall s G',
  ( forall x T, (forall d, nth d G x = T) ->
    exists (L : seq _), forall s',
    (forall x, exists2 y, s' x = typ_fvar y & y \notin L) ->
    typed M G' (s x) (typ_open s' T) ) ->
  typed M G' (subst s t) T.
Proof.
  elim => {G t T}
    [ ? | ? ? s T Hnth' Hs | ? ? ? ? ? | ? ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 ] /= ? G' Hnth; eauto.
  - move: (Hnth _ _ Hnth') => [ L Hs' ].
    rewrite -(env_subst_fvar M) -(env_subst_fvar G') -(typ_subst_fvar T)
    -!(env_subst_ext (fun x => if x <= maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L))) then typ_fvar x else s (x - maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L)))).-1) typ_fvar) => [ | ? Hin | ? Hin ].
    + rewrite -(typ_subst_ext (fun x => if x <= maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L))) then typ_fvar x else s (x - maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L)))).-1)) => [ | ? Hin ].
      { rewrite -(typ_open_ext (typ_subst (fun x => if x <= maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L))) then typ_fvar x else s (x - maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L)))).-1) \o (typ_fvar \o addn (maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L)))).+1))) => [ | ? /typ_bv_subst_elim [ ? | [ ? ] ] /= ].
        - rewrite -typ_subst_open_distr => [ | ? ? ? ].
          + apply /typed_subst_typ => [ | ? ? ].
            * apply: Hs' => y. apply: ex_intro2 => //. apply /negP => Hin.
              have : (maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L)))).+1 + y <= (maximum (env_enum_fv M (env_enum_fv G' (typ_enum_fv T L)))).
              { apply /maximum_sup.
                by rewrite !env_enum_fv_inE_aux typ_enum_fv_inE_aux Hin !orbT. }
              by rewrite addSn ltnNge leq_addr.
            * by rewrite 3!fun_if /= Hs if_same.
          + by rewrite 3!fun_if /= Hs if_same.
        - by rewrite addSn ltnNge leq_addr /= subSKn addnC addnK.
        - by rewrite 3!fun_if /= Hs if_same. }
      by rewrite maximum_sup // !env_enum_fv_inE_aux typ_enum_fv_inE_aux Hin !orbT.
    + by rewrite maximum_sup // !env_enum_fv_inE_aux typ_enum_fv_inE_aux Hin !orbT.
    + by rewrite maximum_sup // !env_enum_fv_inE_aux typ_enum_fv_inE_aux Hin.
  - apply /typed_abs; eauto.
    exact /IHt /typed_subst_up.
  - apply /typed_let_poly; eauto.
    + exact /value_subst.
    + exact /IHt2 /typed_subst_up.
  - apply /typed_let_mono; eauto.
    exact /IHt2 /typed_subst_up.
Qed.

Corollary typed_subst_single M G t t0 T T0 :
  typed M (T0 :: G) t T ->
  forall (L : seq _),
  (forall s',
    (forall x, exists2 y, s' x = typ_fvar y & y \notin L) ->
    typed M G t0 (typ_open s' T0)) ->
  typed M G (subst (scons t0 var) t) T.
Proof.
  move => /typed_subst Hsubst ? ?.
  apply /Hsubst => [ [ ? /(_ typ_unit) <- /= | /= ? ? ? ] ]; eauto.
  exists [::] => ? Hs.
  apply /typed_var => // x.
  by case: (Hs x) => ? ->.
Qed.

Lemma preservation :
  forall H M G,
  size H = size M ->
  (forall i, typed M G (nth trm_unit H i) (nth typ_unit M i)) ->
  forall t H' t',
  cbv H t H' t' ->
  forall T,
  typed M G t T ->
  exists M', [/\ typed M' G t' T,
    (forall x T, (forall d, nth d M x = T) -> forall d, nth d M' x = T),
    size H' = size M' &
    forall i, typed M' G (nth trm_unit H' i) (nth typ_unit M' i)].
Proof.
  move => H M ? Hsize ? t H' t'.
  elim => {t H' t'}
    [ ? ? ? | ? ? ? ? ? IH | ? ? ? ? ? ? IH
    | ? ? | ? ? ? ? IH | ? ? Hnth | ? ? ? ? IH
    | l ? ? | ? ? ? ? ? IH | ? ? ? ? ? ? IH
    | ? ? Hv | ? ? ? ? Hc IH ] ? /typed_inv /=.
  - case => ? /typed_inv [ ? [ ? [ [ <- <- ] HT1 Ht11 ] ] ] ?.
    exists M; split => //.
    apply /(typed_subst_single _ _ _ _ _ _ Ht11 [::]) => ? _.
    by rewrite typ_open_bvar_eq => // ?; rewrite HT1.
  - case => ? /IH [ M' [ Ht1' HM' ? ? ] ] Ht2.
    exists M'; split => //.
    exact: typed_app Ht1' (typed_weaken_store _ _ _ _ Ht2 _ HM').
  - case => ? Ht1 /IH [ M' [ Ht2' HM' ? ? ] ].
    exists M'; split => //.
    exact: typed_app (typed_weaken_store _ _ _ _ Ht1 _ HM') Ht2'.
  - case => T0 -> Hv'.
    have ? : forall x T, (forall d, nth d M x = T) -> forall d, nth d (rcons M T0) x = T.
    { move => x ? Hnth d.
      by move: nth_rcons (leqP (size M) x) (Hnth (if x == size M then T0 else d)) => -> [ /(nth_default _) -> | ]. }
    exists (rcons M T0); split => // [ | | ? ].
    + apply /typed_loc => [ | ? ]; first exact: typed_closed Hv'.
      by rewrite nth_rcons Hsize ltnn eqxx.
    + by rewrite !size_rcons Hsize.
    + rewrite !nth_rcons -Hsize.
      by case: ltngtP => // _; apply /(typed_weaken_store M).
  - case => ? -> /IH [ M' [ ? ? ? ? ] ].
    by exists M'; split => //; apply /typed_ref.
  - case /typed_inv => ? [ [ <- ] _ HnthM ].
    rewrite -(Hnth trm_unit) -(HnthM typ_unit).
    by exists M.
  - case /IH => M' [ ? ? ? ? ].
    by exists M'; split => //; apply /typed_deref.
  - case => ? [ -> /typed_inv [ ? [ [ <- ] _ HnthM ] ] ? ].
    exists M; split => // [ | l' ].
    + rewrite size_set_nth -Hsize.
      apply /maxn_idPr.
      case: (leqP (size H) l) => // ?.
      move: (HnthM typ_unit).
      by rewrite -(HnthM (typ_fvar 0)) !nth_default -?Hsize.
    + rewrite nth_set_nth /=.
      case: (@eqP _ l' l) => [ -> | _ ] //.
      by rewrite (HnthM typ_unit).
  - case => ? [ -> /IH [ M' [ Ht1' HM' ? ? ] ] Ht2 ].
    exists M'; split => //.
    exact: typed_update Ht1' (typed_weaken_store _ _ _ _ Ht2 _ HM').
  - case => ? [ -> Ht1 /IH [ M' [ Ht2' HM' ? ? ] ] ].
    exists M'; split => //.
    exact: typed_update (typed_weaken_store _ _ _ _ Ht1 _ HM') Ht2'.
  - rewrite Hv => -[ L [ ? [ Ht1 Ht2 ] ] ].
    exists M; split => //.
    exact: typed_subst_single Ht2 L Ht1.
  - rewrite (cbv_valueF Hc) => -[ ? [ /IH [ M' [ Ht1' HM' ? ? ] ] Ht2 ] ].
    exists M'; split => //.
    exact: typed_let_mono Ht1' (typed_weaken_store _ _ _ _ Ht2 _ HM').
Qed.

Lemma canonical_arrow : forall v M T1 T2,
  value v ->
  typed M [::] v (typ_arrow T1 T2) ->
  exists t, v = trm_abs t.
Proof.
  case => // [ | ? | t ] ? ? ? _ /typed_inv //=; last by exists t.
  by case => ? [ ].
Qed.

Lemma canonical_ref : forall v M T,
  value v ->
  typed M [::] v (typ_ref T) ->
  exists l, v = trm_loc l.
Proof.
  case => // [ | l | ? ] ? ? _ /typed_inv //=; first by exists l.
  by case => ? [ ? [ ] ].
Qed.

Lemma progress H M :
  size H = size M ->
  (forall i, typed M [::] (nth trm_unit H i) (nth typ_unit M i)) ->
  forall t T,
  typed M [::] t T ->
  value t \/ exists H' t', cbv H t H' t'.
Proof.
  move => Hsize ? t.
  elim: t => [ | ? | ? | ? ? | ? IHt1 ? IHt2 | ? IHt | ? IHt | ? IHt1 ? IHt2 | ? IHt1 ? ? ]
    ? /typed_inv /=; eauto.
  - case => ? [ ? [ Hnth _ _ ] ].
    move: (Hnth typ_unit).
    by rewrite -(Hnth (typ_bvar 0)) !nth_default.
  - case => ? Ht1 Ht2.
    move: (IHt1 _ Ht1) => [ /((canonical_arrow _ _ _ _)^~Ht1) [ ? -> ] | [ ? [ ? ? ] ] ]; eauto.
    move: (IHt2 _ Ht2) => [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case => ? _ /IHt [ ? | [ ? [ ? ? ] ] ]; eauto.
  - move => Ht.
    case: (IHt _ Ht) => [ /((canonical_ref _ _ _)^~Ht) [ l Hl ] | [ ? [ ? ? ] ] ]; last by eauto.
    move: Ht; rewrite Hl => /typed_inv /= [ ? [ _ _ Hnth ] ].
    right. exists H, (nth trm_unit H l). apply /cbv_deref => ?.
    case: (leqP (size H) l).
    + rewrite Hsize => ?.
      move: (Hnth typ_unit).
      by rewrite -(Hnth (typ_fvar 0)) !(@nth_default _ _ M).
    + exact /set_nth_default.
  - case => ? [ _ Ht1 Ht2 ].
    move: (IHt1 _ Ht1) => [ /((canonical_ref _ _ _)^~Ht1) [ l -> ] | [ ? [ ? ? ] ] ]; eauto.
    move: (IHt2 _ Ht2) => [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case: ifP => [ ? _ | _ [ ? [ /IHt1 [ ? | [ ? [ ? ? ] ] ] _ ] ] ]; eauto.
Qed.
