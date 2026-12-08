From mathcomp Require Import boot.
Require Import Util Types TypeScheme Term.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Definition env := seq type_scheme.

Definition env_fv (G : env) := flatten (map tysch_fv G).

Lemma env_fv_intro T x :
  x \in tysch_fv T ->
  forall G, T \in G -> x \in env_fv G.
Proof. move => ? ? ?. apply /flatten_mapP. by exists T. Qed.

Definition env_subst s : env -> env := map (tysch_subst s).

Lemma env_subst_fvar G : env_subst typ_fvar G = G.
Proof.
  rewrite /env_subst map_id_in // => ? ?.
  by rewrite tysch_subst_fvar.
Qed.

Lemma env_subst_ext s s' G
  (Hext : { in env_fv G, s =1 s' }) :
  env_subst s G = env_subst s' G.
Proof.
  apply /eq_in_map => ? ?.
  apply /tysch_subst_ext => ? ?.
  apply /Hext /env_fv_intro; eauto.
Qed.

Corollary env_subst_fvar_eq s G :
  { in env_fv G, s =1 typ_fvar } ->
  env_subst s G = G.
Proof.
  move => /env_subst_ext ->.
  exact /env_subst_fvar.
Qed.

Lemma env_subst_comp s s' G :
  env_subst s (env_subst s' G) = env_subst (typ_subst s \o s') G.
Proof.
  rewrite /env_subst -map_comp.
  exact /eq_map /tysch_subst_comp.
Qed.

Lemma env_fv_subst_elim s x : forall G,
  x \in env_fv (env_subst s G) ->
  exists2 y, x \in typ_fv (s y) & y \in env_fv G.
Proof.
  move => ? /flatten_mapP [ ? /mapP [ T ? -> ] ].
  rewrite tysch_fv_subst => /hasP [ y ? ? ].
  exists y => //. exact: (env_fv_intro T).
Qed.

Lemma env_fv_subst_intro s x y : forall G,
  y \in env_fv G ->
  x \in typ_fv (s y) ->
  x \in env_fv (env_subst s G).
Proof.
  move => ? /flatten_mapP [ T ? Hy ] ?.
  apply: (env_fv_intro (tysch_subst s T)); last exact: map_f.
  rewrite tysch_fv_subst. apply /hasP. eauto.
Qed.

(* A store typing gives each location a type, not a scheme. *)
Definition store_fv (M : seq typ) := flatten (map typ_fv M).

Definition store_subst s (M : seq typ) := map (typ_subst s) M.

Lemma store_subst_ext s s' M
  (Hext : { in store_fv M, s =1 s' }) :
  store_subst s M = store_subst s' M.
Proof.
  apply /eq_in_map => T ?.
  apply /typ_subst_ext => ? ?.
  apply /Hext /flatten_mapP. by exists T.
Qed.

Corollary store_subst_fvar_eq s M :
  { in store_fv M, s =1 typ_fvar } ->
  store_subst s M = M.
Proof.
  move => /store_subst_ext ->.
  rewrite /store_subst map_id_in // => ? ?.
  by rewrite typ_subst_fvar.
Qed.

Inductive typed (M : seq typ) : env -> trm -> typ -> Prop :=
  | typed_unit {G} :
      typed M G trm_unit typ_unit
  | typed_var {G x s T} :
      onth G x = Some T ->
      typed M G (trm_var x) (tysch_open s T)
  | typed_loc {G l T} :
      onth M l = Some T ->
      typed M G (trm_loc l) (typ_ref T)
  | typed_abs {G t T1 T2} :
      typed M (tysch_of_typ T1 :: G) t T2 ->
      typed M G (trm_abs t) (typ_arrow T1 T2)
  | typed_app {G t1 t2 T1 T2} :
      typed M G t1 (typ_arrow T1 T2) ->
      typed M G t2 T1 ->
      typed M G (trm_app t1 t2) T2
  | typed_ref {G t T} :
      typed M G t T ->
      typed M G (trm_ref t) (typ_ref T)
  | typed_deref {G t T} :
      typed M G t (typ_ref T) ->
      typed M G (trm_deref t) T
  | typed_update {G t1 t2 T} :
      typed M G t1 (typ_ref T) ->
      typed M G t2 T ->
      typed M G (trm_update t1 t2) typ_unit
  | typed_let_poly {L : seq nat} {G t1 t2 T1 T2} :
      value t1 ->
      (forall s, renaming_avoids s L -> typed M G t1 (tysch_open s T1)) ->
      typed M (T1 :: G) t2 T2 ->
      typed M G (trm_let t1 t2) T2
  (* The relaxed value restriction (Garrigue 2004): a let generalizes any
     term at the variables outside dangerous positions. *)
  | typed_let_cov {L : seq nat} {G t1 t2 T1 T2} :
      nilp (tysch_bv_neg T1) ->
      (forall s, renaming_avoids s L -> typed M G t1 (tysch_open s T1)) ->
      typed M (T1 :: G) t2 T2 ->
      typed M G (trm_let t1 t2) T2.
Hint Constructors typed : core.

Lemma typed_inv M G t T :
  typed M G t T ->
  match t with
  | trm_unit => T = typ_unit
  | trm_var x => exists s T', onth G x = Some T' /\ T = tysch_open s T'
  | trm_loc l => exists2 T', T = typ_ref T' & onth M l = Some T'
  | trm_abs t => exists T1 T2,
      T = typ_arrow T1 T2 /\ typed M (tysch_of_typ T1 :: G) t T2
  | trm_app t1 t2 => exists2 T1, typed M G t1 (typ_arrow T1 T) & typed M G t2 T1
  | trm_ref t => exists2 T', T = typ_ref T' & typed M G t T'
  | trm_deref t => typed M G t (typ_ref T)
  | trm_update t1 t2 => exists T',
      [/\ T = typ_unit, typed M G t1 (typ_ref T') & typed M G t2 T']
  | trm_let t1 t2 => exists (L : seq nat) T1,
      [/\ value t1 || nilp (tysch_bv_neg T1),
        forall s, renaming_avoids s L -> typed M G t1 (tysch_open s T1)
        & typed M (T1 :: G) t2 T]
  end.
Proof.
  case => {G t T} //= [ ? ? s T | ? ? T | ? ? T1 T2 | ? ? ? T1 | ? ? T | ? ? ? T
    | L ? ? ? T1 ? -> | L ? ? ? T1 ? Hneg ].
  - by exists s, T.
  - by exists T.
  - by exists T1, T2.
  - by exists T1.
  - by exists T.
  - by exists T.
  - by exists L, T1.
  - by exists L, T1; rewrite Hneg orbT.
Qed.

Lemma typed_weaken_up G G' T0 :
  (forall x T, onth G x = Some T ->
    exists2 T', onth G' x = Some T' & forall s, exists s', tysch_open s T = tysch_open s' T') ->
  (forall x T, onth (T0 :: G) x = Some T ->
    exists2 T', onth (T0 :: G') x = Some T' & forall s, exists s', tysch_open s T = tysch_open s' T').
Proof. move => ? [ ? [ <- ] | ? ] /=; eauto. Qed.

Notation store_ext M M' := (forall x T, onth M x = Some T -> onth M' x = Some T).

Lemma typed_weaken {M G t T} :
  typed M G t T ->
  forall M' G',
  store_ext M M' ->
  (forall x T, onth G x = Some T ->
    exists2 T', onth G' x = Some T' & forall s, exists s', tysch_open s T = tysch_open s' T') ->
  typed M' G' t T.
Proof.
  elim => {G t T}
    [ ? | ? ? s ? Hx | ? ? ? ? | ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? ? ? _ ? _ IHt2 ] /= ? ? ? HG'; eauto.
  - case: (HG' _ _ Hx) => ? ? /(_ s) [ ? -> ].
    exact: typed_var.
  - apply /typed_abs.
    exact /IHt /typed_weaken_up.
  - apply /typed_let_poly; eauto.
    exact /IHt2 /typed_weaken_up.
  - apply /typed_let_cov; eauto.
    exact /IHt2 /typed_weaken_up.
Qed.

Corollary typed_weaken_env {M G t T} :
  typed M G t T ->
  forall G',
  (forall x T, onth G x = Some T ->
    exists2 T', onth G' x = Some T' & forall s, exists s', tysch_open s T = tysch_open s' T') ->
  typed M G' t T.
Proof.
  move => Htyped ?.
  exact /(typed_weaken Htyped).
Qed.

Corollary typed_weaken_store {M G t T} :
  typed M G t T ->
  forall M',
  store_ext M M' ->
  typed M' G t T.
Proof.
  move => Htyped ? Hstore.
  apply /(typed_weaken Htyped _ _ Hstore); eauto.
Qed.

(* The premise of the let rules on t1 survives a type substitution, at the
   renamings that also avoid the free variables. *)
Lemma typed_subst_typ_avoids {M G t T} {L : seq nat} :
  (forall s, renaming_avoids s L ->
    forall s0, typed (store_subst s0 M) (env_subst s0 G) t (typ_subst s0 (tysch_open s T))) ->
  forall s0 s, renaming_avoids s ((store_fv M ++ env_fv G ++ tysch_fv T) ++ L) ->
  typed (store_subst s0 M) (env_subst s0 G) t (tysch_open s (tysch_subst s0 T)).
Proof.
  move => Ht s0 s' Hs'.
  pose V := store_fv M ++ env_fv G ++ tysch_fv T.
  pose s1 x := if x \in V then s0 x else typ_fvar x.
  rewrite -(store_subst_ext s1 s0) => [ | ? Hx ]; last by rewrite /s1 /V mem_cat Hx.
  rewrite -(env_subst_ext s1 s0) => [ | ? Hx ]; last by rewrite /s1 /V !mem_cat Hx orbT.
  rewrite -(tysch_subst_ext s1 s0) => [ | ? Hx ]; last by rewrite /s1 /V !mem_cat Hx !orbT.
  rewrite (tysch_open_ext s' (typ_subst s1 \o s')) => [ | y _ /= ].
  - rewrite -typ_subst_open.
    apply: Ht => y.
    case: (Hs' y) => z ->.
    rewrite mem_cat negb_or => /andP [ _ ? ].
    by exists z.
  - case: (Hs' y) => z -> /=.
    by rewrite /s1 mem_cat negb_or => /andP [ /negbTE -> _ ].
Qed.

Lemma typed_subst_typ M G t T :
  typed M G t T ->
  forall s,
  typed (store_subst s M) (env_subst s G) t (typ_subst s T).
Proof.
  elim => {G t T}
    [ ? | ? ? ? T Hx | ? ? ? Hl | ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? Hv _ IHt1 _ IHt2
    | ? ? ? ? ? ? ? _ IHt1 _ IHt2 ] s0 /=; eauto.
  - rewrite typ_subst_open.
    apply /typed_var.
    by rewrite onth_map Hx.
  - apply /typed_loc.
    by rewrite onth_map Hl.
  - apply /typed_abs.
    rewrite -tysch_subst_of_typ.
    exact /IHt.
  - exact: typed_let_poly Hv (typed_subst_typ_avoids IHt1 s0) (IHt2 s0).
  - apply: typed_let_cov (typed_subst_typ_avoids IHt1 s0) (IHt2 s0).
    by rewrite tysch_bv_neg_subst.
Qed.
Hint Resolve typed_subst_typ : core.

(* A term typed at every renaming of the bound variables of T outside L is
   typed at every instance of T. *)
Lemma typed_open {M G t T} {L : seq nat} :
  (forall s, renaming_avoids s L -> typed M G t (tysch_open s T)) ->
  forall s, typed M G t (tysch_open s T).
Proof.
  move => Ht s.
  pose V := store_fv M ++ env_fv G ++ tysch_fv T ++ L.
  case: (instantiate_complete V T typ_fvar s) => [ ? Hx | σ Hσ ].
  { by rewrite /V !mem_cat Hx !orbT. }
  rewrite tysch_subst_fvar => ->.
  rewrite -(store_subst_fvar_eq σ M) => [ | ? Hx ]; last by apply: Hσ; rewrite /V mem_cat Hx.
  rewrite -(env_subst_fvar_eq σ G) => [ | ? Hx ]; last by apply: Hσ; rewrite /V !mem_cat Hx orbT.
  apply: typed_subst_typ. apply: Ht => y.
  case: (instantiate_fresh V y) => z -> Hz. exists z => //.
  apply: contra Hz => Hin. by rewrite /V !mem_cat Hin !orbT.
Qed.
