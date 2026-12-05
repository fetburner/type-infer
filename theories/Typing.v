From mathcomp Require Import boot.
Require Import Util Types Term.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Definition env := list typ.

Definition env_fv (G : env) := flatten (map typ_fv G).

Lemma env_fv_intro T x :
  x \in typ_fv T ->
  forall G, T \in G -> x \in env_fv G.
Proof. move => ? ? ?. apply /flatten_mapP. by exists T. Qed.

Definition env_subst s := map (typ_subst s).

Lemma env_subst_fvar G : env_subst typ_fvar G = G.
Proof.
  rewrite /env_subst map_id_in // => ? ?.
  by rewrite typ_subst_fvar.
Qed.

Lemma env_subst_ext s s' G
  (Hext : { in env_fv G, s =1 s' }) :
  env_subst s G = env_subst s' G.
Proof.
  apply /eq_in_map => ? ?.
  apply /typ_subst_ext => ? ?.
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
  exact /eq_map /typ_subst_comp.
Qed.

Lemma env_fv_subst_elim s x : forall G,
  x \in env_fv (env_subst s G) ->
  exists2 y, x \in typ_fv (s y) & y \in env_fv G.
Proof.
  move => ? /flatten_mapP [ ? /mapP [ T ? -> ] /typ_fv_subst_elim [ y ? ? ] ].
  exists y => //. exact: (env_fv_intro T).
Qed.

Lemma env_fv_subst_intro s x y : forall G,
  y \in env_fv G ->
  x \in typ_fv (s y) ->
  x \in env_fv (env_subst s G).
Proof.
  move => ? /flatten_mapP [ T ? Hy ] ?.
  apply: (env_fv_intro (typ_subst s T)); [ exact: (typ_fv_subst_intro Hy) | exact: map_f ].
Qed.


Inductive typed M : env -> trm -> typ -> Prop :=
  | typed_unit G :
      typed M G trm_unit typ_unit
  | typed_var G x s T :
      (forall d, nth d G x = T) ->
      (forall x, typ_bv (s x) =i pred0) ->
      typed M G (trm_var x) (typ_open s T)
  | typed_loc G l T :
      typ_bv T =i pred0 ->
      (forall d, nth d M l = T) ->
      typed M G (trm_loc l) (typ_ref T)
  | typed_abs G t T1 T2 :
      typ_bv T1 =i pred0 ->
      typed M (T1 :: G) t T2 ->
      typed M G (trm_abs t) (typ_arrow T1 T2)
  | typed_app G t1 t2 T1 T2 :
      typed M G t1 (typ_arrow T1 T2) ->
      typed M G t2 T1 ->
      typed M G (trm_app t1 t2) T2
  | typed_ref G t T :
      typed M G t T ->
      typed M G (trm_ref t) (typ_ref T)
  | typed_deref G t T :
      typed M G t (typ_ref T) ->
      typed M G (trm_deref t) T
  | typed_update G t1 t2 T :
      typed M G t1 (typ_ref T) ->
      typed M G t2 T ->
      typed M G (trm_update t1 t2) typ_unit
  | typed_let_poly (L : seq nat) G t1 t2 T1 T2 :
      value t1 ->
      (forall s,
        (forall x, exists2 y, s x = typ_fvar y & y \notin L) ->
        typed M G t1 (typ_open s T1)) ->
      typed M (T1 :: G) t2 T2 ->
      typed M G (trm_let t1 t2) T2
  | typed_let_mono G t1 t2 T1 T2 :
      typed M G t1 T1 ->
      typed M (T1 :: G) t2 T2 ->
      typed M G (trm_let t1 t2) T2.
Arguments typed_unit {M G}.
Arguments typed_var {M G x s T}.
Arguments typed_loc {M G l T}.
Arguments typed_abs {M G t T1 T2}.
Arguments typed_app {M G t1 t2 T1 T2}.
Arguments typed_ref {M G t T}.
Arguments typed_deref {M G t T}.
Arguments typed_update {M G t1 t2 T}.
Arguments typed_let_poly {M L G t1 t2 T1 T2}.
Arguments typed_let_mono {M G t1 t2 T1 T2}.
Hint Constructors typed : core.

Lemma typed_closed {M G t T} :
  typed M G t T ->
  typ_bv T =i pred0.
Proof.
  elim => {G t T} //=
    [ ? ? ? ? _ Hs | ? ? ? ? HT1 _ IHt | ? ? ? ? ? _ IHt1 _ _ ] n.
  - rewrite typ_bv_open.
    apply /negbTE /negP => /hasP [ ? ].
    by rewrite Hs inE.
  - move: (HT1 n) (IHt n).
    by rewrite /= mem_cat => -> ->.
  - move: (IHt1 n).
    rewrite /= mem_cat => /negbT.
    by rewrite negb_or => /andP [ ? ] /negbTE.
Qed.

Lemma typed_inv M G t T :
  typed M G t T ->
  match t with
  | trm_unit => T = typ_unit
  | trm_var x => exists s T',
      [/\ forall d, nth d G x = T', forall y, typ_bv (s y) =i pred0 & T = typ_open s T']
  | trm_loc l => exists T',
      [/\ T = typ_ref T', typ_bv T' =i pred0 & forall d, nth d M l = T']
  | trm_abs t => exists T1 T2,
      [/\ T = typ_arrow T1 T2, typ_bv T1 =i pred0 & typed M (T1 :: G) t T2]
  | trm_app t1 t2 => exists2 T1, typed M G t1 (typ_arrow T1 T) & typed M G t2 T1
  | trm_ref t => exists2 T', T = typ_ref T' & typed M G t T'
  | trm_deref t => typed M G t (typ_ref T)
  | trm_update t1 t2 => exists T',
      [/\ T = typ_unit, typed M G t1 (typ_ref T') & typed M G t2 T']
  | trm_let t1 t2 =>
      if value t1 then
        exists (L : seq nat) T1,
          (forall s,
            (forall x, exists2 y, s x = typ_fvar y & y \notin L) ->
            typed M G t1 (typ_open s T1)) /\
          typed M (T1 :: G) t2 T
      else exists T1, typed M G t1 T1 /\ typed M (T1 :: G) t2 T
  end.
Proof.
  case => {G t T} //= [ ? ? s T | ? ? T | ? ? T1 T2 | ? ? ? T1 | ? ? T | ? ? ? T
    | L ? ? ? T1 ? -> | ? t1 ? T1 ? Ht1 ? ].
  - by exists s, T.
  - by exists T.
  - by exists T1, T2.
  - by exists T1.
  - by exists T.
  - by exists T.
  - by exists L, T1.
  - case: (value t1); last by exists T1.
    exists [::], T1. split => // ? _.
    rewrite typ_open_bvar_eq => // ?.
    by rewrite (typed_closed Ht1).
Qed.

Lemma typed_weaken_up G G' T0 :
  (forall x T, (forall d, nth d G x = T) -> exists2 '(s, T'), (forall d, nth d G' x = T') & T = typ_open s T') ->
  (forall x T, (forall d, nth d (T0 :: G) x = T) -> exists2 '(s, T'), (forall d, nth d (T0 :: G') x = T') & T = typ_open s T').
Proof.
  move => ? [ T ? | ? ] /=; eauto.
  exists (typ_bvar, T) => //.
  by rewrite typ_open_bvar.
Qed.

Lemma typed_weaken {M G t T} :
  typed M G t T ->
  forall M' G',
  (forall x T, (forall d, nth d M x = T) -> (forall d, nth d M' x = T)) ->
  (forall x T, (forall d, nth d G x = T) -> exists2 '(s, T'), (forall d, nth d G' x = T') & T = typ_open s T') ->
  typed M' G' t T.
Proof.
  elim => {G t T}
    [ ? | ? ? ? ? Hnth Hs | ? ? ? ? ? | ? ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 ] /= ? ? ? HG'; eauto.
  - case: (HG' _ _ Hnth) => [ [ ? ? ] ? -> ].
    rewrite typ_open_comp.
    apply /typed_var => // ? ?.
    rewrite typ_bv_open.
    apply /negbTE /negP => /hasP [ ? ].
    by rewrite Hs inE.
  - apply /typed_abs => //.
    exact /IHt /typed_weaken_up.
  - apply /typed_let_poly; eauto.
    exact /IHt2 /typed_weaken_up.
  - apply /typed_let_mono; eauto.
    exact /IHt2 /typed_weaken_up.
Qed.

Corollary typed_weaken_env {M G t T} :
  typed M G t T ->
  forall G',
  (forall x T, (forall d, nth d G x = T) -> exists2 '(s, T'), (forall d, nth d G' x = T') & T = typ_open s T') ->
  typed M G' t T.
Proof.
  move => Htyped ?.
  exact /(typed_weaken Htyped).
Qed.

Corollary typed_weaken_store {M G t T} :
  typed M G t T ->
  forall M',
  (forall x T, (forall d, nth d M x = T) -> (forall d, nth d M' x = T)) ->
  typed M' G t T.
Proof.
  move => Htyped ? Hstore.
  apply /(typed_weaken Htyped _ _ Hstore) => ? T' ?.
  exists (typ_bvar, T') => //.
  by rewrite typ_open_bvar.
Qed.

Lemma typed_subst_typ M G t T :
  typed M G t T ->
  forall s,
  (forall x, typ_bv (s x) =i pred0) ->
  typed (env_subst s M) (env_subst s G) t (typ_subst s T).
Proof.
  elim => {G t T}
    [ ? | G x ? ? Hnth Hs | ? l ? HT Hnth | ? ? ? ? HT1 _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | L G ? ? T1 ? ? _ IHt1 _ IHt2
    | ? ? ? ? ? _ ? _ ? ] s0 Hclosed /=; eauto.
  - rewrite typ_subst_open_distr => [ | ? ? ? ].
    + apply /typed_var => [ ? | ? ? ].
      * case: (leqP (size G) x) => ?.
         { move: (Hnth (typ_fvar 0)).
           by rewrite -(Hnth (typ_bvar 0)) !nth_default // size_map. }
        by rewrite /env_subst (nth_map (typ_fvar 0)) // Hnth.
      * rewrite typ_bv_subst Hs.
        apply /negbTE /negP => /hasP [ ? ].
        by rewrite Hclosed.
    + by rewrite Hclosed.
  - apply /typed_loc => [ ? | ? ].
    + rewrite typ_bv_subst HT.
      apply /negbTE /negP => /hasP [ ? ].
      by rewrite Hclosed.
    + case: (leqP (size M) l) => ?.
      * move: (Hnth (typ_fvar 0)).
        by rewrite -(Hnth (typ_bvar 0)) !nth_default // size_map.
      * by rewrite /env_subst (nth_map (typ_fvar 0)) // Hnth.
  - apply /typed_abs => [ ? | ].
    + rewrite typ_bv_subst HT1.
      apply /negbTE /negP => /hasP [ ? ].
      by rewrite Hclosed.
    + exact /IHt.
  - apply /(typed_let_poly (L := env_fv M ++ env_fv G ++ typ_fv T1 ++ L)) => [ // | ? Hs' | ]; [ | exact /IHt2 ].
    rewrite -(typ_subst_ext (fun x => if (x \notin env_fv M) && (x \notin env_fv G) && (x \notin typ_fv T1) then typ_fvar x else s0 x)) => [ | ? -> /= ].
    + rewrite typ_open_subst_distr => [ | x ? ? ].
      { rewrite -(typ_subst_ext (fun x => if (x \notin env_fv M) && (x \notin env_fv G) && (x \notin typ_fv T1) then typ_fvar x else s0 x)) => [ | /= ? /typ_fv_open_elim [ -> /= | [ x [ ] ] ] ].
        - rewrite -!(env_subst_ext (fun x => if (x \notin env_fv M) && (x \notin env_fv G) && (x \notin typ_fv T1) then typ_fvar x else s0 x) s0) => [ | ? -> | ? -> // ].
          + apply /IHt1 => [ x | ? ? ].
            * case: (Hs' x) => ? ->.
              rewrite !mem_cat !negb_or => /andP [ ? /andP [ ? /andP [ ] ] ]. eauto.
            * by rewrite 3!fun_if Hclosed /= if_same.
          + by rewrite andbF.
        - rewrite andbF typ_open_bvar_eq => // ?.
          by rewrite Hclosed.
        - case: (Hs' x) => ? -> /=.
          rewrite !mem_cat !negb_or inE => /andP [ HM /andP [ HG /andP [ HT1 ? ] ] ] /eqP ->.
          by rewrite HM HG HT1. }
      case: (Hs' x) => ? [ -> /= ].
      rewrite !mem_cat !negb_or inE => /andP [ HM /andP [ HG /andP [ HT1 ? ] ] ] /eqP ->.
      by rewrite HM HG HT1.
    + by rewrite andbF.
Qed.
Hint Resolve typed_subst_typ : core.
