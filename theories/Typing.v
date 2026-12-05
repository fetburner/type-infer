From mathcomp Require Import boot.
Require Import Types Term.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Definition env := list typ.
Definition store := env.

Definition env_fv (G : env) := flatten (map typ_fv G).
Definition env_bv (G : env) := flatten (map typ_bv G).

Lemma env_fv_intro T x :
  x \in typ_fv T ->
  forall G, T \in G -> x \in env_fv G.
Proof. move => ? ? ?. apply /flatten_mapP. by exists T. Qed.

Lemma env_bv_intro T x :
  x \in typ_bv T ->
  forall G, T \in G -> x \in env_bv G.
Proof. move => ? ? ?. apply /flatten_mapP. by exists T. Qed.

Definition env_subst s := map (typ_subst s).
Definition env_open s := map (typ_open s).

Lemma env_subst_fvar G : env_subst typ_fvar G = G.
Proof.
  rewrite /env_subst map_id_in // => ? ?.
  by rewrite typ_subst_fvar.
Qed.

Lemma env_open_bvar G : env_open typ_bvar G = G.
Proof.
  rewrite /env_open map_id_in // => ? ?.
  by rewrite typ_open_bvar.
Qed.

Lemma env_subst_ext s s' G
  (Hext : { in env_fv G, s =1 s' }) :
  env_subst s G = env_subst s' G.
Proof.
  apply /eq_in_map => ? ?.
  apply /typ_subst_ext => ? ?.
  apply /Hext /env_fv_intro; eauto.
Qed.

Lemma env_open_ext s s' G
  (Hext : { in env_bv G, s =1 s' }) :
  env_open s G = env_open s' G.
Proof.
  apply /eq_in_map => ? ?.
  apply /typ_open_ext => ? ?.
  apply /Hext /env_bv_intro; eauto.
Qed.

Corollary env_subst_fvar_eq s G :
  { in env_fv G, s =1 typ_fvar } ->
  env_subst s G = G.
Proof.
  move => /env_subst_ext ->.
  exact /env_subst_fvar.
Qed.

Corollary env_open_bvar_eq s G :
  { in env_bv G, s =1 typ_bvar } ->
  env_open s G = G.
Proof.
  move => /env_open_ext ->.
  exact /env_open_bvar.
Qed.

Lemma env_subst_comp s s' G :
  env_subst s (env_subst s' G) = env_subst (typ_subst s \o s') G.
Proof.
  rewrite /env_subst -map_comp.
  exact /eq_map /typ_subst_comp.
Qed.

Lemma env_open_comp s s' G :
  env_open s (env_open s' G) = env_open (typ_open s \o s') G.
Proof.
  rewrite /env_open -map_comp.
  exact /eq_map /typ_open_comp.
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
  apply: (env_fv_intro (typ_subst s T)); [ exact: (typ_fv_subst_intro _ _ _ _ Hy) | exact: map_f ].
Qed.

Lemma env_bv_open s x : forall G,
  x \in env_bv (env_open s G) ->
  exists2 y, x \in typ_bv (s y) & y \in env_bv G.
Proof.
  move => ? /flatten_mapP [ ? /mapP [ T ? -> ] /typ_bv_open_elim [ y ? ? ] ].
  exists y => //. exact: (env_bv_intro T).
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
Hint Constructors typed.

Lemma typed_closed M G t T :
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

Lemma typed_weaken_up G G' T0 :
  (forall x T, (forall d, nth d G x = T) -> exists2 '(s, T'), (forall d, nth d G' x = T') & T = typ_open s T') ->
  (forall x T, (forall d, nth d (T0 :: G) x = T) -> exists2 '(s, T'), (forall d, nth d (T0 :: G') x = T') & T = typ_open s T').
Proof.
  move => ? [ T ? | ? ] /=; eauto.
  exists (typ_bvar, T) => //.
  by rewrite typ_open_bvar.
Qed.

Lemma typed_weaken M G t T :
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

Corollary typed_weaken_env M G t T :
  typed M G t T ->
  forall G',
  (forall x T, (forall d, nth d G x = T) -> exists2 '(s, T'), (forall d, nth d G' x = T') & T = typ_open s T') ->
  typed M G' t T.
Proof.
  move => Htyped ?.
  exact /(typed_weaken _ _ _ _ Htyped).
Qed.

Corollary typed_weaken_store M G t T :
  typed M G t T ->
  forall M',
  (forall x T, (forall d, nth d M x = T) -> (forall d, nth d M' x = T)) ->
  typed M' G t T.
Proof.
  move => Htyped ? Hstore.
  apply /(typed_weaken _ _ _ _ Htyped _ _ Hstore) => ? T' ?.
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
  - apply /(typed_let_poly _ (env_fv M ++ env_fv G ++ typ_fv T1 ++ L)) => [ // | ? Hs' | ]; [ | exact /IHt2 ].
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
Hint Resolve typed_subst_typ.

Definition maximum := foldr maxn 0.

Lemma maximum_sup : forall xs x, x \in xs -> x <= maximum xs.
Proof.
  elim => //= ? ? IH ?.
  rewrite in_cons => /orP [ /eqP <- | /IH ];
  rewrite leq_max ?leqnn // => ->.
  by rewrite orbT.
Qed.

Lemma fresh_notin k (xs : seq nat) y :
  (forall x, x \in xs -> x <= k) -> k.+1 + y \notin xs.
Proof. move => Hk. apply /negP => /Hk. by rewrite addSn ltnNge leq_addr. Qed.

Definition typ_gen {pT : predType nat} (L : pT) :=
  typ_subst (fun x => if x \in L then typ_fvar x else typ_bvar x).

Fixpoint typing n G t :=
  match t with
  | trm_unit => Some (n, typ_fvar, typ_unit)
  | trm_var x =>
      omap
        (fun T => ((n + maximum (typ_bv T)).+1, typ_fvar, typ_open (typ_fvar \o addn n) T))
        (nth None (map Some G) x)
  | trm_loc _ => None
  | trm_abs t =>
      omap
        (fun '(m, s, T2) => (m, s, typ_arrow (s n) T2))
        (typing n.+1 (typ_fvar n :: G) t)
  | trm_app t1 t2 =>
      match typing n G t1 with
      | None => None
      | Some (n1, s1, T1) =>
          match typing n1 (env_subst s1 G) t2 with
          | None => None
          | Some (n2, s2, T2) =>
              omap
                (fun s3 => (n2.+1, typ_subst (typ_subst s3 \o s2) \o s1, s3 n2))
                (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar n2)))
          end
      end
  | trm_ref t =>
      omap (fun '(m, s, T) => (m, s, typ_ref T)) (typing n G t)
  | trm_deref t =>
      match typing n G t with
      | None => None
      | Some (n1, s1, T) =>
          omap
            (fun 's2 => (n1.+1, typ_subst s2 \o s1, s2 n1))
            (typ_unify T (typ_ref (typ_fvar n1)))
      end
  | trm_update t1 t2 =>
      match typing n G t1 with
      | None => None
      | Some (n1, s1, T1) =>
          match typing n1 (env_subst s1 G) t2 with
          | None => None
          | Some (n2, s2, T2) =>
              omap
                (fun s3 => (n2, typ_subst (typ_subst s3 \o s2) \o s1, typ_unit))
                (typ_unify (typ_subst s2 T1) (typ_ref T2))
          end
      end
  | trm_let t1 t2 =>
      match typing n G t1 with
      | None => None
      | Some (n1, s1, T1) =>
          let T1' := if value t1 then typ_gen (env_fv (env_subst s1 G)) T1 else T1 in
          match typing n1 (T1' :: env_subst s1 G) t2 with
          | None => None
          | Some (n2, s2, T2) => Some (n2, typ_subst s2 \o s1, T2)
          end
      end
  end.

(* let f = fun x -> x in f f *)
Eval compute in (typing 0 [::] (trm_let (trm_abs (trm_var 0)) (trm_app (trm_var 0) (trm_var 0)))).
(* (fun f -> f f) (fun x -> x) *)
Eval compute in (typing 0 [::] (trm_app (trm_abs (trm_app (trm_var 0) (trm_var 0))) (trm_abs (trm_var 0)))).

(* typing_sound needs unifiers that introduce no bound variables. Renaming a
   bound variable y in s gives another unifier, which factors through s, but
   substitutions never remove bound variables. *)
Lemma typ_bv_unify T1 T2 s :
  typ_unify T1 T2 = Some s ->
  forall x y, y \in typ_bv (s x) -> y \in typ_bv T1 \/ y \in typ_bv T2.
Proof.
  move => Hunify x y Hy. apply /orP /negPn /negP => /norP [ HT1 HT2 ].
  pose r n := typ_bvar (if n == y then y.+1 else n).
  have Hr T : y \notin typ_bv T -> typ_open r (typ_subst s T) = typ_subst (typ_open r \o s) T.
  { move => HT. rewrite typ_open_subst_distr ?typ_open_bvar_eq // => n.
    rewrite /r. case: eqP => // -> /(negP HT) []. }
  have /typ_unify_complete [ ? [ ] ] :
    typ_subst (typ_open r \o s) T1 = typ_subst (typ_open r \o s) T2.
  { by rewrite -!Hr // (typ_unify_sound _ _ _ Hunify). }
  rewrite Hunify => - [ <- ] [ ? /(_ (typ_fvar x)) /= Heq ].
  have : y \in typ_bv (typ_open r (s x)) by rewrite Heq typ_bv_subst Hy.
  rewrite typ_bv_open => /hasP [ n _ ]. rewrite /r /= inE.
  case: (@eqP _ n y) => [ _ | Hn /eqP ? ]; [ by rewrite ltn_eqF | by case: Hn ].
Qed.

Theorem typing_sound : forall t n m G s T,
  typing n G t = Some (m, s, T) ->
  typed [::] (env_subst s G) t T /\ forall x, typ_bv (s x) =i pred0.
Proof.
  elim => /=
    [ ? ? ? ? ? [ _ <- <- ] //=
    | x ? ? G ? ?
    | //
    | t IHt n ? G ? ?
    | t1 IHt1 t2 IHt2 n ? G ? ?
    | t IHt n ? G ? ?
    | t IHt n ? G ? ?
    | t1 IHt1 t2 IHt2 n ? G ? ?
    | t1 IHt1 t2 IHt2 n ? G ? ? ].
  - case: (leqP (size G) x) => ?.
    + by rewrite nth_default // size_map.
    + rewrite (nth_map (typ_fvar 0)) // => /= -[ _ <- <- ].
      rewrite env_subst_fvar.
      split => [ | ? // ].
      apply /typed_var => // ?.
      exact /set_nth_default.
  - case Htyping: (typing n.+1 (typ_fvar n :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
    move: (IHt _ _ _ _ _ Htyping) => [ ? ? ]. eauto.
  - case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
    case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ n2 s2 ] T2 ] | ] //=.
    case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar n2))) => [ s3 | ] //= -[ _ <- <- ].
    case: (IHt1 _ _ _ _ _ Htyping1) => ? Hs1bv.
    case: (IHt2 _ _ _ _ _ Htyping2) => Htyped2 Hs2bv.
    have Htyped1' : typed [::] (env_subst s2 (env_subst s1 G)) t1 (typ_subst s2 T1).
    { exact /(typed_subst_typ [::]). }
    have : forall x, typ_bv (s3 x) =i pred0 => [ ? x | Hs3bv ].
    { apply /negbTE /negP => /(typ_bv_unify _ _ _ Hunify) [ | /= ].
      - by rewrite (typed_closed _ _ _ _ Htyped1').
      - move: (typed_closed _ _ _ _ Htyped2 x).
        by rewrite mem_cat => ->. }
    split => [ | ? ? ].
    + rewrite -!env_subst_comp.
      apply /(typed_app _ _ _ _ (typ_subst s3 T2)).
      * move: (typ_unify_sound _ _ _ Hunify) => /= <-.
        apply /(typed_subst_typ [::]); eauto.
      * apply /(typed_subst_typ [::]); eauto.
    + rewrite typ_bv_subst Hs1bv.
      apply /negbTE /negP => /hasP [ ? ? ].
      rewrite /= typ_bv_subst Hs2bv => /hasP [ ? ? ].
    by rewrite Hs3bv.
  - case Htyping: (typing n G t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
    case: (IHt _ _ _ _ _ Htyping). eauto.
  - case Htyping: (typing n G t) => [ [ [ n1 ? ] T ] | ] //=.
    case Hunify: (typ_unify T (typ_ref (typ_fvar n1))) => [ s2 | ] //= -[ _ <- <- ].
    case: (IHt _ _ _ _ _ Htyping) => Htyped Hs1bv.
    have : forall x, typ_bv (s2 x) =i pred0 => [ ? ? | Hs2bv ].
    { apply /negbTE /negP => /(typ_bv_unify _ _ _ Hunify) [ | // ].
      by rewrite (typed_closed _ _ _ _ Htyped). }
    split => [ | ? ? ].
    + rewrite -!env_subst_comp.
      apply /typed_deref.
      move: (typ_unify_sound _ _ _ Hunify) => /= <-.
      exact /(typed_subst_typ [::]).
    + rewrite typ_bv_subst Hs1bv.
      apply /negbTE /negP => /hasP [ ? ? ].
      by rewrite Hs2bv.
  - case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
    case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ ? s2 ] T2 ] | ] //=.
    case Hunify: (typ_unify (typ_subst s2 T1) (typ_ref T2)) => [ s3 | ] //= -[ _ <- <- ].
    case: (IHt1 _ _ _ _ _ Htyping1) => ? Hs1bv.
    case: (IHt2 _ _ _ _ _ Htyping2) => Htyped2 Hs2bv.
    have Htyped1' : typed [::] (env_subst s2 (env_subst s1 G)) t1 (typ_subst s2 T1).
    { exact /(typed_subst_typ [::]). }
    have : forall x, typ_bv (s3 x) =i pred0 => [ ? ? | Hs3bv ].
    { apply /negbTE /negP => /(typ_bv_unify _ _ _ Hunify) [ | /= ].
      - by rewrite (typed_closed _ _ _ _ Htyped1').
      - by rewrite (typed_closed _ _ _ _ Htyped2). }
    split => [ | ? ? ].
    + rewrite -!env_subst_comp.
      apply /(typed_update _ _ _ _ (typ_subst s3 T2));
      [ move: (typ_unify_sound _ _ _ Hunify) => /= <- | ];
      exact /(typed_subst_typ [::]).
    + rewrite typ_bv_subst Hs1bv.
      apply /negbTE /negP => /hasP [ ? ? ] /=.
      rewrite typ_bv_subst Hs2bv => /hasP [ ? ? ].
      by rewrite Hs3bv.
  - case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] ? ] | ] //=.
    case Htyping2 : (typing n1 _ t2) => [ [ [ ? s2 ] ? ] | ] // -[ _ <- <- ].
    case: (IHt1 _ _ _ _ _ Htyping1) => Htyped1 Hclosed1.
    case: (IHt2 _ _ _ _ _ Htyping2) => Htyped2 Hclosed2.
    split => [ | ? ? ].
    + rewrite -env_subst_comp.
      move: Htyped2. case Hvalue : (value t1) => /= ?; last first.
      { apply /typed_let_mono; eauto.
        exact /(typed_subst_typ [::]). }
      (apply /(typed_let_poly _ (env_fv (env_subst s1 G))); eauto) => s Hs.
      rewrite typ_subst_comp typ_open_subst_distr => [ | ? ].
      { rewrite typ_open_bvar_eq => [ | ? ].
        - rewrite (env_subst_ext s2 (typ_open s \o (typ_subst s2 \o (fun x => if x \in env_fv (env_subst s1 G) then typ_fvar x else typ_bvar x)))) => [ | ? /= -> /= ].
          + apply /(typed_subst_typ [::]) => //= ? ?.
            rewrite typ_bv_open.
            apply /negbTE /negP => /hasP [ y ].
            by case: (Hs y) => ? ->.
          + rewrite typ_open_bvar_eq => // ?.
            by rewrite Hclosed2.
        - by rewrite (typed_closed _ _ _ _ Htyped1). }
      by rewrite (typed_closed _ _ _ _ Htyped1).
    + rewrite typ_bv_subst Hclosed1.
      apply /negbTE /negP => /hasP [ ? ].
      by rewrite Hclosed2.
Qed.

Lemma typ_fv_subst_lt n m s T :
  (forall y, y < n -> forall x, x \in typ_fv (s y) -> x < m) ->
  (forall x, x \in typ_fv T -> x < n) ->
  forall x, x \in typ_fv (typ_subst s T) -> x < m.
Proof. move => Hs HT ? /typ_fv_subst_elim [ ? ? /HT ]. eauto. Qed.

Lemma env_fv_subst_lt n m s G :
  (forall y, y < n -> forall x, x \in typ_fv (s y) -> x < m) ->
  (forall x, x \in env_fv G -> x < n) ->
  forall x, x \in env_fv (env_subst s G) -> x < m.
Proof. move => Hs HG ? /env_fv_subst_elim [ ? ? /HG ]. eauto. Qed.

Lemma typ_unify_lt m T1 T2 s :
  typ_unify T1 T2 = Some s ->
  (forall x, x \in typ_fv T1 -> x < m) ->
  (forall x, x \in typ_fv T2 -> x < m) ->
  forall y, y < m -> forall x, x \in typ_fv (s y) -> x < m.
Proof. move => /typ_fv_unify Hs HT1 HT2 ? ? ? /Hs [ -> | [ /HT1 | /HT2 ] ] //. Qed.

Lemma typing_fv : forall t n m G s T,
  typing n G t = Some (m, s, T) ->
  (forall x, x \in env_fv G -> x < n) ->
  (forall y, y < n -> forall x, x \in typ_fv (s y) -> x < m) /\
  (forall x, x \in typ_fv T -> x < m).
Proof.
  elim => /=
    [ ? ? ? ? ? [ <- <- <- ]
    | x n ? G ? ?
    | //
    | t IHt n ? G ? ?
    | t1 IHt1 t2 IHt2 n ? G ? ?
    | t IHt n ? G ? ?
    | t IHt n ? G ? ?
    | t1 IHt1 t2 IHt2 n ? G ? ?
    | t1 IHt1 t2 IHt2 n ? G ? ? ].
  - split => // ? ? ?. by rewrite inE => /eqP ->.
  - case: (leqP (size G) x) => ?.
    + by rewrite nth_default // size_map.
    + rewrite (nth_map (typ_fvar 0)) // => /= -[ <- <- <- ] HG.
      split => [ ? ? ? | ? /typ_fv_open_elim [ ? | [ ? /= ] ] ].
      * rewrite inE => /eqP ->. exact /leqW /ltn_addr.
      * apply /leqW /ltn_addr /HG /(env_fv_intro (nth (typ_fvar 0) G x)) => //.
        exact /mem_nth.
      * rewrite inE => /eqP -> ?.
        by rewrite ltnS leq_add2l maximum_sup.
  - case Htyping: (typing n.+1 (typ_fvar n :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
    case: (IHt _ _ _ _ _ Htyping) => [ ? /orP [ /eqP -> | /HG /leqW ] // | Hs HT2 ].
    split => [ ? /leqW /Hs // | ? /mem_catP [ /(Hs _ (ltnSn _)) | /HT2 ] // ].
  - case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
    case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ n2 s2 ] T2 ] | ] //=.
    case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar n2))) => [ s3 | ] //= -[ <- <- <- ] HG.
    case: (IHt1 _ _ _ _ _ Htyping1 HG) => Hs1 HT1.
    case: (IHt2 _ _ _ _ _ Htyping2 (env_fv_subst_lt _ _ _ _ Hs1 HG)) => Hs2 HT2.
    have Hs3 : forall y, y < n2.+1 -> forall x, x \in typ_fv (s3 y) -> x < n2.+1.
    { apply: (typ_unify_lt _ _ _ _ Hunify) => [ ? /(typ_fv_subst_lt _ _ _ _ Hs2 HT1) /leqW // | ? ].
      by rewrite mem_cat inE => /orP [ /HT2 /leqW | /eqP -> ]. }
    split => [ ? /Hs1 | ]; last exact: Hs3.
    apply: typ_fv_subst_lt => ? /Hs2. apply: typ_fv_subst_lt => ? /leqW. exact: Hs3.
  - case Htyping: (typing n G t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
    exact: IHt Htyping HG.
  - case Htyping: (typing n G t) => [ [ [ n1 s1 ] T1 ] | ] //=.
    case Hunify: (typ_unify T1 (typ_ref (typ_fvar n1))) => [ s2 | ] //= -[ <- <- <- ] HG.
    case: (IHt _ _ _ _ _ Htyping HG) => Hs1 HT1.
    have Hs2 : forall y, y < n1.+1 -> forall x, x \in typ_fv (s2 y) -> x < n1.+1.
    { apply: (typ_unify_lt _ _ _ _ Hunify) => [ ? /HT1 /leqW | ? /orP [ /eqP -> | ] ] //. }
    split => [ ? /Hs1 | ]; last exact: Hs2.
    apply: typ_fv_subst_lt => ? /leqW. exact: Hs2.
  - case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
    case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ n2 s2 ] T2 ] | ] //=.
    case Hunify: (typ_unify (typ_subst s2 T1) (typ_ref T2)) => [ s3 | ] //= -[ <- <- <- ] HG.
    case: (IHt1 _ _ _ _ _ Htyping1 HG) => Hs1 HT1.
    case: (IHt2 _ _ _ _ _ Htyping2 (env_fv_subst_lt _ _ _ _ Hs1 HG)) => Hs2 HT2.
    split => // ? /Hs1.
    apply: typ_fv_subst_lt => ? /Hs2. apply: typ_fv_subst_lt.
    exact: (typ_unify_lt _ _ _ _ Hunify (typ_fv_subst_lt _ _ _ _ Hs2 HT1) HT2).
  - case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
    case Htyping2: (typing n1 _ t2) => [ [ [ n2 s2 ] T2 ] | ] // -[ <- <- <- ] HG.
    case: (IHt1 _ _ _ _ _ Htyping1 HG) => Hs1 HT1.
    case: (IHt2 _ _ _ _ _ Htyping2) => [ ? /mem_catP [ | /(env_fv_subst_lt _ _ _ _ Hs1 HG) // ] | Hs2 ? ].
    { case: (value t1) => /= [ /typ_fv_subst_elim [ y ] | /HT1 // ].
      move: (y \in env_fv (env_subst s1 G)) => [ /= | // ].
      by rewrite inE => /eqP -> /HT1. }
    split => // ? /Hs1. exact: typ_fv_subst_lt.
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
    by rewrite (typed_closed _ _ _ _ Ht1).
Qed.

Theorem typing_complete : forall t n G s T,
  {in env_fv G, forall x, typ_bv (s x) =i pred0} ->
  (forall x, x \in env_fv G -> x < n) ->
  typed [::] (env_subst s G) t T ->
  exists m s' s'' T', [/\ typing n G t = Some (m, s', T'),
    T = typ_subst s'' T'
    & forall x, x < n -> s x = typ_subst s'' (s' x)].
Proof.
  elim => /=
    [
    | x
    | ?
    | ? IHt
    | ? IHt1 ? IHt2
    | ? IHt
    | ? IHt
    | ? IHt1 ? IHt2
    | t1 IHt1 ? IHt2 ] n G s T Hclos HG /typed_inv /=.
  - move => ->.
    by exists n, typ_fvar, s, typ_unit.
  - case => s0 [ ? [ Hnth _ -> ] ].
    case: (leqP (size G) x) => ?.
    { move: (Hnth (typ_fvar 0)).
      by rewrite -(Hnth (typ_bvar 0)) !nth_default // size_map. }
    exists ((n + maximum (typ_bv (nth (typ_fvar 0) G x))).+1), typ_fvar, (fun x => if x < n then s x else s0 (x - n)), (typ_open (typ_fvar \o addn n) (nth (typ_fvar 0) G x)).
    (do !split) => [ | | ? /= -> // ].
    + by rewrite (nth_map (typ_fvar 0)).
    + rewrite -(Hnth (typ_fvar 0)) /env_subst (nth_map (typ_fvar 0)) // typ_subst_open_distr => [ | /= ? ? ? ].
      { rewrite (typ_subst_ext (fun x => if x < n then s x else s0 (x - n)) s) => [ | ? ? ].
        - apply /typ_open_ext => ? ? /=.
          by rewrite ltnNge leq_addr /= addKn.
        - by rewrite HG // (env_fv_intro (nth (typ_fvar 0) G x)) // mem_nth. }
      by rewrite HG ?Hclos // (env_fv_intro (nth (typ_fvar 0) G x)) // mem_nth.
  - case => ? [ _ _ Hnth ].
    move: (Hnth typ_unit).
    by rewrite -(Hnth (typ_fvar 0)) !nth_default.
  - case => T1 [ T2 [ -> ? ? ] ].
    move: (IHt n.+1 (typ_fvar n :: G) (fun x => if x < n then s x else T1) T2) => /= [ ? /orP [ /eqP -> | Hin ] | ? /orP [ /eqP -> | /HG /leqW // ] | | n1 [ s1 [ s' [ T' [ -> -> Hs1 ] ] ] ] ].
    { by rewrite ltnn. }
    { rewrite HG //. exact /Hclos /Hin. }
    { exact /leqnn. }
    { by rewrite ltnn -(env_subst_ext s) => // ? /HG ->. }
    exists n1, s1, s', (typ_arrow (s1 n) T').
    (do !split) => //= [ | ? Hlt ].
    + by rewrite -Hs1 // ltnn.
    + rewrite -Hs1 ?Hlt => //. exact /leqW.
  - case => T1 ? ?.
    move: (IHt1 n G s (typ_arrow T1 T)) => [ ] // n1 [ s1 [ s' [ T2' [ Htyping1 HT Hs ] ] ] ].
    case: (typing_fv _ _ _ _ _ _ Htyping1 HG) => Hs1fv HTfv.
    have HG1 := env_fv_subst_lt _ _ _ _ Hs1fv HG.
    rewrite Htyping1.
    move: (IHt2 n1 (env_subst s1 G) s' T1) => [ ? /env_fv_subst_elim [ x ? ? ] z | | | n2 [ s2 [ s'' [ T1' [ Htyping2 HT1 Hs' ] ] ] ] ] //.
    { apply /negbTE /negP => ?.
      have : z \in typ_bv (typ_subst s' (s1 x)).
      { apply /typ_bv_subst_intro_sub; eauto. }
      by rewrite -Hs ?Hclos ?HG. }
    { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
    case: (typing_fv _ _ _ _ _ _ Htyping2 HG1) => Hs2fv HT1fv.
    rewrite Htyping2.
    move: (typ_unify_complete (typ_subst s2 T2') (typ_arrow T1' (typ_fvar n2)) (fun x => if x < n2 then s'' x else T)) => [ | s3 [ Hunify [ s''' Hgen ] ] ] /=.
    { rewrite ltnn !(typ_subst_ext (fun x => if x < n2 then s'' x else T) s'') => [ | ? /HT1fv -> | ? /(typ_fv_subst_lt _ _ _ _ Hs2fv HTfv) -> ] //.
      rewrite typ_subst_comp (typ_subst_ext (typ_subst s'' \o s2) s') => [ | ? /HTfv /Hs' -> // ].
      by rewrite -HT HT1. }
    rewrite Hunify.
    exists n2.+1, (typ_subst (typ_subst s3 \o s2) \o s1), s''', (s3 n2).
    (do !split) => [ | ? Hx /= ].
    + by rewrite -(Hgen (typ_fvar n2)) /= ltnn.
    + rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ | ? /(Hs1fv _ Hx) /Hs' -> // ].
      rewrite -!typ_subst_comp -Hgen.
      by apply /typ_subst_ext => ? /(typ_fv_subst_lt _ _ _ _ Hs2fv (Hs1fv _ Hx)) ->.
  - case => T0 -> ?.
    move: (IHt n G s T0) => [ ] // n1 [ s1 [ s' [ T' [ -> HT0 ? ] ] ] ].
    exists n1, s1, s', (typ_ref T'); (do !split) => //=.
    by rewrite HT0.
  - move => ?.
    move: (IHt n G s (typ_ref T)) => [ ] // n1' [ s1 [ s' [ T' [ Htyping ? Hs ] ] ] ].
    case: (typing_fv _ _ _ _ _ _ Htyping HG) => Hs1fv HTfv.
    rewrite Htyping.
    move: (typ_unify_complete T' (typ_ref (typ_fvar n1')) (fun x => if x < n1' then s' x else T)) => [ /= | s2 [ Hunify [ s'' Hgen ] ] ].
    { by rewrite ltnn -(typ_subst_ext s') => // ? /HTfv ->. }
    rewrite Hunify.
    exists (n1'.+1), (typ_subst s2 \o s1), s'', (s2 n1').
    (do !split) => [ | ? Hlt ].
    + by rewrite -(Hgen (typ_fvar n1')) /= ltnn.
    + rewrite Hs // -Hgen.
      by apply /typ_subst_ext => ? /(Hs1fv _ Hlt) ->.
  - case => T0 [ -> ? ? ].
    move: (IHt1 n G s (typ_ref T0)) => [ ] // n1 [ s1 [ s' [ T0' [ Htyping1 HT0 Hs ] ] ] ].
    case: (typing_fv _ _ _ _ _ _ Htyping1 HG) => Hs1fv HT0'fv.
    rewrite Htyping1.
    move: (IHt2 n1 (env_subst s1 G) s' T0) => [ ? /env_fv_subst_elim [ x ? ? ] z | ? /(env_fv_subst_lt _ _ _ _ Hs1fv HG) // | | n2 [ s2 [ s'' [ T1' [ -> HT1 Hs' ] ] ] ] ].
    { apply /negbTE /negP => ?.
      have : z \in typ_bv (typ_subst s' (s1 x)).
      { apply /typ_bv_subst_intro_sub; eauto. }
      by rewrite -Hs ?Hclos ?HG. }
    { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
    move: (typ_unify_complete (typ_subst s2 T0') (typ_ref T1') s'') => [ /= | s3 [ Hunify [ s''' Hgen ] ] ].
    { by rewrite -HT1 typ_subst_comp -(typ_subst_ext s') -?HT0 => // ? /HT0'fv /Hs'. }
    rewrite Hunify.
    exists n2, (typ_subst (typ_subst s3 \o s2) \o s1), s''', typ_unit.
    (do !split) => ? Hx.
    rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ /= | ? /(Hs1fv _ Hx) /Hs' -> // ].
    by rewrite -!typ_subst_comp Hgen.
  - case: (value t1) => [ [ L [ T1 [ Ht1 Ht2 ] ] ] | [ T1 [ Ht1 ? ] ] ]; last first.
    { move: (IHt1 n G s T1) => [ ] // n1' [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ].
      case: (typing_fv _ _ _ _ _ _ Htyping1 HG) => Hs1fv HT1'fv.
      rewrite Htyping1.
      move: (IHt2 n1' (T1' :: env_subst s1 G) s' T) =>
        /= [ ? /mem_catP [ ? | /env_fv_subst_elim [ x ? ? ] ] z | ? /mem_catP [ /HT1'fv | /(env_fv_subst_lt _ _ _ _ Hs1fv HG) ] // | | n2' [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ].
      { apply /negbTE /negP => ?.
        have : z \in typ_bv (typ_subst s' T1').
        { apply /typ_bv_subst_intro_sub; eauto. }
        by rewrite -HT (typed_closed _ _ _ _ Ht1). }
      { apply /negbTE /negP => ?.
        have : z \in typ_bv (typ_subst s' (s1 x)).
        { apply /typ_bv_subst_intro_sub; eauto. }
        by rewrite -Hs ?Hclos ?HG. }
      { by rewrite -HT env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
      exists n2', (typ_subst s2 \o s1), s'', T2'.
      (do !split) => //= ? Hx.
      by rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) ?typ_subst_comp => /= [ | ? /(Hs1fv _ Hx) /Hs' ]. }
    move: (maximum (env_fv (env_subst s G) ++ typ_fv T1 ++ L)) (maximum_sup (env_fv (env_subst s G) ++ typ_fv T1 ++ L)) => k Hk.
    move: (IHt1 n G s (typ_open (typ_fvar \o addn k.+1) T1)) => [ | | | n1' [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ] ] //.
    { apply /Ht1 => x. apply: ex_intro2 => //. apply: fresh_notin => ? HinL.
      apply: Hk. by rewrite !mem_cat HinL !orbT. }
    case: (typing_fv _ _ _ _ _ _ Htyping1 HG) => Hs1fv HTfv.
    case: (typing_sound _ _ _ _ _ _ Htyping1) => /typed_closed HT1'bv _.
    rewrite Htyping1.
    move: (IHt2 n1' (typ_subst (fun x => if x \in env_fv (env_subst s1 G) then typ_fvar x else typ_bvar x) T1' :: env_subst s1 G) s' T) =>
      /= [ ? /mem_catP [ /typ_fv_subst_elim [ x ] | /env_fv_subst_elim [ x ? ? ] z ] | ? /mem_catP [ /typ_fv_subst_elim [ y ] | /(env_fv_subst_lt _ _ _ _ Hs1fv HG) ] // | | n2' [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ] //.
    { case: (x \in env_fv (env_subst s1 G)) => //=; rewrite inE => /eqP <- ? z.
      apply /negbTE /negP => ?.
      have : z \in typ_bv (typ_subst s' T1').
      { apply /typ_bv_subst_intro_sub; eauto. }
      by rewrite -HT => /typ_bv_open_elim [ ? ]. }
    { apply /negbTE /negP => ?.
      have : z \in typ_bv (typ_subst s' (s1 x)).
      { apply/ typ_bv_subst_intro_sub; eauto. }
      by rewrite -Hs ?Hclos ?HG. }
    { move: (y \in env_fv (env_subst s1 G)) => [ /= | // ].
      by rewrite inE => /eqP -> /HTfv. }
    { apply /(typed_weaken_env _ _ _ _ Ht2) => [ [ ? /(_ (typ_fvar 0)) <- | ? T0 ? ] /= ].
      - move: (congr1 (typ_subst (fun x => if x <= k then typ_fvar x else typ_bvar (x - k.+1))) HT).
        rewrite typ_subst_open_distr => [ | ? Hin ? ].
        + rewrite typ_subst_fvar_eq => [ | ? Hin ].
          { rewrite typ_open_bvar_eq => [ -> | ? ? /= ].
            - exists (typ_subst (fun x => if x <= k then typ_fvar x else typ_bvar (x - k.+1)) \o s', typ_subst s' (typ_gen (env_fv (env_subst s1 G)) T1')) => //.
              rewrite !typ_subst_comp typ_open_subst_distr => [ | ? ].
              + rewrite typ_open_bvar_eq => [ | ? ].
                { apply /typ_subst_ext => x ? /=.
                  rewrite fun_if /= fun_if /=.
                  case Henv: (x \in env_fv (env_subst s1 G)) => //.
                  rewrite typ_open_bvar_eq => [ | y ? ].
                  - rewrite typ_subst_fvar_eq => [ // | ? ? ].
                    rewrite Hk // !mem_cat -(env_subst_ext (typ_subst s' \o s1)) => [ | ? /HG /Hs // ].
                    by rewrite -env_subst_comp (env_fv_subst_intro _ _ x) // orbT.
                  - have : y \in typ_bv (typ_subst s' T1').
                    { apply /typ_bv_subst_intro_sub; eauto. }
                    by rewrite -HT => /typ_bv_open_elim [ ? ]. }
                by rewrite HT1'bv.
              + by rewrite HT1'bv.
            - by rewrite addSn ltnNge leq_addr /= subSS addKn. }
          by rewrite Hk // !mem_cat Hin orbT.
        + by rewrite Hk // !mem_cat Hin orbT.
      - rewrite env_subst_comp (env_subst_ext (typ_subst s' \o s1) s) => [ | ? /HG /Hs // ].
        exists (typ_bvar, T0) => //.
        by rewrite typ_open_bvar. }
    exists n2', (typ_subst s2 \o s1), s'', T2'.
    (do !split) => //= ? Hx.
    by rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) ?typ_subst_comp => /= [ | ? /(Hs1fv _ Hx) /Hs' ].
Qed.
