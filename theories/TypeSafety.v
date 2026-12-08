From HB Require Import structures.
From mathcomp Require Import boot.
From Stdlib Require Import Relation_Operators Operators_Properties.
Require Import Util Gensym Types TypeScheme Term Typing.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

(* The relaxed value restriction lacks subject reduction (Garrigue 2004), so
   type safety goes through an internal system over types with a bottom type,
   with subtyping and the plain value restriction, which has progress and
   preservation. The declarative system translates into it: a let that
   generalizes a term other than a value binds its instance at the bottom
   type, which is below every instance. *)


(* Types of the internal system: the types with a bottom type. *)
Inductive btyp : Set :=
  | btyp_unit
  | btyp_fvar (x : nat)
  | btyp_ref (T : btyp)
  | btyp_arrow (T1 T2 : btyp)
  | btyp_bot.

Scheme Equality for btyp.

Lemma btyp_eqP : Equality.axiom btyp_beq.
Proof. move => ? ?. apply: (iffP idP); [ exact: internal_btyp_dec_bl | exact: internal_btyp_dec_lb ]. Qed.

HB.instance Definition _ := hasDecEq.Build btyp btyp_eqP.

Fixpoint btyp_fv T : seq nat :=
  match T with
  | btyp_fvar x => [:: x]
  | btyp_ref T => btyp_fv T
  | btyp_arrow T1 T2 => btyp_fv T1 ++ btyp_fv T2
  | _ => [::]
  end.

Fixpoint btyp_subst s T :=
  match T with
  | btyp_unit => btyp_unit
  | btyp_fvar x => s x
  | btyp_ref T => btyp_ref (btyp_subst s T)
  | btyp_arrow T1 T2 => btyp_arrow (btyp_subst s T1) (btyp_subst s T2)
  | btyp_bot => btyp_bot
  end.

Lemma btyp_subst_fvar T : btyp_subst btyp_fvar T = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma btyp_subst_ext s s' T :
  { in btyp_fv T, s =1 s' } ->
  btyp_subst s T = btyp_subst s' T.
Proof.
  elim: T => //= [ ? | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - apply. by rewrite inE eqxx.
  - congr btyp_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hfv;
    apply /Hext; by rewrite mem_cat Hfv ?orbT.
Qed.

(* The types of the declarative system are those of the internal one. *)
Fixpoint btyp_of_typ T :=
  match T with
  | typ_unit => btyp_unit
  | typ_fvar x => btyp_fvar x
  | typ_ref T => btyp_ref (btyp_of_typ T)
  | typ_arrow T1 T2 => btyp_arrow (btyp_of_typ T1) (btyp_of_typ T2)
  end.

(* Type schemes of the internal system. *)
Inductive bsch : Set :=
  | bsch_unit
  | bsch_fvar (x : nat)
  | bsch_bvar (n : nat)
  | bsch_ref (T : bsch)
  | bsch_arrow (T1 T2 : bsch)
  | bsch_bot.

Scheme Equality for bsch.

Lemma bsch_eqP : Equality.axiom bsch_beq.
Proof. move => ? ?. apply: (iffP idP); [ exact: internal_bsch_dec_bl | exact: internal_bsch_dec_lb ]. Qed.

HB.instance Definition _ := hasDecEq.Build bsch bsch_eqP.

Fixpoint bsch_of_btyp T :=
  match T with
  | btyp_unit => bsch_unit
  | btyp_fvar x => bsch_fvar x
  | btyp_ref T => bsch_ref (bsch_of_btyp T)
  | btyp_arrow T1 T2 => bsch_arrow (bsch_of_btyp T1) (bsch_of_btyp T2)
  | btyp_bot => bsch_bot
  end.

Fixpoint bsch_fv T : seq nat :=
  match T with
  | bsch_fvar x => [:: x]
  | bsch_ref T => bsch_fv T
  | bsch_arrow T1 T2 => bsch_fv T1 ++ bsch_fv T2
  | _ => [::]
  end.

Fixpoint bsch_bv T : seq nat :=
  match T with
  | bsch_bvar n => [:: n]
  | bsch_ref T => bsch_bv T
  | bsch_arrow T1 T2 => bsch_bv T1 ++ bsch_bv T2
  | _ => [::]
  end.

Fixpoint bsch_subst s T :=
  match T with
  | bsch_unit => bsch_unit
  | bsch_fvar x => bsch_of_btyp (s x)
  | bsch_bvar n => bsch_bvar n
  | bsch_ref T => bsch_ref (bsch_subst s T)
  | bsch_arrow T1 T2 => bsch_arrow (bsch_subst s T1) (bsch_subst s T2)
  | bsch_bot => bsch_bot
  end.

Fixpoint bsch_open s T :=
  match T with
  | bsch_unit => btyp_unit
  | bsch_fvar x => btyp_fvar x
  | bsch_bvar n => s n
  | bsch_ref T => btyp_ref (bsch_open s T)
  | bsch_arrow T1 T2 => btyp_arrow (bsch_open s T1) (bsch_open s T2)
  | bsch_bot => btyp_bot
  end.

Notation brenaming_avoids s L := (forall x, exists2 y, s x = btyp_fvar y & is_true (y \notin L)).

Lemma bsch_subst_of_btyp s T : bsch_subst s (bsch_of_btyp T) = bsch_of_btyp (btyp_subst s T).
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma bsch_open_of_btyp s T : bsch_open s (bsch_of_btyp T) = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma bsch_subst_fvar T : bsch_subst btyp_fvar T = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma bsch_subst_ext s s' T :
  { in bsch_fv T, s =1 s' } ->
  bsch_subst s T = bsch_subst s' T.
Proof.
  elim: T => //= [ ? Hext | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - by rewrite Hext // inE eqxx.
  - congr bsch_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hfv;
    apply /Hext; by rewrite mem_cat Hfv ?orbT.
Qed.

Lemma bsch_open_ext s s' T :
  { in bsch_bv T, s =1 s' } ->
  bsch_open s T = bsch_open s' T.
Proof.
  elim: T => //= [ ? | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - apply. by rewrite inE eqxx.
  - congr btyp_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hin;
    apply /Hext; by rewrite mem_cat Hin ?orbT.
Qed.

Lemma btyp_subst_open s s' T :
  btyp_subst s (bsch_open s' T) = bsch_open (btyp_subst s \o s') (bsch_subst s T).
Proof. elim: T => //= [ ? | ? -> | ? -> ? -> ] //. by rewrite bsch_open_of_btyp. Qed.

Lemma bsch_instantiate_complete V T s s0 :
  {subset bsch_fv T <= V} ->
  exists2 s', {in V, s' =1 s} &
    bsch_open s0 (bsch_subst s T) = btyp_subst s' (bsch_open (btyp_of_typ \o instantiate V) T).
Proof.
  move => HT.
  exists (fun x => if x \in V then s x else s0 (x - gensym V)) => [ ? -> // | ].
  rewrite btyp_subst_open [in RHS](bsch_subst_ext _ s) => [ | ? /HT -> // ].
  apply /bsch_open_ext => ? _ /=.
  by rewrite (negbTE (fresh_notin _ _ _ (maximum_sup V))) addKn.
Qed.

Definition benv := seq bsch.

Definition benv_fv (G : benv) := flatten (map bsch_fv G).

Definition benv_subst s : benv -> benv := map (bsch_subst s).

Lemma benv_subst_ext s s' G :
  { in benv_fv G, s =1 s' } ->
  benv_subst s G = benv_subst s' G.
Proof.
  move => Hext. apply /eq_in_map => T ?. apply /bsch_subst_ext => ? ?.
  apply /Hext /flatten_mapP. by exists T.
Qed.

Lemma benv_subst_fvar_eq s G :
  { in benv_fv G, s =1 btyp_fvar } ->
  benv_subst s G = G.
Proof.
  move => /benv_subst_ext ->.
  rewrite /benv_subst map_id_in // => ? ?. exact: bsch_subst_fvar.
Qed.

Definition bstore_fv (M : seq btyp) := flatten (map btyp_fv M).

Definition bstore_subst s (M : seq btyp) := map (btyp_subst s) M.

Lemma bstore_subst_ext s s' M :
  { in bstore_fv M, s =1 s' } ->
  bstore_subst s M = bstore_subst s' M.
Proof.
  move => Hext. apply /eq_in_map => T ?. apply /btyp_subst_ext => ? ?.
  apply /Hext /flatten_mapP. by exists T.
Qed.

Lemma bstore_subst_fvar_eq s M :
  { in bstore_fv M, s =1 btyp_fvar } ->
  bstore_subst s M = M.
Proof.
  move => /bstore_subst_ext ->.
  rewrite /bstore_subst map_id_in // => ? ?. exact: btyp_subst_fvar.
Qed.

(* Subtyping: the bottom type is below every type, arrows are contravariant
   in their domain and covariant in their codomain, and references are
   invariant. *)
Inductive sub : btyp -> btyp -> Prop :=
  | sub_refl {T} : sub T T
  | sub_bot {T} : sub btyp_bot T
  | sub_arrow {T1 T2 T1' T2'} :
      sub T1' T1 -> sub T2 T2' -> sub (btyp_arrow T1 T2) (btyp_arrow T1' T2').
Hint Constructors sub : core.

Lemma sub_inv {T T'} : sub T T' ->
  [\/ T = btyp_bot, T' = T
    | exists T1 T2 T1' T2',
        [/\ T = btyp_arrow T1 T2, T' = btyp_arrow T1' T2', sub T1' T1 & sub T2 T2'] ].
Proof.
  case => [ ? | ? | T1 T2 T1' T2' ? ? ]; [ exact: Or32 | exact: Or31 | ].
  apply: Or33. by exists T1, T2, T1', T2'.
Qed.

Lemma sub_trans {T1 T2 T3} : sub T1 T2 -> sub T2 T3 -> sub T1 T3.
Proof.
  elim: T2 T1 T3 => [ | ? | ? _ | ? IHA ? IHB | ] ? ?
    /sub_inv [ -> // | -> // | [ ? [ ? [ ? [ ? [ -> E HA HB ] ] ] ] ] ] //.
  case: E HA HB => <- <- HA HB /sub_inv [ // | -> | [ ? [ ? [ ? [ ? [ E -> HA' HB' ] ] ] ] ] ]; first exact: sub_arrow.
  case: E HA' HB' => <- <- HA' HB'.
  exact: sub_arrow (IHA _ _ HA' HA) (IHB _ _ HB HB').
Qed.

Lemma sub_subst s {T T'} : sub T T' -> sub (btyp_subst s T) (btyp_subst s T').
Proof. elim => /=; eauto. Qed.

(* The internal system: the declarative system over the types with a bottom
   type, with a subsumption rule. *)
Inductive typed_rt (M : seq btyp) : benv -> trm -> btyp -> Prop :=
  | typed_rt_unit {G} :
      typed_rt M G trm_unit btyp_unit
  | typed_rt_var {G x s T} :
      onth G x = Some T ->
      typed_rt M G (trm_var x) (bsch_open s T)
  | typed_rt_loc {G l T} :
      onth M l = Some T ->
      typed_rt M G (trm_loc l) (btyp_ref T)
  | typed_rt_abs {G t T1 T2} :
      typed_rt M (bsch_of_btyp T1 :: G) t T2 ->
      typed_rt M G (trm_abs t) (btyp_arrow T1 T2)
  | typed_rt_app {G t1 t2 T1 T2} :
      typed_rt M G t1 (btyp_arrow T1 T2) ->
      typed_rt M G t2 T1 ->
      typed_rt M G (trm_app t1 t2) T2
  | typed_rt_ref {G t T} :
      typed_rt M G t T ->
      typed_rt M G (trm_ref t) (btyp_ref T)
  | typed_rt_deref {G t T} :
      typed_rt M G t (btyp_ref T) ->
      typed_rt M G (trm_deref t) T
  | typed_rt_update {G t1 t2 T} :
      typed_rt M G t1 (btyp_ref T) ->
      typed_rt M G t2 T ->
      typed_rt M G (trm_update t1 t2) btyp_unit
  | typed_rt_let_poly {L : seq nat} {G t1 t2 T1 T2} :
      value t1 ->
      (forall s, brenaming_avoids s L -> typed_rt M G t1 (bsch_open s T1)) ->
      typed_rt M (T1 :: G) t2 T2 ->
      typed_rt M G (trm_let t1 t2) T2
  | typed_rt_let_mono {G t1 t2 T1 T2} :
      typed_rt M G t1 T1 ->
      typed_rt M (bsch_of_btyp T1 :: G) t2 T2 ->
      typed_rt M G (trm_let t1 t2) T2
  | typed_rt_sub {G t T T'} :
      typed_rt M G t T ->
      sub T T' ->
      typed_rt M G t T'.
Hint Constructors typed_rt : core.

(* Inversion up to subtyping. *)
Lemma typed_rt_inv M G t T :
  typed_rt M G t T ->
  match t with
  | trm_unit => sub btyp_unit T
  | trm_var x => exists s T', onth G x = Some T' /\ sub (bsch_open s T') T
  | trm_loc l => exists2 T', sub (btyp_ref T') T & onth M l = Some T'
  | trm_abs t => exists T1 T2,
      sub (btyp_arrow T1 T2) T /\ typed_rt M (bsch_of_btyp T1 :: G) t T2
  | trm_app t1 t2 => exists2 T1, typed_rt M G t1 (btyp_arrow T1 T) & typed_rt M G t2 T1
  | trm_ref t => exists2 T', sub (btyp_ref T') T & typed_rt M G t T'
  | trm_deref t => exists2 T', typed_rt M G t (btyp_ref T') & sub T' T
  | trm_update t1 t2 => exists T',
      [/\ sub btyp_unit T, typed_rt M G t1 (btyp_ref T') & typed_rt M G t2 T']
  | trm_let t1 t2 =>
      if value t1 then
        exists (L : seq nat) T1,
          (forall s, brenaming_avoids s L -> typed_rt M G t1 (bsch_open s T1)) /\
          typed_rt M (T1 :: G) t2 T
      else exists T1, typed_rt M G t1 T1 /\ typed_rt M (bsch_of_btyp T1 :: G) t2 T
  end.
Proof.
  elim => {G t T} //= [ ? ? s T | ? ? T | ? ? T1 T2 | ? ? ? T1 | ? ? T | ? ? T | ? ? ? T
    | L ? ? ? T1 ? -> | ? t1 ? T1 | ? t T T' _ IH Hsub ].
  - by exists s, T.
  - by exists T.
  - by exists T1, T2.
  - by exists T1.
  - by exists T.
  - by exists T.
  - by exists T.
  - by exists L, T1.
  - case: (value t1); last by exists T1.
    exists [::], (bsch_of_btyp T1). split => // ? _.
    by rewrite bsch_open_of_btyp.
  - case: t IH => //= [ /sub_trans | ? [ ? [ ? [ ? /sub_trans ] ] ] | ? [ ? /sub_trans ]
      | ? [ ? [ ? [ /sub_trans ] ] ] | ? ? [ T1 ? ? ] | ? [ ? /sub_trans ] | ? [ ? ? /sub_trans ]
      | ? ? [ T0 [ /sub_trans Hu ? ? ] ] | t1 ? ]; eauto 6.
    + by exists T0; split; eauto.
    + case: (value t1) => [ [ L [ T1 [ ? ? ] ] ] | [ T1 [ ? ? ] ] ]; [ exists L, T1 | exists T1 ]; eauto.
Qed.

Lemma typed_rt_weaken_store {M G t T} :
  typed_rt M G t T -> forall M', store_ext M M' -> typed_rt M' G t T.
Proof. elim => {G t T}; eauto. Qed.

Lemma typed_rt_subst_typ M G t T :
  typed_rt M G t T ->
  forall s,
  typed_rt (bstore_subst s M) (benv_subst s G) t (btyp_subst s T).
Proof.
  elim => {G t T}
    [ ? | ? ? ? T Hx | ? ? ? Hl | ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | L G ? ? T1 ? ? _ IHt1 _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 | ? ? ? ? _ IHt Hsub ] s0 /=; eauto.
  - rewrite btyp_subst_open.
    apply /typed_rt_var.
    by rewrite onth_map Hx.
  - apply /typed_rt_loc.
    by rewrite onth_map Hl.
  - apply /typed_rt_abs.
    rewrite -bsch_subst_of_btyp.
    exact /IHt.
  - pose V := bstore_fv M ++ benv_fv G ++ bsch_fv T1.
    pose s1 x := if x \in V then s0 x else btyp_fvar x.
    apply /(typed_rt_let_poly _ (L := V ++ L)) => [ // | s' Hs' | ]; [ | exact /IHt2 ].
    rewrite -(bstore_subst_ext s1 s0) => [ | ? Hx ]; last by rewrite /s1 /V mem_cat Hx.
    rewrite -(benv_subst_ext s1 s0) => [ | ? Hx ]; last by rewrite /s1 /V !mem_cat Hx orbT.
    rewrite -(bsch_subst_ext s1 s0) => [ | ? Hx ]; last by rewrite /s1 /V !mem_cat Hx !orbT.
    rewrite (bsch_open_ext s' (btyp_subst s1 \o s')) => [ | y _ /= ].
    + rewrite -btyp_subst_open.
      apply: IHt1 => y.
      case: (Hs' y) => z ->.
      rewrite mem_cat negb_or => /andP [ _ ? ].
      by exists z.
    + case: (Hs' y) => z -> /=.
      by rewrite /s1 mem_cat negb_or => /andP [ /negbTE -> _ ].
  - apply /typed_rt_let_mono; eauto.
    rewrite -bsch_subst_of_btyp.
    exact /IHt2.
  - exact: typed_rt_sub (IHt s0) (sub_subst s0 Hsub).
Qed.

(* A term typed at every renaming of the bound variables of T outside L is
   typed at every instance of T. *)
Lemma typed_rt_open {M G t T} {L : seq nat} :
  (forall s, brenaming_avoids s L -> typed_rt M G t (bsch_open s T)) ->
  forall s, typed_rt M G t (bsch_open s T).
Proof.
  move => Ht s.
  pose V := bstore_fv M ++ benv_fv G ++ bsch_fv T ++ L.
  case: (bsch_instantiate_complete V T btyp_fvar s) => [ ? Hx | σ Hσ ].
  { by rewrite /V !mem_cat Hx !orbT. }
  rewrite bsch_subst_fvar => ->.
  rewrite -(bstore_subst_fvar_eq σ M) => [ | ? Hx ]; last by apply: Hσ; rewrite /V mem_cat Hx.
  rewrite -(benv_subst_fvar_eq σ G) => [ | ? Hx ]; last by apply: Hσ; rewrite /V !mem_cat Hx orbT.
  apply: typed_rt_subst_typ. apply: Ht => y.
  case: (instantiate_fresh V y) => z Hy Hz. exists z; first by rewrite /comp Hy.
  apply: contra Hz => Hin. by rewrite /V !mem_cat Hin !orbT.
Qed.

Lemma typed_rt_rename M G t T :
  typed_rt M G t T ->
  forall G' r,
  (forall x, onth G x = onth G' (r x)) ->
  typed_rt M G' (rename r t) T.
Proof.
  elim => {G t T}
    [ ? | ? ? ? ? ? | ? ? ? ? | ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 | ? ? ? ? _ ? ? ] /= ? ? Hr; eauto.
  - apply /typed_rt_var => //.
    by rewrite -Hr.
  - apply /typed_rt_abs; eauto.
    by apply /IHt => [ [ | ? ] ] /=.
  - apply /typed_rt_let_poly; eauto.
    + by rewrite value_rename.
    + by apply /IHt2 => [ [ | ? ] ] /=.
  - apply /typed_rt_let_mono; eauto.
    by apply /IHt2 => [ [ | ? ] ] /=.
Qed.

Lemma typed_rt_subst_up M G G' s T0 :
  ( forall x T, onth G x = Some T ->
    exists (L : seq _), forall s',
    brenaming_avoids s' L ->
    typed_rt M G' (s x) (bsch_open s' T) ) ->
  forall x T, onth (T0 :: G) x = Some T ->
    exists (L : seq _), forall s',
    brenaming_avoids s' L ->
    typed_rt M (T0 :: G') (up s x) (bsch_open s' T).
Proof.
  move => HG [ ? /= [ <- ] | ? ? /= /HG [ L ? ] ].
  - by exists [::] => ? _; apply /typed_rt_var.
  - exists L => ? ?. apply /typed_rt_rename; eauto.
Qed.

Lemma typed_rt_subst M G t T :
  typed_rt M G t T ->
  forall s G',
  ( forall x T, onth G x = Some T ->
    exists (L : seq _), forall s',
    brenaming_avoids s' L ->
    typed_rt M G' (s x) (bsch_open s' T) ) ->
  typed_rt M G' (subst s t) T.
Proof.
  elim => {G t T}
    [ ? | ? ? ? ? Hx | ? ? ? ? | ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | ? ? ? ? ? ? ? _ ? _ IHt2
    | ? ? ? ? ? _ ? _ IHt2 | ? ? ? ? _ ? ? ] /= ? ? HG; eauto.
  - by case: (HG _ _ Hx) => ? /typed_rt_open; apply.
  - apply /typed_rt_abs; eauto.
    exact /IHt /typed_rt_subst_up.
  - apply /typed_rt_let_poly; eauto.
    + exact /value_subst.
    + exact /IHt2 /typed_rt_subst_up.
  - apply /typed_rt_let_mono; eauto.
    exact /IHt2 /typed_rt_subst_up.
Qed.

Corollary typed_rt_subst_single {M G t t0 T T0} :
  typed_rt M (T0 :: G) t T ->
  forall (L : seq _),
  (forall s',
    brenaming_avoids s' L ->
    typed_rt M G t0 (bsch_open s' T0)) ->
  typed_rt M G (subst (scons t0 var) t) T.
Proof.
  move => /typed_rt_subst Hsubst ? ?.
  apply /Hsubst => [ [ ? /= [ <- ] | /= ? ? ? ] ]; [ eauto | by exists [::] => ? _; apply /typed_rt_var ].
Qed.

Notation store_typed M G H :=
  (size H = size M /\ forall i, typed_rt M G (nth trm_unit H i) (nth btyp_unit M i)).

Lemma preservation :
  forall H M G,
  store_typed M G H ->
  forall t H' t',
  cbv H t H' t' ->
  forall T,
  typed_rt M G t T ->
  exists M', [/\ typed_rt M' G t' T, store_ext M M' & store_typed M' G H'].
Proof.
  move => H M ? [ Hsize HH ] t H' t'.
  elim => {t H' t'}
    [ ? ? ? | ? ? ? ? ? IH | ? ? ? ? ? ? IH
    | ? ? | ? ? ? ? IH | ? ? Hl | ? ? ? ? IH
    | l ? ? | ? ? ? ? ? IH | ? ? ? ? ? ? IH
    | ? ? Hv | ? ? ? ? Hc IH ] ? /typed_rt_inv /=.
  - case => ? /typed_rt_inv [ ? [ ? [ ] ] ].
    move => /sub_inv [ // | [ <- <- ] Ht11 Hv | [ ? [ ? [ ? [ ? [ [ <- <- ] [ <- <- ] HT1 HT2 ] ] ] ] ] Ht11 Hv ];
      exists M; split => //.
    + apply /(typed_rt_subst_single Ht11 [::]) => ? _.
      by rewrite bsch_open_of_btyp.
    + apply: typed_rt_sub HT2.
      apply /(typed_rt_subst_single Ht11 [::]) => ? _.
      rewrite bsch_open_of_btyp. exact: typed_rt_sub HT1.
  - case => ? /IH [ M' [ Ht1' HM' ? ] ] Ht2.
    exists M'; split => //.
    exact: typed_rt_app Ht1' (typed_rt_weaken_store Ht2 _ HM').
  - case => ? Ht1 /IH [ M' [ Ht2' HM' ? ] ].
    exists M'; split => //.
    exact: typed_rt_app (typed_rt_weaken_store Ht1 _ HM') Ht2'.
  - case => T0 Hsub ?.
    have ? : store_ext M (rcons M T0).
    { move => ? ? Hx.
      by rewrite -cats1 onth_cat -onthTE Hx. }
    exists (rcons M T0); (do !split) => // [ | | ? ].
    + apply: typed_rt_sub Hsub. apply /typed_rt_loc.
      by rewrite -cats1 onth_cat Hsize ltnn subnn.
    + by rewrite !size_rcons Hsize.
    + rewrite !nth_rcons -Hsize.
      by case: ltngtP => // _; apply /(typed_rt_weaken_store (M := M)).
  - case => ? Hsub /IH [ M' [ ? ? ? ] ].
    exists M'; split => //. apply: typed_rt_sub Hsub. exact: typed_rt_ref.
  - case => ? /typed_rt_inv [ ? /sub_inv [ // | [ -> ] | [ ? [ ? [ ? [ ? [ ] ] ] ] ] ] ] //.
    move => /(onth_nth btyp_unit) <- Hsub.
    move: Hl => /(onth_nth trm_unit) <-.
    exists M; split => //. exact: typed_rt_sub Hsub.
  - case => ? /IH [ M' [ ? ? ? ] ] Hsub.
    exists M'; split => //. apply: typed_rt_sub Hsub. exact: typed_rt_deref.
  - case => ? [ Hsub /typed_rt_inv [ ? /sub_inv [ // | [ -> ] | [ ? [ ? [ ? [ ? [ ] ] ] ] ] ] HlM ] ? ] //.
    exists M; (do !split) => // [ | | l' ].
    + by apply: typed_rt_sub Hsub.
    + rewrite size_set_nth Hsize.
      apply /maxn_idPr.
      by rewrite -onthTE HlM.
    + rewrite nth_set_nth /=.
      case: (@eqP _ l' l) => [ -> | _ ] //.
      by move: HlM => /(onth_nth btyp_unit) ->.
  - case => ? [ Hsub /IH [ M' [ Ht1' HM' ? ] ] Ht2 ].
    exists M'; split => //. apply: typed_rt_sub Hsub.
    exact: typed_rt_update Ht1' (typed_rt_weaken_store Ht2 _ HM').
  - case => ? [ Hsub Ht1 /IH [ M' [ Ht2' HM' ? ] ] ].
    exists M'; split => //. apply: typed_rt_sub Hsub.
    exact: typed_rt_update (typed_rt_weaken_store Ht1 _ HM') Ht2'.
  - rewrite Hv => -[ L [ ? [ Ht1 Ht2 ] ] ].
    exists M; split => //.
    exact: typed_rt_subst_single Ht2 L Ht1.
  - rewrite (cbv_valueF Hc) => -[ ? [ /IH [ M' [ Ht1' HM' ? ] ] Ht2 ] ].
    exists M'; split => //.
    exact: typed_rt_let_mono Ht1' (typed_rt_weaken_store Ht2 _ HM').
Qed.

Lemma canonical_arrow : forall {v M T1 T2},
  value v ->
  typed_rt M [::] v (btyp_arrow T1 T2) ->
  exists t, v = trm_abs t.
Proof.
  case => // [ | ? | t ] ? ? ? _ /typed_rt_inv /=; last by exists t.
  - by move => /sub_inv [ | | [ ? [ ? [ ? [ ? [ ] ] ] ] ] ].
  - by case => ? /sub_inv [ | | [ ? [ ? [ ? [ ? [ ] ] ] ] ] ].
Qed.

Lemma canonical_ref : forall {v M T},
  value v ->
  typed_rt M [::] v (btyp_ref T) ->
  exists l, v = trm_loc l.
Proof.
  case => // [ | l | ? ] ? ? _ /typed_rt_inv /=.
  - by move => /sub_inv [ | | [ ? [ ? [ ? [ ? [ ] ] ] ] ] ].
  - by exists l.
  - by case => ? [ ? [ /sub_inv [ | | [ ? [ ? [ ? [ ? [ ? ] ] ] ] ] ] ] ].
Qed.

Lemma progress H M :
  store_typed M [::] H ->
  forall t T,
  typed_rt M [::] t T ->
  value t \/ exists H' t', cbv H t H' t'.
Proof.
  move => [ Hsize ? ] t.
  elim: t => [ | ? | ? | ? ? | ? IHt1 ? IHt2 | ? IHt | ? IHt | ? IHt1 ? IHt2 | ? IHt1 ? ? ]
    ? /typed_rt_inv /=; eauto.
  - by case => ? [ ? [ ] ]; rewrite onth0n.
  - case => ? Ht1 Ht2.
    move: (IHt1 _ Ht1) => [ /(canonical_arrow^~Ht1) [ ? -> ] | [ ? [ ? ? ] ] ]; eauto.
    move: (IHt2 _ Ht2) => [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case => ? _ /IHt [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case => ? Ht _.
    case: (IHt _ Ht) => [ /(canonical_ref^~Ht) [ l Hl ] | [ ? [ ? ? ] ] ]; last by eauto.
    move: Ht; rewrite Hl => /typed_rt_inv /= [ ? _ HlM ].
    right. exists H, (nth trm_unit H l). apply /cbv_deref.
    by rewrite onthE (nth_map trm_unit) // Hsize -onthTE HlM.
  - case => ? [ _ Ht1 Ht2 ].
    move: (IHt1 _ Ht1) => [ /(canonical_ref^~Ht1) [ l -> ] | [ ? [ ? ? ] ] ]; eauto.
    move: (IHt2 _ Ht2) => [ ? | [ ? [ ? ? ] ] ]; eauto.
  - case: ifP => [ ? _ | _ [ ? [ /IHt1 [ ? | [ ? [ ? ? ] ] ] _ ] ] ]; eauto.
Qed.

Lemma typed_rt_safety {c c'} :
  clos_refl_trans_1n _ (fun c c' => cbv c.1 c.2 c'.1 c'.2) c c' ->
  forall M T, store_typed M [::] c.1 -> typed_rt M [::] c.2 T ->
  value c'.2 \/ exists H t, cbv c'.1 c'.2 H t.
Proof.
  elim => [ ? ? ? HH /(progress _ _ HH) // | ? ? ? Hc _ IH ? ? HH ].
  move => /(preservation _ _ _ HH _ _ _ Hc) [ ? [ Ht' _ HH' ] ]. exact: IH HH' Ht'.
Qed.

(* The translation of the declarative system into the internal one. *)
Fixpoint bsch_of_tysch T :=
  match T with
  | tysch_unit => bsch_unit
  | tysch_fvar x => bsch_fvar x
  | tysch_bvar n => bsch_bvar n
  | tysch_ref T => bsch_ref (bsch_of_tysch T)
  | tysch_arrow T1 T2 => bsch_arrow (bsch_of_tysch T1) (bsch_of_tysch T2)
  end.

Lemma btyp_of_typ_open s T :
  btyp_of_typ (tysch_open s T) = bsch_open (btyp_of_typ \o s) (bsch_of_tysch T).
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma bsch_bv_of_tysch T : bsch_bv (bsch_of_tysch T) = tysch_bv T.
Proof. by elim: T => //= ? -> ? ->. Qed.

Notation bot_inst := (fun _ : nat => btyp_bot).

(* The instance at the bottom type is below every instance if no bound
   variable is dangerous. *)
Lemma sub_open_bot {T} s :
  nilp (tysch_bv_neg T) ->
  sub (bsch_open bot_inst (bsch_of_tysch T)) (bsch_open s (bsch_of_tysch T)).
Proof.
  elim: T => //= [ T _ /nilP HT | T1 _ ? IH2 ].
  - by rewrite (bsch_open_ext s bot_inst) // bsch_bv_of_tysch HT.
  - rewrite cat_nilp => /andP [ /nilP HT1 /IH2 ? ].
    apply: sub_arrow => //.
    by rewrite (bsch_open_ext s bot_inst) // bsch_bv_of_tysch HT1.
Qed.

(* Every instance of a scheme of the declarative system is above an instance
   of the corresponding one of the internal system. *)
Definition env_below (G : env) (G' : benv) :=
  forall x T, onth G x = Some T ->
  exists2 T', onth G' x = Some T' &
    forall s, exists s', sub (bsch_open s' T') (btyp_of_typ (tysch_open s T)).

Lemma env_below_cons G G' T T' :
  env_below G G' ->
  (forall s, exists s', sub (bsch_open s' T') (btyp_of_typ (tysch_open s T))) ->
  env_below (T :: G) (T' :: G').
Proof. move => HG HT [ ? /= [ <- ] | ? ? /HG ] /=; eauto. Qed.

Lemma env_below_cons_mono G G' T :
  env_below G G' -> env_below (tysch_of_typ T :: G) (bsch_of_btyp (btyp_of_typ T) :: G').
Proof.
  move => /env_below_cons. apply => ?. exists btyp_fvar.
  by rewrite bsch_open_of_btyp tysch_open_of_typ.
Qed.

(* A typing at every renaming of the declarative system gives one at every
   renaming of the internal system. *)
Lemma brenaming_of_renaming {L : seq nat} {P : btyp -> Prop} T :
  (forall s, renaming_avoids s L -> P (btyp_of_typ (tysch_open s T))) ->
  forall s, brenaming_avoids s L -> P (bsch_open s (bsch_of_tysch T)).
Proof.
  move => HP s Hs.
  pose r x := if s x is btyp_fvar y then typ_fvar y else typ_unit.
  rewrite (bsch_open_ext s (btyp_of_typ \o r)) => [ | x _ /= ].
  - rewrite -btyp_of_typ_open. apply: HP => x.
    case: (Hs x) => y Hx ?. exists y => //. by rewrite /r Hx.
  - case: (Hs x) => y Hx _. by rewrite /r Hx.
Qed.

Lemma typed_rt_of_typed {M G t T} :
  typed M G t T ->
  forall G', env_below G G' -> typed_rt (map btyp_of_typ M) G' t (btyp_of_typ T).
Proof.
  elim => {G t T}
    [ ? | ? ? s ? Hx | ? ? ? Hl | ? ? ? ? _ IHt
    | ? ? ? ? ? _ ? _ ? | ? ? ? _ ? | ? ? ? _ ?
    | ? ? ? ? _ ? _ ? | L ? ? ? ? ? ? _ IHt1 _ IHt2
    | ? ? ? ? T1 ? Hneg _ IHt1 _ IHt2 ] /= G' HG; eauto.
  - case: (HG _ _ Hx) => ? Hx' /(_ s) [ s' Hsub ].
    exact: typed_rt_sub (typed_rt_var _ (s := s') Hx') Hsub.
  - apply /typed_rt_loc.
    by rewrite onth_map Hl.
  - exact /typed_rt_abs /IHt /env_below_cons_mono.
  - apply: (typed_rt_let_poly _ (L := L)) => //.
    + exact: brenaming_of_renaming (fun s Hs => IHt1 s Hs _ HG).
    + apply /IHt2 /env_below_cons => // s. exists (btyp_of_typ \o s).
      by rewrite btyp_of_typ_open.
  - apply: (typed_rt_let_mono _ (T1 := bsch_open bot_inst (bsch_of_tysch T1))).
    + exact: typed_rt_open (brenaming_of_renaming _ (fun s Hs => IHt1 s Hs _ HG)) _.
    + apply /IHt2 /env_below_cons => // s. exists btyp_fvar.
      rewrite bsch_open_of_btyp btyp_of_typ_open.
      exact: sub_open_bot _ Hneg.
Qed.

(* A typed program reduces in any number of steps only to a value or to a
   term that reduces further. *)
Theorem type_safety t T H' t' :
  typed [::] [::] t T ->
  clos_refl_trans _ (fun c c' => cbv c.1 c.2 c'.1 c'.2) ([::], t) (H', t') ->
  value t' \/ exists H'' t'', cbv H' t' H'' t''.
Proof.
  move => /typed_rt_of_typed /(_ [::]) Ht Hc.
  apply: (typed_rt_safety (clos_rt_rt1n _ _ _ _ Hc) [::]); last apply: Ht.
  - split => // ?. by rewrite !nth_nil.
  - by move => ? ?; rewrite onth0n.
Qed.
