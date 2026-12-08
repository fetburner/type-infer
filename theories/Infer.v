From mathcomp Require Import boot.
Require Import Util Gensym Types TypeScheme Term Typing.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

(* Algorithm W threads the list of type variables in use. The proofs use
   gensym and instantiate only through gensym_fresh and instantiate_complete,
   as they use typ_unify only through its specification. *)
Fixpoint typing V G t :=
  match t with
  | trm_unit => Some (V, typ_fvar, typ_unit)
  | trm_var x =>
      omap
        (fun T => let T' := tysch_open (instantiate V) T in (typ_fv T' ++ V, typ_fvar, T'))
        (onth G x)
  | trm_loc _ => None
  | trm_abs t =>
      let x := gensym V in
      omap
        (fun '(V1, s, T2) => (V1, s, typ_arrow (s x) T2))
        (typing (x :: V) (tysch_fvar x :: G) t)
  | trm_app t1 t2 =>
      match typing V G t1 with
      | None => None
      | Some (V1, s1, T1) =>
          match typing V1 (env_subst s1 G) t2 with
          | None => None
          | Some (V2, s2, T2) =>
              let x := gensym V2 in
              omap
                (fun s3 => (x :: V2, typ_subst (typ_subst s3 \o s2) \o s1, s3 x))
                (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar x)))
          end
      end
  | trm_ref t =>
      omap (fun '(V1, s, T) => (V1, s, typ_ref T)) (typing V G t)
  | trm_deref t =>
      match typing V G t with
      | None => None
      | Some (V1, s1, T) =>
          let x := gensym V1 in
          omap
            (fun s2 => (x :: V1, typ_subst s2 \o s1, s2 x))
            (typ_unify T (typ_ref (typ_fvar x)))
      end
  | trm_update t1 t2 =>
      match typing V G t1 with
      | None => None
      | Some (V1, s1, T1) =>
          match typing V1 (env_subst s1 G) t2 with
          | None => None
          | Some (V2, s2, T2) =>
              omap
                (fun s3 => (V2, typ_subst (typ_subst s3 \o s2) \o s1, typ_unit))
                (typ_unify (typ_subst s2 T1) (typ_ref T2))
          end
      end
  | trm_let t1 t2 =>
      match typing V G t1 with
      | None => None
      | Some (V1, s1, T1) =>
          (* A term other than a value is generalized outside its dangerous
             variables too, as Garrigue's CovClose does. *)
          let L := env_fv (env_subst s1 G) ++ (if value t1 then [::] else typ_fv_neg T1) in
          let T1' := typ_gen L T1 in
          match typing V1 (T1' :: env_subst s1 G) t2 with
          | None => None
          | Some (V2, s2, T2) => Some (V2, typ_subst s2 \o s1, T2)
          end
      end
  end.

(* let f = fun x -> x in f f *)
Example typing_let_poly_id :
  omap (fun '(_, _, T) => T)
    (typing [::] [::] (trm_let (trm_abs (trm_var 0)) (trm_app (trm_var 0) (trm_var 0))))
  = Some (typ_arrow (typ_fvar 5) (typ_fvar 5)).
Proof. by []. Qed.

(* (fun f -> f f) (fun x -> x) *)
Example typing_self_app :
  typing [::] [::] (trm_app (trm_abs (trm_app (trm_var 0) (trm_var 0))) (trm_abs (trm_var 0))) = None.
Proof. by []. Qed.

(* raise : forall a, unit -> a |- let x = (fun y -> y) (raise ()) in x x
   x is generalized although its definition is not a value. *)
Example typing_let_relaxed :
  omap (fun '(_, _, T) => T)
    (typing [::] [:: tysch_arrow tysch_unit (tysch_bvar 0)]
      (trm_let (trm_app (trm_abs (trm_var 0)) (trm_app (trm_var 0) trm_unit))
        (trm_app (trm_var 0) (trm_var 0))))
  = Some (typ_fvar 13).
Proof. by []. Qed.

(* The statement of typing_sound for one term. Each case of the induction is
   its own lemma, which takes the induction hypotheses as premises. *)
Notation sound_at t := (forall V V' G s T,
  typing V G t = Some (V', s, T) ->
  typed [::] (env_subst s G) t T).

Lemma typing_sound_unit : sound_at trm_unit.
Proof. by move => ? ? ? ? ? [ _ <- <- ]. Qed.

Lemma typing_sound_var x : sound_at (trm_var x).
Proof.
  move => ? ? G ? ? /=.
  case Hx: (onth G x) => [ ? | ] //= [ _ <- <- ].
  rewrite env_subst_fvar.
  exact: typed_var.
Qed.

Lemma typing_sound_abs t (IHt : sound_at t) : sound_at (trm_abs t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing (gensym V :: V) (tysch_fvar (gensym V) :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
  move: Htyping => /IHt ?. exact: typed_abs.
Qed.

Lemma typing_sound_app t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_app t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing V1 (env_subst s1 G) t2) => [ [ [ V2 s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar (gensym V2)))) => [ s3 | ] //= -[ _ <- <- ].
  move: Htyping1 => /IHt1 /(typed_subst_typ [::]) /(_ s2) ?.
  move: Htyping2 => /IHt2 ?.
  rewrite -!env_subst_comp.
  apply /(typed_app _ (T1 := typ_subst s3 T2)).
  - move: (typ_unify_sound Hunify) => /= <-.
    exact /(typed_subst_typ [::]).
  - exact /(typed_subst_typ [::]).
Qed.

Lemma typing_sound_ref t (IHt : sound_at t) : sound_at (trm_ref t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing V G t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
  move: Htyping => /IHt ?. eauto.
Qed.

Lemma typing_sound_deref t (IHt : sound_at t) : sound_at (trm_deref t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing V G t) => [ [ [ V1 ? ] T ] | ] //=.
  case Hunify: (typ_unify T (typ_ref (typ_fvar (gensym V1)))) => [ s2 | ] //= -[ _ <- <- ].
  move: Htyping => /IHt ?.
  rewrite -!env_subst_comp.
  apply /typed_deref.
  move: (typ_unify_sound Hunify) => /= <-.
  exact /(typed_subst_typ [::]).
Qed.

Lemma typing_sound_update t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_update t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing V1 (env_subst s1 G) t2) => [ [ [ ? s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_ref T2)) => [ s3 | ] //= -[ _ <- <- ].
  move: Htyping1 => /IHt1 /(typed_subst_typ [::]) /(_ s2) ?.
  move: Htyping2 => /IHt2 ?.
  rewrite -!env_subst_comp.
  apply /(typed_update _ (T := typ_subst s3 T2));
  [ move: (typ_unify_sound Hunify) => /= <- | ];
  exact /(typed_subst_typ [::]).
Qed.

Lemma typing_sound_let t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_let t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2 : (typing V1 _ t2) => [ [ [ ? s2 ] ? ] | ] // -[ _ <- <- ].
  move: Htyping1 => /IHt1 ?.
  move: Htyping2 => /IHt2 /= Ht2.
  rewrite -env_subst_comp.
  set L := env_fv (env_subst s1 G) ++ _ in Ht2.
  have Ht1 : forall s, renaming_avoids s [::] ->
    typed [::] (env_subst s2 (env_subst s1 G)) t1 (tysch_open s (tysch_subst s2 (typ_gen L T1))).
  { move => s _.
    rewrite tysch_open_subst_gen (env_subst_ext s2 (fun x => if x \in L then s2 x else s x)) => [ | ? Hx ].
    - exact /(typed_subst_typ [::]).
    - by rewrite mem_cat Hx. }
  case Hvalue : (value t1); first exact: typed_let_poly Hvalue Ht1 Ht2.
  apply: typed_let_cov Ht1 Ht2.
  rewrite tysch_bv_neg_subst tysch_bv_neg_gen // => ? Hx.
  by rewrite /L Hvalue mem_cat Hx orbT.
Qed.

Theorem typing_sound t : sound_at t.
Proof.
  elim: t; [ exact: typing_sound_unit | exact: typing_sound_var | done
  | exact: typing_sound_abs | exact: typing_sound_app | exact: typing_sound_ref
  | exact: typing_sound_deref | exact: typing_sound_update | exact: typing_sound_let ].
Qed.
Arguments typing_sound {t V V' G s T}.

Lemma typ_fv_subst_sub {L L' : pred nat} {s T} :
  {in L, forall y, {subset typ_fv (s y) <= L'}} ->
  {subset typ_fv T <= L} ->
  {subset typ_fv (typ_subst s T) <= L'}.
Proof. move => Hs HT ? /typ_fv_subst_elim [ ? Hx /HT /Hs ]. exact. Qed.

Lemma env_fv_subst_sub {L L' : pred nat} {s G} :
  {in L, forall y, {subset typ_fv (s y) <= L'}} ->
  {subset env_fv G <= L} ->
  {subset env_fv (env_subst s G) <= L'}.
Proof. move => Hs HG ? /env_fv_subst_elim [ ? Hx /HG /Hs ]. exact. Qed.

Lemma typ_unify_sub {L : pred nat} {T1 T2 s} :
  typ_unify T1 T2 = Some s ->
  {subset typ_fv T1 <= L} ->
  {subset typ_fv T2 <= L} ->
  {in L, forall y, {subset typ_fv (s y) <= L}}.
Proof. move => /typ_fv_unify Hs HT1 HT2 ? ? ? /Hs [ -> | [ /HT1 | /HT2 ] ] //. Qed.

(* The statement of typing_fv for one term, proved case by case as sound_at
   is. *)
Notation fv_at t := (forall V V' G s T,
  typing V G t = Some (V', s, T) ->
  {subset env_fv G <= V} ->
  {in V, forall y, {subset typ_fv (s y) <= V'}} /\
  {subset typ_fv T <= V'}).

Lemma typing_fv_unit : fv_at trm_unit.
Proof.
  move => ? ? ? ? ? [ <- <- <- ].
  split => // ? ? ?. by rewrite inE => /eqP ->.
Qed.

Lemma typing_fv_var x : fv_at (trm_var x).
Proof.
  move => V ? G ? ? /=.
  case: (onth G x) => [ ? | ] //= [ <- <- <- ] HG.
  split => [ ? Hy ? | ? Hx ]; rewrite mem_cat ?Hx // inE => /eqP ->.
  by rewrite Hy orbT.
Qed.

Lemma typing_fv_abs t (IHt : fv_at t) : fv_at (trm_abs t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing (gensym V :: V) (tysch_fvar (gensym V) :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
  move: Htyping => /IHt [ ? /orP [ /eqP -> | /HG /gensym_sub // ] | Hs HT2 ]; first exact: mem_head.
  split => [ ? /gensym_sub /Hs // | ? /mem_catP [ /(Hs _ (mem_head _ _)) | /HT2 ] // ].
Qed.

Lemma typing_fv_app t1 (IHt1 : fv_at t1) t2 (IHt2 : fv_at t2) :
  fv_at (trm_app t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing V1 (env_subst s1 G) t2) => [ [ [ V2 s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar (gensym V2)))) => [ s3 | ] //= -[ <- <- <- ] HG.
  move: Htyping1 => /IHt1 /(_ HG) [ Hs1 HT1 ].
  move: Htyping2 => /IHt2 /(_ (env_fv_subst_sub Hs1 HG)) [ Hs2 HT2 ].
  have Hs3 : {in gensym V2 :: V2, forall y, {subset typ_fv (s3 y) <= gensym V2 :: V2}}.
  { apply: (typ_unify_sub Hunify) => [ ? /(typ_fv_subst_sub Hs2 HT1) /gensym_sub // | ? ].
    by rewrite mem_cat => /orP [ /HT2 /gensym_sub | /predU1P [ -> | // ] ]; rewrite ?mem_head. }
  split => [ ? /Hs1 | ]; last exact: Hs3 (mem_head _ _).
  apply: typ_fv_subst_sub => ? /Hs2. apply: typ_fv_subst_sub => ? /gensym_sub. exact: Hs3.
Qed.

Lemma typing_fv_ref t (IHt : fv_at t) : fv_at (trm_ref t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing V G t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
  by move: Htyping => /IHt /(_ HG).
Qed.

Lemma typing_fv_deref t (IHt : fv_at t) : fv_at (trm_deref t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing V G t) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Hunify: (typ_unify T1 (typ_ref (typ_fvar (gensym V1)))) => [ s2 | ] //= -[ <- <- <- ] HG.
  move: Htyping => /IHt /(_ HG) [ Hs1 HT1 ].
  have Hs2 : {in gensym V1 :: V1, forall y, {subset typ_fv (s2 y) <= gensym V1 :: V1}}.
  { apply: (typ_unify_sub Hunify) => [ ? /HT1 /gensym_sub // | ? /predU1P [ -> | // ] ].
    exact: mem_head. }
  split => [ ? /Hs1 | ]; last exact: Hs2 (mem_head _ _).
  apply: typ_fv_subst_sub => ? /gensym_sub. exact: Hs2.
Qed.

Lemma typing_fv_update t1 (IHt1 : fv_at t1) t2 (IHt2 : fv_at t2) :
  fv_at (trm_update t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing V1 (env_subst s1 G) t2) => [ [ [ ? s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_ref T2)) => [ s3 | ] //= -[ <- <- <- ] HG.
  move: Htyping1 => /IHt1 /(_ HG) [ Hs1 HT1 ].
  move: Htyping2 => /IHt2 /(_ (env_fv_subst_sub Hs1 HG)) [ Hs2 HT2 ].
  split => // ? /Hs1.
  apply: typ_fv_subst_sub => ? /Hs2. apply: typ_fv_subst_sub.
  exact: (typ_unify_sub Hunify (typ_fv_subst_sub Hs2 HT1) HT2).
Qed.

Lemma typing_fv_let t1 (IHt1 : fv_at t1) t2 (IHt2 : fv_at t2) :
  fv_at (trm_let t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] ? ] | ] //=.
  case Htyping2: (typing V1 _ t2) => [ [ [ ? s2 ] ? ] | ] // -[ <- <- <- ] HG.
  move: Htyping1 => /IHt1 /(_ HG) [ Hs1 HT1 ].
  move: Htyping2 => /IHt2 [ ? /mem_catP [ | /(env_fv_subst_sub Hs1 HG) // ] | Hs2 ? ].
  { move => /tysch_fv_gen. exact: HT1. }
  split => // ? /Hs1. exact: typ_fv_subst_sub.
Qed.

Lemma typing_fv t : fv_at t.
Proof.
  elim: t; [ exact: typing_fv_unit | exact: typing_fv_var | done
  | exact: typing_fv_abs | exact: typing_fv_app | exact: typing_fv_ref
  | exact: typing_fv_deref | exact: typing_fv_update | exact: typing_fv_let ].
Qed.
Arguments typing_fv {t V V' G s T}.

(* The statement of typing_complete for one term, proved case by case as
   sound_at is. *)
Notation complete_at t := (forall V G s T,
  {subset env_fv G <= V} ->
  typed [::] (env_subst s G) t T ->
  exists V' s' s'' T', [/\ typing V G t = Some (V', s', T'),
    T = typ_subst s'' T'
    & forall x, x \in V -> s x = typ_subst s'' (s' x)]).

Lemma typing_complete_unit : complete_at trm_unit.
Proof.
  move => V ? s ? ? /typed_inv /= ->.
  by exists V, typ_fvar, s, typ_unit.
Qed.

Lemma typing_complete_var x : complete_at (trm_var x).
Proof.
  move => V G s ? HG /typed_inv /= [ s0 [ ? [ ] ] ].
  rewrite onth_map.
  case Hx: (onth G x) => [ T | ] //= [ <- ] ->.
  have HT : {subset tysch_fv T <= env_fv G}.
  { move => ? /env_fv_intro. apply. apply /onthP. by exists x. }
  case: (instantiate_complete V T s s0) => [ ? /HT /HG // | s' Hs' -> ].
  exists (typ_fv (tysch_open (instantiate V) T) ++ V), typ_fvar, s', (tysch_open (instantiate V) T).
  (do !split) => ? /Hs' //.
Qed.

Lemma typing_complete_loc l : complete_at (trm_loc l).
Proof.
  by move => ? ? ? ? ? /typed_inv /= [ ? _ ]; rewrite onth0n.
Qed.

Lemma typing_complete_abs t (IHt : complete_at t) : complete_at (trm_abs t).
Proof.
  move => V G s ? HG /typed_inv /= [ T1 [ T2 [ -> ? ] ] ].
  move: (IHt (gensym V :: V) (tysch_fvar (gensym V) :: G) [eta s with gensym V |-> T1] T2) => /= [ ? /orP [ /eqP -> | /HG /gensym_sub // ] | | V1 [ s1 [ s' [ T' [ -> -> Hs1 ] ] ] ] ].
  { exact: mem_head. }
  { by rewrite eqxx -(env_subst_ext s) => // ? /= /HG /gensym_neq ->. }
  exists V1, s1, s', (typ_arrow (s1 (gensym V)) T').
  (do !split) => //= [ | ? Hx ].
  - by rewrite -Hs1 ?eqxx ?mem_head.
  - by rewrite -Hs1 ?(gensym_neq Hx) // inE Hx orbT.
Qed.

Lemma typing_complete_app t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_app t1 t2).
Proof.
  move => V G s T HG /typed_inv /= [ T1 ? ? ].
  move: (IHt1 V G s (typ_arrow T1 T)) => [ ] // V1 [ s1 [ s' [ T2' [ Htyping1 HT Hs ] ] ] ].
  case: (typing_fv Htyping1 HG) => Hs1fv HTfv.
  have HG1 := env_fv_subst_sub Hs1fv HG.
  rewrite Htyping1.
  move: (IHt2 V1 (env_subst s1 G) s' T1) => [ | | V2 [ s2 [ s'' [ T1' [ Htyping2 HT1 Hs' ] ] ] ] ] //.
  { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
  case: (typing_fv Htyping2 HG1) => Hs2fv HT1fv.
  rewrite Htyping2.
  move: (typ_unify_complete (typ_subst s2 T2') (typ_arrow T1' (typ_fvar (gensym V2))) [eta s'' with gensym V2 |-> T]) => [ | s3 [ Hunify [ s''' Hgen ] ] ] /=.
  { rewrite eqxx !(typ_subst_ext [eta s'' with gensym V2 |-> T] s'') => [ | ? /= /HT1fv /gensym_neq -> | ? /= /(typ_fv_subst_sub Hs2fv HTfv) /gensym_neq -> ] //.
    rewrite typ_subst_comp (typ_subst_ext (typ_subst s'' \o s2) s') => [ | ? /HTfv /Hs' -> // ].
    by rewrite -HT HT1. }
  rewrite Hunify.
  exists (gensym V2 :: V2), (typ_subst (typ_subst s3 \o s2) \o s1), s''', (s3 (gensym V2)).
  (do !split) => [ | ? Hx /= ].
  - by rewrite -(Hgen (typ_fvar (gensym V2))) /= eqxx.
  - rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ | ? /(Hs1fv _ Hx) /Hs' -> // ].
    rewrite -!typ_subst_comp -Hgen.
    by apply /typ_subst_ext => ? /= /(typ_fv_subst_sub Hs2fv (Hs1fv _ Hx)) /gensym_neq ->.
Qed.

Lemma typing_complete_ref t (IHt : complete_at t) : complete_at (trm_ref t).
Proof.
  move => V G s ? ? /typed_inv /= [ T0 -> ? ].
  move: (IHt V G s T0) => [ ] // V1 [ s1 [ s' [ T' [ -> HT0 ? ] ] ] ].
  exists V1, s1, s', (typ_ref T'); (do !split) => //=.
  by rewrite HT0.
Qed.

Lemma typing_complete_deref t (IHt : complete_at t) : complete_at (trm_deref t).
Proof.
  move => V G s T HG /typed_inv /= ?.
  move: (IHt V G s (typ_ref T)) => [ ] // V1 [ s1 [ s' [ T' [ Htyping ? Hs ] ] ] ].
  case: (typing_fv Htyping HG) => Hs1fv HTfv.
  rewrite Htyping.
  move: (typ_unify_complete T' (typ_ref (typ_fvar (gensym V1))) [eta s' with gensym V1 |-> T]) => [ /= | s2 [ Hunify [ s'' Hgen ] ] ].
  { by rewrite eqxx -(typ_subst_ext s') => // ? /= /HTfv /gensym_neq ->. }
  rewrite Hunify.
  exists (gensym V1 :: V1), (typ_subst s2 \o s1), s'', (s2 (gensym V1)).
  (do !split) => [ | ? Hx ].
  - by rewrite -(Hgen (typ_fvar (gensym V1))) /= eqxx.
  - rewrite Hs // -Hgen.
    by apply /typ_subst_ext => ? /= /(Hs1fv _ Hx) /gensym_neq ->.
Qed.

Lemma typing_complete_update t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_update t1 t2).
Proof.
  move => V G s ? HG /typed_inv /= [ T0 [ -> ? ? ] ].
  move: (IHt1 V G s (typ_ref T0)) => [ ] // V1 [ s1 [ s' [ T0' [ Htyping1 HT0 Hs ] ] ] ].
  case: (typing_fv Htyping1 HG) => Hs1fv HT0'fv.
  rewrite Htyping1.
  move: (IHt2 V1 (env_subst s1 G) s' T0) => [ ? /(env_fv_subst_sub Hs1fv HG) // | | V2 [ s2 [ s'' [ T1' [ -> HT1 Hs' ] ] ] ] ].
  { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
  move: (typ_unify_complete (typ_subst s2 T0') (typ_ref T1') s'') => [ /= | s3 [ Hunify [ s''' Hgen ] ] ].
  { by rewrite -HT1 typ_subst_comp -(typ_subst_ext s') -?HT0 => // ? /HT0'fv /Hs'. }
  rewrite Hunify.
  exists V2, (typ_subst (typ_subst s3 \o s2) \o s1), s''', typ_unit.
  (do !split) => ? Hx.
  rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ /= | ? /(Hs1fv _ Hx) /Hs' -> // ].
  by rewrite -!typ_subst_comp Hgen.
Qed.

Lemma typing_complete_let t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_let t1 t2).
Proof.
  move => V G s T HG /typed_inv /= [ ? [ T1 [ Hgen Ht1 Ht2 ] ] ].
  pose V' := env_fv (env_subst s G) ++ tysch_fv T1.
  move: (IHt1 V G s (tysch_open (instantiate V') T1)) => [ | | V1 [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ] ] //.
  { exact: (typed_open Ht1). }
  case: (typing_fv Htyping1 HG) => Hs1fv HTfv.
  rewrite Htyping1 /=.
  have Henv : env_subst s' (env_subst s1 G) = env_subst s G.
  { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
  set L := env_fv (env_subst s1 G) ++ _.
  (* s' sends the variables that W does not generalize to free variables of
     the instance. A dangerous one goes to dangerous variables, which are free
     in T1 since T1 has no dangerous bound variable. *)
  have HL : {in L, forall x, {subset typ_fv (s' x) <= V'}}.
  { move => x. rewrite mem_cat => /orP [ Hx y Hy | ].
    - by rewrite /V' mem_cat -Henv (env_fv_subst_intro _ _ x).
    - case: (value t1) Hgen => //= Hneg /(typ_fv_neg_subst s') Hx y /Hx.
      rewrite -HT => /(typ_fv_neg_open (instantiate_fresh V') Hneg) Hy.
      by rewrite /V' mem_cat Hy orbT. }
  move: (IHt2 V1 (typ_gen L T1' :: env_subst s1 G) s' T) =>
    /= [ ? /mem_catP [ /tysch_fv_gen /HTfv | /(env_fv_subst_sub Hs1fv HG) ] // | | V2 [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ].
  { apply /(typed_weaken_env Ht2) => [ [ ? /= [ <- ] | ? ? ] ] /=.
    - exists (tysch_subst s' (typ_gen L T1')) => // s0.
      case: (instantiate_complete V' T1 typ_fvar s0) => [ ? Hx | σ Hσ ].
      { by rewrite /V' mem_cat Hx orbT. }
      rewrite tysch_subst_fvar HT typ_subst_comp => ->.
      exists (typ_subst σ \o s').
      rewrite tysch_open_subst_gen.
      apply /typ_subst_ext => x _ /=.
      case: ifP => // /HL Hx.
      apply /typ_subst_fvar_eq => ? /Hx. exact: Hσ.
    - rewrite Henv. eauto. }
  exists V2, (typ_subst s2 \o s1), s'', T2'.
  (do !split) => //= ? Hx.
  by rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) ?typ_subst_comp => /= [ | ? /(Hs1fv _ Hx) /Hs' ].
Qed.

Theorem typing_complete t : complete_at t.
Proof.
  elim: t; [ exact: typing_complete_unit | exact: typing_complete_var
  | exact: typing_complete_loc | exact: typing_complete_abs | exact: typing_complete_app
  | exact: typing_complete_ref | exact: typing_complete_deref
  | exact: typing_complete_update | exact: typing_complete_let ].
Qed.
