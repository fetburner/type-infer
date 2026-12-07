From mathcomp Require Import boot.
Require Import Util Gensym Types Term Typing.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Definition typ_gen {pT : predType nat} (L : pT) :=
  typ_subst (fun x => if x \in L then typ_fvar x else typ_bvar x).

(* Algorithm W threads the list of type variables in use. The proofs use
   gensym and instantiate only through gensym_fresh and instantiate_complete,
   as they use typ_unify only through its specification. *)
Fixpoint typing V G t :=
  match t with
  | trm_unit => Some (V, typ_fvar, typ_unit)
  | trm_var x =>
      omap
        (fun T => let T' := typ_open (typ_fvar \o instantiate V) T in (typ_fv T' ++ V, typ_fvar, T'))
        (onth G x)
  | trm_loc _ => None
  | trm_abs t =>
      let x := gensym V in
      omap
        (fun '(V1, s, T2) => (V1, s, typ_arrow (s x) T2))
        (typing (x :: V) (typ_fvar x :: G) t)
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
          let T1' := if value t1 then typ_gen (env_fv (env_subst s1 G)) T1 else T1 in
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

(* typing_sound needs unifiers that introduce no bound variables. Renaming a
   bound variable y in s gives another unifier, which factors through s, but
   substitutions never remove bound variables. *)
Lemma typ_bv_unify {T1 T2 s} :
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
  { by rewrite -!Hr // (typ_unify_sound Hunify). }
  rewrite Hunify => - [ <- ] [ ? /(_ (typ_fvar x)) /= Heq ].
  have : y \in typ_bv (typ_open r (s x)) by rewrite Heq typ_bv_subst Hy.
  rewrite typ_bv_open => /hasP [ n _ ]. rewrite /r /= inE.
  case: (@eqP _ n y) => [ _ | Hn /eqP ? ]; [ by rewrite ltn_eqF | by case: Hn ].
Qed.

(* The statement of typing_sound for one term. Each case of the induction is
   its own lemma, which takes the induction hypotheses as premises. *)
Notation sound_at t := (forall V V' G s T,
  typing V G t = Some (V', s, T) ->
  typed [::] (env_subst s G) t T /\ forall x, typ_closed (s x)).

Lemma typing_sound_unit : sound_at trm_unit.
Proof. by move => ? ? ? ? ? [ _ <- <- ]. Qed.

Lemma typing_sound_var x : sound_at (trm_var x).
Proof.
  move => ? ? G ? ? /=.
  case Hx: (onth G x) => [ ? | ] //= [ _ <- <- ].
  rewrite env_subst_fvar.
  split => [ | ? // ].
  by apply /typed_var.
Qed.

Lemma typing_sound_abs t (IHt : sound_at t) : sound_at (trm_abs t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing (gensym V :: V) (typ_fvar (gensym V) :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
  move: Htyping => /IHt [ ? ? ]. eauto.
Qed.

Lemma typing_sound_app t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_app t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing V1 (env_subst s1 G) t2) => [ [ [ V2 s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar (gensym V2)))) => [ s3 | ] //= -[ _ <- <- ].
  move: Htyping1 => /IHt1 [ ? Hs1bv ].
  move: Htyping2 => /IHt2 [ Htyped2 Hs2bv ].
  have Htyped1' : typed [::] (env_subst s2 (env_subst s1 G)) t1 (typ_subst s2 T1).
  { exact /(typed_subst_typ [::]). }
  have : forall x, typ_closed (s3 x) => [ ? x | Hs3bv ].
  { apply /negbTE /negP => /(typ_bv_unify Hunify) [ | /= ].
    - by rewrite (typed_closed Htyped1').
    - move: (typed_closed Htyped2 x).
      by rewrite mem_cat => ->. }
  split => [ | ? ].
  - rewrite -!env_subst_comp.
    apply /(typed_app _ (T1 := typ_subst s3 T2)).
    + move: (typ_unify_sound Hunify) => /= <-.
      apply /(typed_subst_typ [::]); eauto.
    + apply /(typed_subst_typ [::]); eauto.
  - exact: (typ_closed_subst (Hs1bv _) (fun _ => typ_closed_subst (Hs2bv _) Hs3bv)).
Qed.

Lemma typing_sound_ref t (IHt : sound_at t) : sound_at (trm_ref t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing V G t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
  move: Htyping => /IHt [ ? ? ]. eauto.
Qed.

Lemma typing_sound_deref t (IHt : sound_at t) : sound_at (trm_deref t).
Proof.
  move => V ? G ? ? /=.
  case Htyping: (typing V G t) => [ [ [ V1 ? ] T ] | ] //=.
  case Hunify: (typ_unify T (typ_ref (typ_fvar (gensym V1)))) => [ s2 | ] //= -[ _ <- <- ].
  move: Htyping => /IHt [ Htyped Hs1bv ].
  have : forall x, typ_closed (s2 x) => [ ? ? | Hs2bv ].
  { apply /negbTE /negP => /(typ_bv_unify Hunify) [ | // ].
    by rewrite (typed_closed Htyped). }
  split => [ | ? ].
  - rewrite -!env_subst_comp.
    apply /typed_deref.
    move: (typ_unify_sound Hunify) => /= <-.
    exact /(typed_subst_typ [::]).
  - exact: (typ_closed_subst (Hs1bv _) Hs2bv).
Qed.

Lemma typing_sound_update t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_update t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing V1 (env_subst s1 G) t2) => [ [ [ ? s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_ref T2)) => [ s3 | ] //= -[ _ <- <- ].
  move: Htyping1 => /IHt1 [ ? Hs1bv ].
  move: Htyping2 => /IHt2 [ Htyped2 Hs2bv ].
  have Htyped1' : typed [::] (env_subst s2 (env_subst s1 G)) t1 (typ_subst s2 T1).
  { exact /(typed_subst_typ [::]). }
  have : forall x, typ_closed (s3 x) => [ ? ? | Hs3bv ].
  { apply /negbTE /negP => /(typ_bv_unify Hunify) [ | /= ].
    - by rewrite (typed_closed Htyped1').
    - by rewrite (typed_closed Htyped2). }
  split => [ | ? ].
  - rewrite -!env_subst_comp.
    apply /(typed_update _ (T := typ_subst s3 T2));
    [ move: (typ_unify_sound Hunify) => /= <- | ];
    exact /(typed_subst_typ [::]).
  - exact: (typ_closed_subst (Hs1bv _) (fun _ => typ_closed_subst (Hs2bv _) Hs3bv)).
Qed.

Lemma typing_sound_let t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_let t1 t2).
Proof.
  move => V ? G ? ? /=.
  case Htyping1: (typing V G t1) => [ [ [ V1 s1 ] ? ] | ] //=.
  case Htyping2 : (typing V1 _ t2) => [ [ [ ? s2 ] ? ] | ] // -[ _ <- <- ].
  move: Htyping1 => /IHt1 [ Htyped1 Hclosed1 ].
  move: Htyping2 => /IHt2 [ Htyped2 Hclosed2 ].
  split => [ | ? ].
  - rewrite -env_subst_comp.
    move: Htyped2. case Hvalue : (value t1) => /= ?; last first.
    { apply /typed_let_mono; eauto.
      exact /(typed_subst_typ [::]). }
    (apply /(typed_let_poly _ (L := env_fv (env_subst s1 G))); eauto) => s Hs.
    rewrite typ_subst_comp typ_open_subst_distr => [ | ? ].
    { rewrite typ_open_bvar_eq => [ | ? ].
      - rewrite (env_subst_ext s2 (typ_open s \o (typ_subst s2 \o (fun x => if x \in env_fv (env_subst s1 G) then typ_fvar x else typ_bvar x)))) => [ | ? /= -> /= ].
        + apply /(typed_subst_typ [::]) => //= ?.
          apply /typ_closed_open => y.
          by case: (Hs y) => ? ->.
        + rewrite typ_open_bvar_eq => // ?.
          by rewrite Hclosed2.
      - by rewrite (typed_closed Htyped1). }
    by rewrite (typed_closed Htyped1).
  - exact: (typ_closed_subst (Hclosed1 _) Hclosed2).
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
  case Htyping: (typing (gensym V :: V) (typ_fvar (gensym V) :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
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
  { case: (value t1) => /= [ /typ_fv_subst_elim [ y ] | /HT1 // ].
    move: (y \in env_fv (env_subst s1 G)) => [ /= | // ].
    by rewrite inE => /eqP -> /HT1. }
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
  {in env_fv G, forall x, typ_closed (s x)} ->
  {subset env_fv G <= V} ->
  typed [::] (env_subst s G) t T ->
  exists V' s' s'' T', [/\ typing V G t = Some (V', s', T'),
    T = typ_subst s'' T'
    & forall x, x \in V -> s x = typ_subst s'' (s' x)]).

Lemma typing_complete_unit : complete_at trm_unit.
Proof.
  move => V ? s ? ? ? /typed_inv /= ->.
  by exists V, typ_fvar, s, typ_unit.
Qed.

Lemma typing_complete_var x : complete_at (trm_var x).
Proof.
  move => V G s ? Hclos HG /typed_inv /= [ s0 [ ? [ ] ] ].
  rewrite onth_map.
  case Hx: (onth G x) => [ T | ] //= [ <- ] _ ->.
  have HT : {subset typ_fv T <= env_fv G}.
  { move => ? /env_fv_intro. apply. apply /onthP. by exists x. }
  case: (instantiate_complete V T s s0) => [ ? /HT /HG // | ? /HT /Hclos // | s' Hs' -> ].
  exists (typ_fv (typ_open (typ_fvar \o instantiate V) T) ++ V), typ_fvar, s', (typ_open (typ_fvar \o instantiate V) T).
  (do !split) => ? /Hs' //.
Qed.

Lemma typing_complete_loc l : complete_at (trm_loc l).
Proof.
  by move => ? ? ? ? ? ? /typed_inv /= [ ? [ _ _ ] ]; rewrite onth0n.
Qed.

Lemma typing_complete_abs t (IHt : complete_at t) : complete_at (trm_abs t).
Proof.
  move => V G s ? Hclos HG /typed_inv /= [ T1 [ T2 [ -> ? ? ] ] ].
  move: (IHt (gensym V :: V) (typ_fvar (gensym V) :: G) (fun x => if x == gensym V then T1 else s x) T2) => /= [ ? /orP [ /eqP -> | Hin ] | ? /orP [ /eqP -> | /HG /gensym_sub // ] | | V1 [ s1 [ s' [ T' [ -> -> Hs1 ] ] ] ] ].
  { by rewrite eqxx. }
  { rewrite gensym_neq ?HG //. exact /Hclos /Hin. }
  { exact: mem_head. }
  { by rewrite eqxx -(env_subst_ext s) => // ? /HG /gensym_neq ->. }
  exists V1, s1, s', (typ_arrow (s1 (gensym V)) T').
  (do !split) => //= [ | ? Hx ].
  - by rewrite -Hs1 ?eqxx ?mem_head.
  - by rewrite -Hs1 ?(gensym_neq Hx) // inE Hx orbT.
Qed.

Lemma typing_complete_app t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_app t1 t2).
Proof.
  move => V G s T Hclos HG /typed_inv /= [ T1 ? ? ].
  move: (IHt1 V G s (typ_arrow T1 T)) => [ ] // V1 [ s1 [ s' [ T2' [ Htyping1 HT Hs ] ] ] ].
  case: (typing_fv Htyping1 HG) => Hs1fv HTfv.
  have HG1 := env_fv_subst_sub Hs1fv HG.
  rewrite Htyping1.
  move: (IHt2 V1 (env_subst s1 G) s' T1) => [ ? /env_fv_subst_elim [ x Hy ? ] | | | V2 [ s2 [ s'' [ T1' [ Htyping2 HT1 Hs' ] ] ] ] ] //.
  { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
  { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
  case: (typing_fv Htyping2 HG1) => Hs2fv HT1fv.
  rewrite Htyping2.
  move: (typ_unify_complete (typ_subst s2 T2') (typ_arrow T1' (typ_fvar (gensym V2))) (fun x => if x == gensym V2 then T else s'' x)) => [ | s3 [ Hunify [ s''' Hgen ] ] ] /=.
  { rewrite eqxx !(typ_subst_ext (fun x => if x == gensym V2 then T else s'' x) s'') => [ | ? /HT1fv /gensym_neq -> | ? /(typ_fv_subst_sub Hs2fv HTfv) /gensym_neq -> ] //.
    rewrite typ_subst_comp (typ_subst_ext (typ_subst s'' \o s2) s') => [ | ? /HTfv /Hs' -> // ].
    by rewrite -HT HT1. }
  rewrite Hunify.
  exists (gensym V2 :: V2), (typ_subst (typ_subst s3 \o s2) \o s1), s''', (s3 (gensym V2)).
  (do !split) => [ | ? Hx /= ].
  - by rewrite -(Hgen (typ_fvar (gensym V2))) /= eqxx.
  - rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ | ? /(Hs1fv _ Hx) /Hs' -> // ].
    rewrite -!typ_subst_comp -Hgen.
    by apply /typ_subst_ext => ? /(typ_fv_subst_sub Hs2fv (Hs1fv _ Hx)) /gensym_neq ->.
Qed.

Lemma typing_complete_ref t (IHt : complete_at t) : complete_at (trm_ref t).
Proof.
  move => V G s ? ? ? /typed_inv /= [ T0 -> ? ].
  move: (IHt V G s T0) => [ ] // V1 [ s1 [ s' [ T' [ -> HT0 ? ] ] ] ].
  exists V1, s1, s', (typ_ref T'); (do !split) => //=.
  by rewrite HT0.
Qed.

Lemma typing_complete_deref t (IHt : complete_at t) : complete_at (trm_deref t).
Proof.
  move => V G s T ? HG /typed_inv /= ?.
  move: (IHt V G s (typ_ref T)) => [ ] // V1 [ s1 [ s' [ T' [ Htyping ? Hs ] ] ] ].
  case: (typing_fv Htyping HG) => Hs1fv HTfv.
  rewrite Htyping.
  move: (typ_unify_complete T' (typ_ref (typ_fvar (gensym V1))) (fun x => if x == gensym V1 then T else s' x)) => [ /= | s2 [ Hunify [ s'' Hgen ] ] ].
  { by rewrite eqxx -(typ_subst_ext s') => // ? /HTfv /gensym_neq ->. }
  rewrite Hunify.
  exists (gensym V1 :: V1), (typ_subst s2 \o s1), s'', (s2 (gensym V1)).
  (do !split) => [ | ? Hx ].
  - by rewrite -(Hgen (typ_fvar (gensym V1))) /= eqxx.
  - rewrite Hs // -Hgen.
    by apply /typ_subst_ext => ? /(Hs1fv _ Hx) /gensym_neq ->.
Qed.

Lemma typing_complete_update t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_update t1 t2).
Proof.
  move => V G s ? Hclos HG /typed_inv /= [ T0 [ -> ? ? ] ].
  move: (IHt1 V G s (typ_ref T0)) => [ ] // V1 [ s1 [ s' [ T0' [ Htyping1 HT0 Hs ] ] ] ].
  case: (typing_fv Htyping1 HG) => Hs1fv HT0'fv.
  rewrite Htyping1.
  move: (IHt2 V1 (env_subst s1 G) s' T0) => [ ? /env_fv_subst_elim [ x Hy ? ] | ? /(env_fv_subst_sub Hs1fv HG) // | | V2 [ s2 [ s'' [ T1' [ -> HT1 Hs' ] ] ] ] ].
  { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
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
  move => V G s T Hclos HG /typed_inv /=.
  case: (value t1) => [ [ ? [ T1 [ Ht1 Ht2 ] ] ] | [ T1 [ Ht1 ? ] ] ]; last first.
  { move: (IHt1 V G s T1) => [ ] // V1 [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ].
    case: (typing_fv Htyping1 HG) => Hs1fv HT1'fv.
    rewrite Htyping1.
    move: (IHt2 V1 (T1' :: env_subst s1 G) s' T) =>
      /= [ ? /mem_catP [ Hy | /env_fv_subst_elim [ x Hy ? ] ] | ? /mem_catP [ /HT1'fv | /(env_fv_subst_sub Hs1fv HG) ] // | | V2 [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ].
    { apply: (typ_closed_subst_elim Hy). rewrite -HT. exact: typed_closed Ht1. }
    { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
    { by rewrite -HT env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
    exists V2, (typ_subst s2 \o s1), s'', T2'.
    (do !split) => //= ? Hx.
    by rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) ?typ_subst_comp => /= [ | ? /(Hs1fv _ Hx) /Hs' ]. }
  pose V' := env_fv (env_subst s G) ++ typ_fv T1.
  move: (IHt1 V G s (typ_open (typ_fvar \o instantiate V') T1)) => [ | | | V1 [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ] ] //.
  { by apply: (typed_open Ht1). }
  case: (instantiate_complete V' T1 typ_fvar typ_bvar) => [ ? Hx | // | σ Hσ ].
  { by rewrite /V' !mem_cat Hx orbT. }
  rewrite typ_subst_fvar typ_open_bvar HT => HT1.
  case: (typing_fv Htyping1 HG) => Hs1fv HTfv.
  case: (typing_sound Htyping1) => /typed_closed HT1'bv _.
  rewrite Htyping1.
  move: (IHt2 V1 (typ_subst (fun x => if x \in env_fv (env_subst s1 G) then typ_fvar x else typ_bvar x) T1' :: env_subst s1 G) s' T) =>
    /= [ ? /mem_catP [ /typ_fv_subst_elim [ x ] | /env_fv_subst_elim [ x Hy ? ] ] | ? /mem_catP [ /typ_fv_subst_elim [ y ] | /(env_fv_subst_sub Hs1fv HG) ] // | | V2 [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ] //.
  { case: (x \in env_fv (env_subst s1 G)) => //=; rewrite inE => /eqP <- Hx.
    apply: (typ_closed_subst_elim Hx). rewrite -HT. exact /typ_closed_open. }
  { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
  { move: (y \in env_fv (env_subst s1 G)) => [ /= | // ].
    by rewrite inE => /eqP -> /HTfv. }
  { apply /(typed_weaken_env Ht2) => [ [ ? /= [ <- ] | ? T0 ? ] /= ].
    - rewrite HT1.
      exists (typ_subst σ \o s', typ_subst s' (typ_gen (env_fv (env_subst s1 G)) T1')) => //.
      rewrite !typ_subst_comp typ_open_subst_distr => [ | ? ].
      + rewrite typ_open_bvar_eq => [ | ? ].
        { apply /typ_subst_ext => x Hx /=.
          rewrite fun_if /= fun_if /=.
          case Henv: (x \in env_fv (env_subst s1 G)) => //.
          rewrite typ_open_bvar_eq => [ | ? ].
          - rewrite typ_subst_fvar_eq => [ // | ? ? ].
            rewrite Hσ // /V' !mem_cat -(env_subst_ext (typ_subst s' \o s1)) => [ | ? /HG /Hs // ].
            by rewrite -env_subst_comp (env_fv_subst_intro _ _ x) // orbT.
          - have /(typ_closed_subst_elim Hx) -> // : typ_closed (typ_subst s' T1').
            rewrite -HT. exact /typ_closed_open. }
        by rewrite HT1'bv.
      + by rewrite HT1'bv.
    - rewrite env_subst_comp (env_subst_ext (typ_subst s' \o s1) s) => [ | ? /HG /Hs // ].
      exists (typ_bvar, T0) => //.
      by rewrite typ_open_bvar. }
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
