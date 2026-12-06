From mathcomp Require Import boot.
Require Import Util Types Term Typing.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Definition typ_gen {pT : predType nat} (L : pT) :=
  typ_subst (fun x => if x \in L then typ_fvar x else typ_bvar x).

Fixpoint typing n G t :=
  match t with
  | trm_unit => Some (n, typ_fvar, typ_unit)
  | trm_var x =>
      omap
        (fun T => ((n + maximum (typ_bv T)).+1, typ_fvar, typ_open (typ_fvar \o addn n) T))
        (onth G x)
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
Example typing_let_poly_id :
  omap (fun '(_, _, T) => T)
    (typing 0 [::] (trm_let (trm_abs (trm_var 0)) (trm_app (trm_var 0) (trm_var 0))))
  = Some (typ_arrow (typ_fvar 3) (typ_fvar 3)).
Proof. by []. Qed.

(* (fun f -> f f) (fun x -> x) *)
Example typing_self_app :
  typing 0 [::] (trm_app (trm_abs (trm_app (trm_var 0) (trm_var 0))) (trm_abs (trm_var 0))) = None.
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
Notation sound_at t := (forall n m G s T,
  typing n G t = Some (m, s, T) ->
  typed [::] (env_subst s G) t T /\ forall x, typ_closed (s x)).

Lemma typing_sound_unit : sound_at trm_unit.
Proof. by move => ? ? ? ? ? [ _ <- <- ]. Qed.

Lemma typing_sound_var x : sound_at (trm_var x).
Proof.
  move => ? ? G ? ? /=.
  case Hx: (onth G x) => [ ? | ] //= [ _ <- <- ].
  rewrite env_subst_fvar.
  split => [ | ? // ].
  apply /typed_var => // ?.
  exact: onth_nth Hx.
Qed.

Lemma typing_sound_abs t (IHt : sound_at t) : sound_at (trm_abs t).
Proof.
  move => n ? G ? ? /=.
  case Htyping: (typing n.+1 (typ_fvar n :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
  move: Htyping => /IHt [ ? ? ]. eauto.
Qed.

Lemma typing_sound_app t1 (IHt1 : sound_at t1) t2 (IHt2 : sound_at t2) :
  sound_at (trm_app t1 t2).
Proof.
  move => n ? G ? ? /=.
  case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ n2 s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar n2))) => [ s3 | ] //= -[ _ <- <- ].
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
  move => n ? G ? ? /=.
  case Htyping: (typing n G t) => [ [ [ ? ? ] ? ] | ] //= -[ _ <- <- ].
  move: Htyping => /IHt [ ? ? ]. eauto.
Qed.

Lemma typing_sound_deref t (IHt : sound_at t) : sound_at (trm_deref t).
Proof.
  move => n ? G ? ? /=.
  case Htyping: (typing n G t) => [ [ [ n1 ? ] T ] | ] //=.
  case Hunify: (typ_unify T (typ_ref (typ_fvar n1))) => [ s2 | ] //= -[ _ <- <- ].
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
  move => n ? G ? ? /=.
  case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ ? s2 ] T2 ] | ] //=.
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
  move => n ? G ? ? /=.
  case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] ? ] | ] //=.
  case Htyping2 : (typing n1 _ t2) => [ [ [ ? s2 ] ? ] | ] // -[ _ <- <- ].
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
Arguments typing_sound {t n m G s T}.

Lemma typ_fv_subst_lt {n m s T} :
  (forall y, y < n -> forall x, x \in typ_fv (s y) -> x < m) ->
  (forall x, x \in typ_fv T -> x < n) ->
  forall x, x \in typ_fv (typ_subst s T) -> x < m.
Proof. move => Hs HT ? /typ_fv_subst_elim [ ? ? /HT ]. eauto. Qed.

Lemma env_fv_subst_lt {n m s G} :
  (forall y, y < n -> forall x, x \in typ_fv (s y) -> x < m) ->
  (forall x, x \in env_fv G -> x < n) ->
  forall x, x \in env_fv (env_subst s G) -> x < m.
Proof. move => Hs HG ? /env_fv_subst_elim [ ? ? /HG ]. eauto. Qed.

Lemma typ_unify_lt {m T1 T2 s} :
  typ_unify T1 T2 = Some s ->
  (forall x, x \in typ_fv T1 -> x < m) ->
  (forall x, x \in typ_fv T2 -> x < m) ->
  forall y, y < m -> forall x, x \in typ_fv (s y) -> x < m.
Proof. move => /typ_fv_unify Hs HT1 HT2 ? ? ? /Hs [ -> | [ /HT1 | /HT2 ] ] //. Qed.

(* The statement of typing_fv for one term, proved case by case as sound_at
   is. *)
Notation fv_at t := (forall n m G s T,
  typing n G t = Some (m, s, T) ->
  (forall x, x \in env_fv G -> x < n) ->
  (forall y, y < n -> forall x, x \in typ_fv (s y) -> x < m) /\
  (forall x, x \in typ_fv T -> x < m)).

Lemma typing_fv_unit : fv_at trm_unit.
Proof.
  move => ? ? ? ? ? [ <- <- <- ].
  split => // ? ? ?. by rewrite inE => /eqP ->.
Qed.

Lemma typing_fv_var x : fv_at (trm_var x).
Proof.
  move => ? ? G ? ? /=.
  case Hx: (onth G x) => [ T | ] //= [ <- <- <- ] HG.
  split => [ ? ? ? | ? /typ_fv_open_elim [ ? | [ ? /= ] ] ].
  - rewrite inE => /eqP ->. exact /leqW /ltn_addr.
  - apply /leqW /ltn_addr /HG /(env_fv_intro T) => //.
    apply /onthP. by exists x.
  - rewrite inE => /eqP -> ?.
    by rewrite ltnS leq_add2l maximum_sup.
Qed.

Lemma typing_fv_abs t (IHt : fv_at t) : fv_at (trm_abs t).
Proof.
  move => n ? G ? ? /=.
  case Htyping: (typing n.+1 (typ_fvar n :: G) t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
  move: Htyping => /IHt [ ? /orP [ /eqP -> | /HG /leqW ] // | Hs HT2 ].
  split => [ ? /leqW /Hs // | ? /mem_catP [ /(Hs _ (ltnSn _)) | /HT2 ] // ].
Qed.

Lemma typing_fv_app t1 (IHt1 : fv_at t1) t2 (IHt2 : fv_at t2) :
  fv_at (trm_app t1 t2).
Proof.
  move => n ? G ? ? /=.
  case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ n2 s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_arrow T2 (typ_fvar n2))) => [ s3 | ] //= -[ <- <- <- ] HG.
  move: Htyping1 => /IHt1 /(_ HG) [ Hs1 HT1 ].
  move: Htyping2 => /IHt2 /(_ (env_fv_subst_lt Hs1 HG)) [ Hs2 HT2 ].
  have Hs3 : forall y, y < n2.+1 -> forall x, x \in typ_fv (s3 y) -> x < n2.+1.
  { apply: (typ_unify_lt Hunify) => [ ? /(typ_fv_subst_lt Hs2 HT1) /leqW // | ? ].
    by rewrite mem_cat inE => /orP [ /HT2 /leqW | /eqP -> ]. }
  split => [ ? /Hs1 | ]; last exact: Hs3.
  apply: typ_fv_subst_lt => ? /Hs2. apply: typ_fv_subst_lt => ? /leqW. exact: Hs3.
Qed.

Lemma typing_fv_ref t (IHt : fv_at t) : fv_at (trm_ref t).
Proof.
  move => n ? G ? ? /=.
  case Htyping: (typing n G t) => [ [ [ ? ? ] ? ] | ] //= -[ <- <- <- ] HG.
  by move: Htyping => /IHt /(_ HG).
Qed.

Lemma typing_fv_deref t (IHt : fv_at t) : fv_at (trm_deref t).
Proof.
  move => n ? G ? ? /=.
  case Htyping: (typing n G t) => [ [ [ n1 s1 ] T1 ] | ] //=.
  case Hunify: (typ_unify T1 (typ_ref (typ_fvar n1))) => [ s2 | ] //= -[ <- <- <- ] HG.
  move: Htyping => /IHt /(_ HG) [ Hs1 HT1 ].
  have Hs2 : forall y, y < n1.+1 -> forall x, x \in typ_fv (s2 y) -> x < n1.+1.
  { apply: (typ_unify_lt Hunify) => [ ? /HT1 /leqW | ? /orP [ /eqP -> | ] ] //. }
  split => [ ? /Hs1 | ]; last exact: Hs2.
  apply: typ_fv_subst_lt => ? /leqW. exact: Hs2.
Qed.

Lemma typing_fv_update t1 (IHt1 : fv_at t1) t2 (IHt2 : fv_at t2) :
  fv_at (trm_update t1 t2).
Proof.
  move => n ? G ? ? /=.
  case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] T1 ] | ] //=.
  case Htyping2: (typing n1 (env_subst s1 G) t2) => [ [ [ ? s2 ] T2 ] | ] //=.
  case Hunify: (typ_unify (typ_subst s2 T1) (typ_ref T2)) => [ s3 | ] //= -[ <- <- <- ] HG.
  move: Htyping1 => /IHt1 /(_ HG) [ Hs1 HT1 ].
  move: Htyping2 => /IHt2 /(_ (env_fv_subst_lt Hs1 HG)) [ Hs2 HT2 ].
  split => // ? /Hs1.
  apply: typ_fv_subst_lt => ? /Hs2. apply: typ_fv_subst_lt.
  exact: (typ_unify_lt Hunify (typ_fv_subst_lt Hs2 HT1) HT2).
Qed.

Lemma typing_fv_let t1 (IHt1 : fv_at t1) t2 (IHt2 : fv_at t2) :
  fv_at (trm_let t1 t2).
Proof.
  move => n ? G ? ? /=.
  case Htyping1: (typing n G t1) => [ [ [ n1 s1 ] ? ] | ] //=.
  case Htyping2: (typing n1 _ t2) => [ [ [ ? s2 ] ? ] | ] // -[ <- <- <- ] HG.
  move: Htyping1 => /IHt1 /(_ HG) [ Hs1 HT1 ].
  move: Htyping2 => /IHt2 [ ? /mem_catP [ | /(env_fv_subst_lt Hs1 HG) // ] | Hs2 ? ].
  { case: (value t1) => /= [ /typ_fv_subst_elim [ y ] | /HT1 // ].
    move: (y \in env_fv (env_subst s1 G)) => [ /= | // ].
    by rewrite inE => /eqP -> /HT1. }
  split => // ? /Hs1. exact: typ_fv_subst_lt.
Qed.

Lemma typing_fv t : fv_at t.
Proof.
  elim: t; [ exact: typing_fv_unit | exact: typing_fv_var | done
  | exact: typing_fv_abs | exact: typing_fv_app | exact: typing_fv_ref
  | exact: typing_fv_deref | exact: typing_fv_update | exact: typing_fv_let ].
Qed.
Arguments typing_fv {t n m G s T}.

(* The statement of typing_complete for one term, proved case by case as
   sound_at is. *)
Notation complete_at t := (forall n G s T,
  {in env_fv G, forall x, typ_closed (s x)} ->
  (forall x, x \in env_fv G -> x < n) ->
  typed [::] (env_subst s G) t T ->
  exists m s' s'' T', [/\ typing n G t = Some (m, s', T'),
    T = typ_subst s'' T'
    & forall x, x < n -> s x = typ_subst s'' (s' x)]).

Lemma typing_complete_unit : complete_at trm_unit.
Proof.
  move => n ? s ? ? ? /typed_inv /= ->.
  by exists n, typ_fvar, s, typ_unit.
Qed.

Lemma typing_complete_var x : complete_at (trm_var x).
Proof.
  move => n G s ? Hclos HG /typed_inv /= [ s0 [ ? [ Hnth _ -> ] ] ].
  have ? : x < size G.
  { rewrite -(size_map (typ_subst s)). exact: (nth_all_lt typ_unit (typ_fvar 0) _ Hnth). }
  exists ((n + maximum (typ_bv (nth (typ_fvar 0) G x))).+1), typ_fvar, (fun x => if x < n then s x else s0 (x - n)), (typ_open (typ_fvar \o addn n) (nth (typ_fvar 0) G x)).
  (do !split) => [ | | ? /= -> // ].
  - by rewrite /= onthE (nth_map (typ_fvar 0)).
  - rewrite -(Hnth (typ_fvar 0)) /env_subst (nth_map (typ_fvar 0)) // typ_subst_open_distr => [ | /= ? ? ? ].
    { rewrite (typ_subst_ext (fun x => if x < n then s x else s0 (x - n)) s) => [ | ? ? ].
      - apply /typ_open_ext => ? ? /=.
        by rewrite ltnNge leq_addr /= addKn.
      - by rewrite HG // (env_fv_intro (nth (typ_fvar 0) G x)) // mem_nth. }
    by rewrite HG ?Hclos // (env_fv_intro (nth (typ_fvar 0) G x)) // mem_nth.
Qed.

Lemma typing_complete_loc l : complete_at (trm_loc l).
Proof.
  move => ? ? ? ? ? ? /typed_inv /= [ ? [ _ _ Hnth ] ].
  case: notF. exact: (nth_all_lt typ_unit (typ_fvar 0) _ Hnth).
Qed.

Lemma typing_complete_abs t (IHt : complete_at t) : complete_at (trm_abs t).
Proof.
  move => n G s ? Hclos HG /typed_inv /= [ T1 [ T2 [ -> ? ? ] ] ].
  move: (IHt n.+1 (typ_fvar n :: G) (fun x => if x < n then s x else T1) T2) => /= [ ? /orP [ /eqP -> | Hin ] | ? /orP [ /eqP -> | /HG /leqW // ] | | n1 [ s1 [ s' [ T' [ -> -> Hs1 ] ] ] ] ].
  { by rewrite ltnn. }
  { rewrite HG //. exact /Hclos /Hin. }
  { exact /leqnn. }
  { by rewrite ltnn -(env_subst_ext s) => // ? /HG ->. }
  exists n1, s1, s', (typ_arrow (s1 n) T').
  (do !split) => //= [ | ? Hlt ].
  - by rewrite -Hs1 // ltnn.
  - rewrite -Hs1 ?Hlt => //. exact /leqW.
Qed.

Lemma typing_complete_app t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_app t1 t2).
Proof.
  move => n G s T Hclos HG /typed_inv /= [ T1 ? ? ].
  move: (IHt1 n G s (typ_arrow T1 T)) => [ ] // n1 [ s1 [ s' [ T2' [ Htyping1 HT Hs ] ] ] ].
  case: (typing_fv Htyping1 HG) => Hs1fv HTfv.
  have HG1 := env_fv_subst_lt Hs1fv HG.
  rewrite Htyping1.
  move: (IHt2 n1 (env_subst s1 G) s' T1) => [ ? /env_fv_subst_elim [ x Hy ? ] | | | n2 [ s2 [ s'' [ T1' [ Htyping2 HT1 Hs' ] ] ] ] ] //.
  { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
  { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
  case: (typing_fv Htyping2 HG1) => Hs2fv HT1fv.
  rewrite Htyping2.
  move: (typ_unify_complete (typ_subst s2 T2') (typ_arrow T1' (typ_fvar n2)) (fun x => if x < n2 then s'' x else T)) => [ | s3 [ Hunify [ s''' Hgen ] ] ] /=.
  { rewrite ltnn !(typ_subst_ext (fun x => if x < n2 then s'' x else T) s'') => [ | ? /HT1fv -> | ? /(typ_fv_subst_lt Hs2fv HTfv) -> ] //.
    rewrite typ_subst_comp (typ_subst_ext (typ_subst s'' \o s2) s') => [ | ? /HTfv /Hs' -> // ].
    by rewrite -HT HT1. }
  rewrite Hunify.
  exists n2.+1, (typ_subst (typ_subst s3 \o s2) \o s1), s''', (s3 n2).
  (do !split) => [ | ? Hx /= ].
  - by rewrite -(Hgen (typ_fvar n2)) /= ltnn.
  - rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ | ? /(Hs1fv _ Hx) /Hs' -> // ].
    rewrite -!typ_subst_comp -Hgen.
    by apply /typ_subst_ext => ? /(typ_fv_subst_lt Hs2fv (Hs1fv _ Hx)) ->.
Qed.

Lemma typing_complete_ref t (IHt : complete_at t) : complete_at (trm_ref t).
Proof.
  move => n G s ? ? ? /typed_inv /= [ T0 -> ? ].
  move: (IHt n G s T0) => [ ] // n1 [ s1 [ s' [ T' [ -> HT0 ? ] ] ] ].
  exists n1, s1, s', (typ_ref T'); (do !split) => //=.
  by rewrite HT0.
Qed.

Lemma typing_complete_deref t (IHt : complete_at t) : complete_at (trm_deref t).
Proof.
  move => n G s T ? HG /typed_inv /= ?.
  move: (IHt n G s (typ_ref T)) => [ ] // n1' [ s1 [ s' [ T' [ Htyping ? Hs ] ] ] ].
  case: (typing_fv Htyping HG) => Hs1fv HTfv.
  rewrite Htyping.
  move: (typ_unify_complete T' (typ_ref (typ_fvar n1')) (fun x => if x < n1' then s' x else T)) => [ /= | s2 [ Hunify [ s'' Hgen ] ] ].
  { by rewrite ltnn -(typ_subst_ext s') => // ? /HTfv ->. }
  rewrite Hunify.
  exists (n1'.+1), (typ_subst s2 \o s1), s'', (s2 n1').
  (do !split) => [ | ? Hlt ].
  - by rewrite -(Hgen (typ_fvar n1')) /= ltnn.
  - rewrite Hs // -Hgen.
    by apply /typ_subst_ext => ? /(Hs1fv _ Hlt) ->.
Qed.

Lemma typing_complete_update t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_update t1 t2).
Proof.
  move => n G s ? Hclos HG /typed_inv /= [ T0 [ -> ? ? ] ].
  move: (IHt1 n G s (typ_ref T0)) => [ ] // n1 [ s1 [ s' [ T0' [ Htyping1 HT0 Hs ] ] ] ].
  case: (typing_fv Htyping1 HG) => Hs1fv HT0'fv.
  rewrite Htyping1.
  move: (IHt2 n1 (env_subst s1 G) s' T0) => [ ? /env_fv_subst_elim [ x Hy ? ] | ? /(env_fv_subst_lt Hs1fv HG) // | | n2 [ s2 [ s'' [ T1' [ -> HT1 Hs' ] ] ] ] ].
  { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
  { by rewrite env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
  move: (typ_unify_complete (typ_subst s2 T0') (typ_ref T1') s'') => [ /= | s3 [ Hunify [ s''' Hgen ] ] ].
  { by rewrite -HT1 typ_subst_comp -(typ_subst_ext s') -?HT0 => // ? /HT0'fv /Hs'. }
  rewrite Hunify.
  exists n2, (typ_subst (typ_subst s3 \o s2) \o s1), s''', typ_unit.
  (do !split) => ? Hx.
  rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) => [ /= | ? /(Hs1fv _ Hx) /Hs' -> // ].
  by rewrite -!typ_subst_comp Hgen.
Qed.

Lemma typing_complete_let t1 (IHt1 : complete_at t1) t2 (IHt2 : complete_at t2) :
  complete_at (trm_let t1 t2).
Proof.
  move => n G s T Hclos HG /typed_inv /=.
  case: (value t1) => [ [ L [ T1 [ Ht1 Ht2 ] ] ] | [ T1 [ Ht1 ? ] ] ]; last first.
  { move: (IHt1 n G s T1) => [ ] // n1' [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ].
    case: (typing_fv Htyping1 HG) => Hs1fv HT1'fv.
    rewrite Htyping1.
    move: (IHt2 n1' (T1' :: env_subst s1 G) s' T) =>
      /= [ ? /mem_catP [ Hy | /env_fv_subst_elim [ x Hy ? ] ] | ? /mem_catP [ /HT1'fv | /(env_fv_subst_lt Hs1fv HG) ] // | | n2' [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ].
    { apply: (typ_closed_subst_elim Hy). rewrite -HT. exact: typed_closed Ht1. }
    { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
    { by rewrite -HT env_subst_comp -(env_subst_ext s) => // ? /= /HG /Hs. }
    exists n2', (typ_subst s2 \o s1), s'', T2'.
    (do !split) => //= ? Hx.
    by rewrite Hs // (typ_subst_ext s' (typ_subst s'' \o s2)) ?typ_subst_comp => /= [ | ? /(Hs1fv _ Hx) /Hs' ]. }
  move: (maximum (env_fv (env_subst s G) ++ typ_fv T1 ++ L)) (maximum_sup (env_fv (env_subst s G) ++ typ_fv T1 ++ L)) => k Hk.
  move: (IHt1 n G s (typ_open (typ_fvar \o addn k.+1) T1)) => [ | | | n1' [ s1 [ s' [ T1' [ Htyping1 HT Hs ] ] ] ] ] //.
  { apply /Ht1 => x. apply: ex_intro2 => //. apply: fresh_notin => ? HinL.
    apply: Hk. by rewrite !mem_cat HinL !orbT. }
  case: (typing_fv Htyping1 HG) => Hs1fv HTfv.
  case: (typing_sound Htyping1) => /typed_closed HT1'bv _.
  rewrite Htyping1.
  move: (IHt2 n1' (typ_subst (fun x => if x \in env_fv (env_subst s1 G) then typ_fvar x else typ_bvar x) T1' :: env_subst s1 G) s' T) =>
    /= [ ? /mem_catP [ /typ_fv_subst_elim [ x ] | /env_fv_subst_elim [ x Hy ? ] ] | ? /mem_catP [ /typ_fv_subst_elim [ y ] | /(env_fv_subst_lt Hs1fv HG) ] // | | n2' [ s2 [ s'' [ T2' [ -> ? Hs' ] ] ] ] ] //.
  { case: (x \in env_fv (env_subst s1 G)) => //=; rewrite inE => /eqP <- Hx.
    apply: (typ_closed_subst_elim Hx). rewrite -HT. exact /typ_closed_open. }
  { apply: (typ_closed_subst_elim Hy). rewrite -Hs ?HG //. exact: Hclos. }
  { move: (y \in env_fv (env_subst s1 G)) => [ /= | // ].
    by rewrite inE => /eqP -> /HTfv. }
  { apply /(typed_weaken_env Ht2) => [ [ ? /(_ (typ_fvar 0)) <- | ? T0 ? ] /= ].
    - move: (congr1 (typ_subst (fun x => if x <= k then typ_fvar x else typ_bvar (x - k.+1))) HT).
      rewrite typ_subst_open_distr => [ | ? Hin ? ].
      + rewrite typ_subst_fvar_eq => [ | ? Hin ].
        { rewrite typ_open_bvar_eq => [ -> | ? ? /= ].
          - exists (typ_subst (fun x => if x <= k then typ_fvar x else typ_bvar (x - k.+1)) \o s', typ_subst s' (typ_gen (env_fv (env_subst s1 G)) T1')) => //.
            rewrite !typ_subst_comp typ_open_subst_distr => [ | ? ].
            + rewrite typ_open_bvar_eq => [ | ? ].
              { apply /typ_subst_ext => x Hx /=.
                rewrite fun_if /= fun_if /=.
                case Henv: (x \in env_fv (env_subst s1 G)) => //.
                rewrite typ_open_bvar_eq => [ | ? ].
                - rewrite typ_subst_fvar_eq => [ // | ? ? ].
                  rewrite Hk // !mem_cat -(env_subst_ext (typ_subst s' \o s1)) => [ | ? /HG /Hs // ].
                  by rewrite -env_subst_comp (env_fv_subst_intro _ _ x) // orbT.
                - have /(typ_closed_subst_elim Hx) -> // : typ_closed (typ_subst s' T1').
                  rewrite -HT. exact /typ_closed_open. }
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

Theorem typing_complete t : complete_at t.
Proof.
  elim: t; [ exact: typing_complete_unit | exact: typing_complete_var
  | exact: typing_complete_loc | exact: typing_complete_abs | exact: typing_complete_app
  | exact: typing_complete_ref | exact: typing_complete_deref
  | exact: typing_complete_update | exact: typing_complete_let ].
Qed.
