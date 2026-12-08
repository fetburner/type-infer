From HB Require Import structures.
From mathcomp Require Import boot.
Require Import Gensym Types.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

(* Type schemes of prenex polymorphism: types whose variables are either free
   (tysch_fvar) or bound by the scheme (tysch_bvar). A scheme binds all its
   bound variables at its top. *)
Inductive type_scheme : Set :=
  | tysch_unit
  | tysch_fvar (x : nat)
  | tysch_bvar (n : nat)
  | tysch_ref (T : type_scheme)
  | tysch_arrow (T1 T2 : type_scheme).

Scheme Equality for type_scheme.

Lemma type_scheme_eqP : Equality.axiom type_scheme_beq.
Proof. move => ? ?. apply: (iffP idP); [ exact: internal_type_scheme_dec_bl | exact: internal_type_scheme_dec_lb ]. Qed.

HB.instance Definition _ := hasDecEq.Build type_scheme type_scheme_eqP.

(* A type is a scheme without bound variables. *)
Fixpoint tysch_of_typ T :=
  match T with
  | typ_unit => tysch_unit
  | typ_fvar x => tysch_fvar x
  | typ_ref T => tysch_ref (tysch_of_typ T)
  | typ_arrow T1 T2 => tysch_arrow (tysch_of_typ T1) (tysch_of_typ T2)
  end.

Fixpoint tysch_fv T : seq nat :=
  match T with
  | tysch_unit => [::]
  | tysch_fvar x => [:: x]
  | tysch_bvar _ => [::]
  | tysch_ref T => tysch_fv T
  | tysch_arrow T1 T2 => tysch_fv T1 ++ tysch_fv T2
  end.

Fixpoint tysch_bv T : seq nat :=
  match T with
  | tysch_unit => [::]
  | tysch_fvar _ => [::]
  | tysch_bvar n => [:: n]
  | tysch_ref T => tysch_bv T
  | tysch_arrow T1 T2 => tysch_bv T1 ++ tysch_bv T2
  end.

(* The bound variables at dangerous positions (Garrigue 2004, Figure 2):
   under ref, or anywhere to the left of an arrow. Counting those under
   double negation too keeps principal types. *)
Fixpoint tysch_bv_neg T : seq nat :=
  match T with
  | tysch_ref T => tysch_bv T
  | tysch_arrow T1 T2 => tysch_bv T1 ++ tysch_bv_neg T2
  | _ => [::]
  end.

(* Substitution of types for the free variables. *)
Fixpoint tysch_subst s T :=
  match T with
  | tysch_unit => tysch_unit
  | tysch_fvar x => tysch_of_typ (s x)
  | tysch_bvar n => tysch_bvar n
  | tysch_ref T => tysch_ref (tysch_subst s T)
  | tysch_arrow T1 T2 => tysch_arrow (tysch_subst s T1) (tysch_subst s T2)
  end.

(* Instantiation of the bound variables with types. *)
Fixpoint tysch_open s T :=
  match T with
  | tysch_unit => typ_unit
  | tysch_fvar x => typ_fvar x
  | tysch_bvar n => s n
  | tysch_ref T => typ_ref (tysch_open s T)
  | tysch_arrow T1 T2 => typ_arrow (tysch_open s T1) (tysch_open s T2)
  end.

(* Generalization of the variables of a type outside L. *)
Fixpoint typ_gen {pT : predType nat} (L : pT) T :=
  match T with
  | typ_unit => tysch_unit
  | typ_fvar x => if x \in L then tysch_fvar x else tysch_bvar x
  | typ_ref T => tysch_ref (typ_gen L T)
  | typ_arrow T1 T2 => tysch_arrow (typ_gen L T1) (typ_gen L T2)
  end.

(* s instantiates every bound variable with a free variable outside L.
   is_true is written out so that goals print the notation back. *)
Notation renaming_avoids s L := (forall x, exists2 y, s x = typ_fvar y & is_true (y \notin L)).

Lemma tysch_fv_of_typ T : tysch_fv (tysch_of_typ T) = typ_fv T.
Proof. by elim: T => //= ? -> ? ->. Qed.

Lemma tysch_subst_of_typ s T : tysch_subst s (tysch_of_typ T) = tysch_of_typ (typ_subst s T).
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma tysch_open_of_typ s T : tysch_open s (tysch_of_typ T) = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma tysch_subst_fvar T : tysch_subst typ_fvar T = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma tysch_subst_ext s s' T :
  { in tysch_fv T, s =1 s' } ->
  tysch_subst s T = tysch_subst s' T.
Proof.
  elim: T => //= [ ? Hext | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - by rewrite Hext // inE eqxx.
  - congr tysch_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hfv;
    apply /Hext; by rewrite mem_cat Hfv ?orbT.
Qed.

Corollary tysch_subst_fvar_eq s T :
  { in tysch_fv T, s =1 typ_fvar } ->
  tysch_subst s T = T.
Proof.
  move => /tysch_subst_ext ->.
  by rewrite tysch_subst_fvar.
Qed.

Lemma tysch_subst_comp s s' T :
  tysch_subst s (tysch_subst s' T) = tysch_subst (typ_subst s \o s') T.
Proof. elim: T => //= [ ? | ? -> | ? -> ? -> ] //. exact: tysch_subst_of_typ. Qed.

Lemma tysch_fv_subst s T x :
  (x \in tysch_fv (tysch_subst s T)) = has (fun y => x \in typ_fv (s y)) (tysch_fv T).
Proof.
  by elim: T => //= [ ? | ? IHT1 ? IHT2 ];
  rewrite ?tysch_fv_of_typ ?orbF ?mem_cat ?has_cat ?IHT1 ?IHT2.
Qed.

Lemma tysch_bv_of_typ T : tysch_bv (tysch_of_typ T) = [::].
Proof. by elim: T => //= ? -> ? ->. Qed.

Lemma tysch_bv_neg_of_typ T : tysch_bv_neg (tysch_of_typ T) = [::].
Proof. by elim: T => //= [ ? _ | ? _ ? -> ]; rewrite tysch_bv_of_typ. Qed.

Lemma tysch_bv_subst s T : tysch_bv (tysch_subst s T) = tysch_bv T.
Proof. by elim: T => //= [ ? | ? -> ? -> ]; rewrite ?tysch_bv_of_typ. Qed.

Lemma tysch_bv_neg_subst s T : tysch_bv_neg (tysch_subst s T) = tysch_bv_neg T.
Proof. by elim: T => //= [ ? | ? _ | ? _ ? -> ]; rewrite ?tysch_bv_neg_of_typ ?tysch_bv_subst. Qed.

Lemma tysch_open_ext s s' T :
  { in tysch_bv T, s =1 s' } ->
  tysch_open s T = tysch_open s' T.
Proof.
  elim: T => //= [ ? | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - apply. by rewrite inE eqxx.
  - congr typ_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hin;
    apply /Hext; by rewrite mem_cat Hin ?orbT.
Qed.

Lemma typ_subst_open s s' T :
  typ_subst s (tysch_open s' T) = tysch_open (typ_subst s \o s') (tysch_subst s T).
Proof. elim: T => //= [ ? | ? -> | ? -> ? -> ] //. by rewrite tysch_open_of_typ. Qed.

Lemma typ_fv_open s x T :
  (x \in typ_fv (tysch_open s T))
  = (x \in tysch_fv T) || has (fun y => x \in typ_fv (s y)) (tysch_bv T).
Proof.
  elim: T => //= [ ? | ? | ? IHT1 ? IHT2 ]; rewrite ?orbF //.
  by rewrite !mem_cat has_cat IHT1 IHT2 orbACA.
Qed.

Corollary typ_fv_open_elim s T x :
  x \in typ_fv (tysch_open s T) ->
  x \in tysch_fv T \/ exists2 y, x \in typ_fv (s y) & y \in tysch_bv T.
Proof.
  rewrite typ_fv_open => /orP [ | /hasP [ ? ] ]; eauto.
Qed.

(* instantiate V instantiates the bound variables of a type scheme with
   variables above V, as tysch_open (instantiate V). As typ_unify is, it is
   complete: every instance of a scheme factors through the one it picks,
   without changing V. *)
Definition instantiate V x := typ_fvar (gensym V + x).

Lemma instantiate_fresh V : renaming_avoids (instantiate V) V.
Proof. move => y. exists (gensym V + y) => //. exact /fresh_notin /maximum_sup. Qed.

Lemma instantiate_complete V T s s0 :
  {subset tysch_fv T <= V} ->
  exists2 s', {in V, s' =1 s} &
    tysch_open s0 (tysch_subst s T) = typ_subst s' (tysch_open (instantiate V) T).
Proof.
  move => HT.
  exists (fun x => if x \in V then s x else s0 (x - gensym V)) => [ ? -> // | ].
  rewrite typ_subst_open [in RHS](tysch_subst_ext _ s) => [ | ? /HT -> // ].
  apply /tysch_open_ext => ? _ /=.
  by rewrite (negbTE (fresh_notin _ _ _ (maximum_sup V))) addKn.
Qed.

(* At a renaming, the dangerous variables of an instance of a scheme without
   dangerous bound variables are free in the scheme. *)
Lemma typ_fv_neg_open {L : seq nat} {s T} :
  renaming_avoids s L -> nilp (tysch_bv_neg T) ->
  {subset typ_fv_neg (tysch_open s T) <= tysch_fv T}.
Proof.
  move => Hs. elim: T => //= [ n | ? _ /nilP HT x | ? _ ? IHT2 ].
  - by case: (Hs n) => ? ->.
  - by rewrite typ_fv_open HT /= orbF.
  - rewrite cat_nilp => /andP [ /nilP HT1 /IHT2 HT2 ] x.
    rewrite !mem_cat typ_fv_open HT1 /= orbF => /orP [ -> // | /HT2 -> ].
    by rewrite orbT.
Qed.

Lemma tysch_fv_gen {pT : predType nat} (L : pT) T x :
  x \in tysch_fv (typ_gen L T) -> x \in typ_fv T.
Proof.
  elim: T => //= [ y | ? IHT1 ? IHT2 ].
  - by case: (y \in L).
  - by rewrite !mem_cat => /orP [ /IHT1 | /IHT2 ] ->; rewrite ?orbT.
Qed.

Lemma tysch_open_subst_gen {pT : predType nat} (L : pT) s s' T :
  tysch_open s (tysch_subst s' (typ_gen L T))
  = typ_subst (fun x => if x \in L then s' x else s x) T.
Proof.
  elim: T => //= [ x | ? -> | ? -> ? -> ] //.
  by case: (x \in L); rewrite /= ?tysch_open_of_typ.
Qed.

Lemma tysch_bv_gen {pT : predType nat} (L : pT) T :
  {subset typ_fv T <= L} -> tysch_bv (typ_gen L T) = [::].
Proof.
  elim: T => //= [ x | ? IHT1 ? IHT2 ] HT.
  - by rewrite HT ?mem_head.
  - rewrite IHT1 ?IHT2 // => ? Hx; apply: HT; by rewrite mem_cat Hx ?orbT.
Qed.

(* A type generalized outside its dangerous variables has no dangerous bound
   variable. *)
Lemma tysch_bv_neg_gen {pT : predType nat} (L : pT) T :
  {subset typ_fv_neg T <= L} -> tysch_bv_neg (typ_gen L T) = [::].
Proof.
  elim: T => //= [ x | ? _ | ? _ ? IHT2 ] HT.
  - by case: (x \in L).
  - exact: tysch_bv_gen.
  - rewrite tysch_bv_gen ?IHT2 // => ? Hx; apply: HT; by rewrite mem_cat Hx ?orbT.
Qed.
