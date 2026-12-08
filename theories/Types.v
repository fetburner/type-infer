From HB Require Import structures.
From mathcomp Require Import boot.
Require Import Unify.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Inductive typ : Set :=
  | typ_unit
  | typ_fvar (x : nat)
  | typ_ref (T : typ)
  | typ_arrow (T1 T2 : typ).

Scheme Equality for typ.

Lemma typ_eqP : Equality.axiom typ_beq.
Proof. move => ? ?. apply: (iffP idP); [ exact: internal_typ_dec_bl | exact: internal_typ_dec_lb ]. Qed.

HB.instance Definition _ := hasDecEq.Build typ typ_eqP.

Fixpoint typ_fv T : seq nat :=
  match T with
  | typ_unit => [::]
  | typ_fvar x => [:: x]
  | typ_ref T => typ_fv T
  | typ_arrow T1 T2 => typ_fv T1 ++ typ_fv T2
  end.

Fixpoint typ_subst s T :=
  match T with
  | typ_unit => typ_unit
  | typ_fvar x => s x
  | typ_ref T => typ_ref (typ_subst s T)
  | typ_arrow T1 T2 => typ_arrow (typ_subst s T1) (typ_subst s T2)
  end.

Lemma typ_subst_fvar T : typ_subst typ_fvar T = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma typ_subst_ext s s' T :
  { in typ_fv T, s =1 s' } ->
  typ_subst s T = typ_subst s' T.
Proof.
  elim: T => //= [ ? | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - apply. by rewrite inE eqxx.
  - congr typ_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hfv;
    apply /Hext; by rewrite mem_cat Hfv ?orbT.
Qed.

Corollary typ_subst_fvar_eq s T :
  { in typ_fv T, s =1 typ_fvar } ->
  typ_subst s T = T.
Proof.
  move => /typ_subst_ext ->.
  by rewrite typ_subst_fvar.
Qed.

Lemma typ_subst_comp s s' T :
  typ_subst s (typ_subst s' T) = typ_subst (typ_subst s \o s') T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma typ_fv_subst s T x :
  (x \in typ_fv (typ_subst s T)) = has (fun y => x \in typ_fv (s y)) (typ_fv T).
Proof. by elim: T => //= [ ? | ? IHT1 ? IHT2 ]; rewrite ?orbF ?mem_cat ?has_cat ?IHT1 ?IHT2. Qed.

Corollary typ_fv_subst_elim s T x :
  x \in typ_fv (typ_subst s T) ->
  exists2 y, x \in typ_fv (s y) & y \in typ_fv T.
Proof.
  rewrite typ_fv_subst => /hasP [ ? ]. eauto.
Qed.

Corollary typ_fv_subst_intro {s T x y} :
  y \in typ_fv T ->
  x \in typ_fv (s y) ->
  x \in typ_fv (typ_subst s T).
Proof.
  rewrite typ_fv_subst => ? ?.
  apply /hasP. eauto.
Qed.

(* The variables at dangerous positions (Garrigue 2004, Figure 2): under ref,
   or anywhere to the left of an arrow. *)
Fixpoint typ_fv_neg T : seq nat :=
  match T with
  | typ_ref T => typ_fv T
  | typ_arrow T1 T2 => typ_fv T1 ++ typ_fv_neg T2
  | _ => [::]
  end.

(* A substitution puts the variables it maps a dangerous variable to at
   dangerous positions. *)
Lemma typ_fv_neg_subst s {T x y} :
  x \in typ_fv_neg T -> y \in typ_fv (s x) -> y \in typ_fv_neg (typ_subst s T).
Proof.
  elim: T => //= [ ? _ | ? _ ? IHT2 ]; first exact: typ_fv_subst_intro.
  rewrite !mem_cat => /orP [ Hx Hy | /IHT2 H /H -> ]; last by rewrite orbT.
  by rewrite (typ_fv_subst_intro Hx Hy).
Qed.

(* Unification is proved once on trees (Unify.v). The leaves of a type are
   its variables, and node labels number its other head symbols: 0 for
   typ_unit, 1 for typ_ref and 2 for typ_arrow. *)
Fixpoint tree_of_typ T : tree :=
  match T with
  | typ_unit => tree_node 0 [::]
  | typ_fvar x => tree_fvar x
  | typ_ref T => tree_node 1 [:: tree_of_typ T]
  | typ_arrow T1 T2 => tree_node 2 [:: tree_of_typ T1; tree_of_typ T2]
  end.

(* The symbol numbered n applied to Ts; ill-formed nodes become typ_unit,
   so that typ_of_tree commutes with every substitution. *)
Definition typ_of_node n Ts :=
  match n, Ts with
  | 1, [:: T] => typ_ref T
  | 2, [:: T1; T2] => typ_arrow T1 T2
  | _, _ => typ_unit
  end.

Fixpoint typ_of_tree (t : tree) : typ :=
  match t with
  | tree_fvar x => typ_fvar x
  | tree_node n ts => typ_of_node n (map typ_of_tree ts)
  end.

Lemma typ_subst_typ_of_node s n Ts :
  typ_subst s (typ_of_node n Ts) = typ_of_node n (map (typ_subst s) Ts).
Proof. by case: n Ts => [ | [ | [ | ? ] ] ] [ | ? [ | ? [ | ? ? ] ] ]. Qed.

Lemma tree_of_typK : cancel tree_of_typ typ_of_tree.
Proof. by elim => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma tree_of_typ_subst s T :
  tree_of_typ (typ_subst s T) = tree_subst (tree_of_typ \o s) (tree_of_typ T).
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma typ_of_tree_subst s t :
  typ_of_tree (tree_subst s t) = typ_subst (typ_of_tree \o s) (typ_of_tree t).
Proof.
  elim/GenTree.tree_ind: t => [ [ ] // | ? ts IH /= ].
  rewrite typ_subst_typ_of_node -!map_comp. congr typ_of_node.
  by elim: ts IH => //= ? ? IHts [ -> /IHts -> ].
Qed.

Lemma tree_fv_tree_of_typ T : tree_fv (tree_of_typ T) = typ_fv T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]; rewrite ?cats0. Qed.

(* Renaming a variable x absent from t leaves t, and so typ_of_tree t, unchanged. *)
Lemma typ_fv_typ_of_tree t : {subset typ_fv (typ_of_tree t) <= tree_fv t}.
Proof.
  move => x. apply: contraLR => Hx.
  rewrite -(tree_subst_single_notin (tree_fvar x.+1) _ _ Hx) typ_of_tree_subst typ_fv_subst.
  apply /hasPn => y _ /=. case: (@eqP _ y x) => /= [ _ | Hyx ]; rewrite inE.
  - by rewrite ltn_eqF.
  - apply /eqP => ?. by case: Hyx.
Qed.

Definition typ_unify T1 T2 :=
  omap (fun s => typ_of_tree \o s) (tree_unify (tree_of_typ T1) (tree_of_typ T2)).

Theorem typ_unify_sound {T1 T2 s} :
  typ_unify T1 T2 = Some s ->
  typ_subst s T1 = typ_subst s T2.
Proof.
  rewrite /typ_unify. case Hunify: tree_unify => [ ? | ] // [ <- ].
  by rewrite -(tree_of_typK T1) -(tree_of_typK T2) -!typ_of_tree_subst (tree_unify_sound Hunify).
Qed.

Theorem typ_unify_complete T1 T2 s :
  typ_subst s T1 = typ_subst s T2 ->
  exists s', typ_unify T1 T2 = Some s' /\
  exists s0, forall T, typ_subst s T = typ_subst s0 (typ_subst s' T).
Proof.
  move => /(congr1 tree_of_typ).
  rewrite !tree_of_typ_subst => /tree_unify_complete [ s' [ Hunify [ s0 Hgen ] ] ].
  rewrite /typ_unify Hunify. exists (typ_of_tree \o s'). split => //.
  exists (typ_of_tree \o s0) => T.
  by rewrite -(tree_of_typK (typ_subst s T)) tree_of_typ_subst Hgen !typ_of_tree_subst tree_of_typK.
Qed.

Theorem typ_fv_unify T1 T2 s (Hunify : typ_unify T1 T2 = Some s) :
  forall x y, x \in typ_fv (s y) -> x = y \/ x \in typ_fv T1 \/ x \in typ_fv T2.
Proof.
  move: Hunify. rewrite /typ_unify.
  case Hunify: tree_unify => [ ? | ] // [ <- ] ? ? /typ_fv_typ_of_tree /(tree_fv_unify Hunify).
  by rewrite !tree_fv_tree_of_typ.
Qed.
