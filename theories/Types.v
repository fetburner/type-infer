From HB Require Import structures.
From mathcomp Require Import boot.
Require Import Gensym Unify.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

Inductive typ : Set :=
  | typ_unit
  | typ_fvar (x : nat)
  | typ_bvar (n : nat)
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
  | typ_bvar _ => [::]
  | typ_ref T => typ_fv T
  | typ_arrow T1 T2 => typ_fv T1 ++ typ_fv T2
  end.

Fixpoint typ_bv T : seq nat :=
  match T with
  | typ_unit => [::]
  | typ_fvar _ => [::]
  | typ_bvar x => [:: x]
  | typ_ref T => typ_bv T
  | typ_arrow T1 T2 => typ_bv T1 ++ typ_bv T2
  end.

Fixpoint typ_subst s T :=
  match T with
  | typ_unit => typ_unit
  | typ_fvar x => s x
  | typ_bvar n => typ_bvar n
  | typ_ref T => typ_ref (typ_subst s T)
  | typ_arrow T1 T2 => typ_arrow (typ_subst s T1) (typ_subst s T2)
  end.

Fixpoint typ_open s T :=
  match T with
  | typ_unit => typ_unit
  | typ_fvar x => typ_fvar x
  | typ_bvar n => s n
  | typ_ref T => typ_ref (typ_open s T)
  | typ_arrow T1 T2 => typ_arrow (typ_open s T1) (typ_open s T2)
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

Lemma typ_bv_subst s x T :
  (x \in typ_bv (typ_subst s T))
  = (x \in typ_bv T) || has (fun y => x \in typ_bv (s y)) (typ_fv T).
Proof.
  elim: T => //= [ ? | ? | ? IHT1 ? IHT2 ]; rewrite ?orbF //.
  by rewrite !mem_cat has_cat IHT1 IHT2 orbACA.
Qed.

Corollary typ_bv_subst_elim s T x :
  x \in typ_bv (typ_subst s T) ->
  x \in typ_bv T \/ exists2 y, x \in typ_bv (s y) & y \in typ_fv T.
Proof.
  rewrite typ_bv_subst => /orP [ | /hasP [ ? ] ]; eauto.
Qed.

Corollary typ_bv_subst_intro_sub s T x y :
  y \in typ_fv T ->
  x \in typ_bv (s y) ->
  x \in typ_bv (typ_subst s T).
Proof.
  rewrite typ_bv_subst => ? ?.
  apply /orP /or_intror /hasP. eauto.
Qed.

Lemma typ_open_bvar T : typ_open typ_bvar T = T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma typ_open_ext s s' T :
  { in typ_bv T, s =1 s' } ->
  typ_open s T = typ_open s' T.
Proof.
  elim: T => //= [ ? | ? IHT /IHT -> // | ? IHT1 ? IHT2 Hext ].
  - apply. by rewrite inE eqxx.
  - congr typ_arrow; [ apply /IHT1 | apply /IHT2 ] => ? Hin;
    apply /Hext; by rewrite mem_cat Hin ?orbT.
Qed.

Corollary typ_open_bvar_eq s T :
  { in typ_bv T, s =1 typ_bvar } ->
  typ_open s T = T.
Proof.
  move => /typ_open_ext ->.
  by rewrite typ_open_bvar.
Qed.

Lemma typ_open_comp s s' T : typ_open s (typ_open s' T) = typ_open (typ_open s \o s') T.
Proof. by elim: T => //= [ ? -> | ? -> ? -> ]. Qed.

Lemma typ_bv_open s T x :
  (x \in typ_bv (typ_open s T)) = has (fun y => x \in typ_bv (s y)) (typ_bv T).
Proof. by elim: T => //= [ ? | ? IHT1 ? IHT2 ]; rewrite ?orbF ?mem_cat ?has_cat ?IHT1 ?IHT2. Qed.

Lemma typ_bv_open_elim s T x :
  x \in typ_bv (typ_open s T) ->
  exists2 y, x \in typ_bv (s y) & y \in typ_bv T.
Proof.
  rewrite typ_bv_open => /hasP [ ? ]. eauto.
Qed.

Notation typ_closed T := (typ_bv T =i pred0).

(* s instantiates every bound variable with a free variable outside L.
   is_true is written out so that goals print the notation back. *)
Notation renaming_avoids s L := (forall x, exists2 y, s x = typ_fvar y & is_true (y \notin L)).

Lemma typ_closed_subst {s T} :
  typ_closed T -> (forall x, typ_closed (s x)) -> typ_closed (typ_subst s T).
Proof.
  move => HT Hs y. rewrite typ_bv_subst HT.
  apply /negbTE /hasPn => ? _. by rewrite Hs.
Qed.

Lemma typ_closed_subst_elim {s T x} :
  x \in typ_fv T -> typ_closed (typ_subst s T) -> typ_closed (s x).
Proof.
  move => Hx HsT y. apply /negbTE /negP => Hy.
  by move: (typ_bv_subst_intro_sub _ _ _ _ Hx Hy); rewrite HsT.
Qed.

Lemma typ_closed_open {s} :
  (forall x, typ_closed (s x)) -> forall T, typ_closed (typ_open s T).
Proof.
  move => Hs ? y. rewrite typ_bv_open.
  apply /negbTE /hasPn => ? _. by rewrite Hs.
Qed.

Lemma typ_fv_open s x T :
  (x \in typ_fv (typ_open s T))
  = (x \in typ_fv T) || has (fun y => x \in typ_fv (s y)) (typ_bv T).
Proof.
  elim: T => //= [ ? | ? | ? IHT1 ? IHT2 ]; rewrite ?orbF //.
  by rewrite !mem_cat has_cat IHT1 IHT2 orbACA.
Qed.

Corollary typ_fv_open_elim s T x :
  x \in typ_fv (typ_open s T) ->
  x \in typ_fv T \/ exists2 y, x \in typ_fv (s y) & y \in typ_bv T.
Proof.
  rewrite typ_fv_open => /orP [ | /hasP [ ? ] ]; eauto.
Qed.

Lemma typ_subst_open_distr s s' T :
  (forall x, x \in typ_fv T -> forall y, y \in typ_bv (s x) -> s' y = typ_bvar y) ->
  typ_subst s (typ_open s' T) = typ_open (typ_subst s \o s') (typ_subst s T).
Proof.
  elim: T => //= [ x | ? IHT /IHT -> // | ? IHT1 ? IHT2 ] Hclose.
  - rewrite typ_open_bvar_eq => //= ? ?.
    by rewrite (Hclose x) // inE eqxx.
  - congr (typ_arrow _ _ ); [ rewrite IHT1 | rewrite IHT2 ] => // ? Hin ?;
    apply /Hclose; by rewrite mem_cat Hin ?orbT.
Qed.

Lemma typ_open_subst_distr s s' T :
  (forall x, x \in typ_bv T -> forall y, y \in typ_fv (s x) -> s' y = typ_fvar y) ->
  typ_open s (typ_subst s' T) = typ_subst (typ_open s \o s') (typ_open s T).
Proof.
  elim: T => //= [ n | ? IHT /IHT -> // | ? IHT1 ? IHT2 ] Hfresh.
  - rewrite typ_subst_fvar_eq => //= ? ?.
    by rewrite (Hfresh n) //= inE eqxx.
  - congr (typ_arrow _ _ ); [ rewrite IHT1 | rewrite IHT2 ] => // ? Hin ?;
    apply /Hfresh; by rewrite mem_cat Hin ?orbT.
Qed.

(* Unification is proved once on trees (Unify.v). The node labels of a type
   are its head symbols other than variables, pickled into nat. *)
Inductive typ_sym := sym_unit | sym_ref | sym_arrow | sym_bvar (n : nat).

(* A bijection with nat, linear so that labels stay small; sym_bvar, the only
   symbol with an argument, comes last, so a new symbol only shifts its code. *)
Definition sym_code s :=
  match s with sym_unit => 0 | sym_ref => 1 | sym_arrow => 2 | sym_bvar n => n.+3 end.
Definition sym_decode n :=
  match n with 0 => sym_unit | 1 => sym_ref | 2 => sym_arrow | n.+3 => sym_bvar n end.
Lemma sym_codeK : cancel sym_code sym_decode. Proof. by case. Qed.
HB.instance Definition _ := Countable.copy typ_sym (can_type sym_codeK).

Fixpoint tree_of_typ T : tree :=
  match T with
  | typ_unit => tree_node (pickle sym_unit) [::]
  | typ_fvar x => tree_fvar x
  | typ_bvar n => tree_node (pickle (sym_bvar n)) [::]
  | typ_ref T => tree_node (pickle sym_ref) [:: tree_of_typ T]
  | typ_arrow T1 T2 => tree_node (pickle sym_arrow) [:: tree_of_typ T1; tree_of_typ T2]
  end.

(* The symbol coded by n applied to Ts; ill-formed nodes become typ_unit,
   so that typ_of_tree commutes with every substitution. *)
Definition typ_of_node n Ts :=
  match (unpickle n : option typ_sym), Ts with
  | Some (sym_bvar n), [::] => typ_bvar n
  | Some sym_ref, [:: T] => typ_ref T
  | Some sym_arrow, [:: T1; T2] => typ_arrow T1 T2
  | _, _ => typ_unit
  end.

Fixpoint typ_of_tree (t : tree) : typ :=
  match t with
  | tree_fvar x => typ_fvar x
  | tree_node n ts => typ_of_node n (map typ_of_tree ts)
  end.

Lemma typ_subst_typ_of_node s n Ts :
  typ_subst s (typ_of_node n Ts) = typ_of_node n (map (typ_subst s) Ts).
Proof. by rewrite /typ_of_node; case: (unpickle n : option typ_sym) Ts => [ [ | | | ? ] | ] [ | ? [ | ? [ | ? ? ] ] ]. Qed.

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

(* instantiate V renames the bound variables of a type scheme to variables
   above V. As typ_unify is, it is complete: every instance of a scheme factors
   through the one it picks, without changing V. *)
Definition instantiate V := addn (gensym V).

Lemma instantiate_complete V T s s0 :
  {subset typ_fv T <= V} -> {in typ_fv T, forall x, typ_closed (s x)} ->
  exists2 s', {in V, s' =1 s} &
    typ_open s0 (typ_subst s T) = typ_subst s' (typ_open (typ_fvar \o instantiate V) T).
Proof.
  move => HT Hclos.
  exists (fun x => if x \in V then s x else s0 (x - gensym V)) => [ ? -> // | ].
  rewrite typ_subst_open_distr => [ | /= ? Hx ? ].
  - rewrite (typ_subst_ext (fun x => if x \in V then s x else s0 (x - gensym V)) s) => [ | ? /HT -> // ].
    apply /typ_open_ext => ? ? /=.
    by rewrite (negbTE (fresh_notin _ _ _ (maximum_sup V))) addKn.
  - by rewrite (HT _ Hx) Hclos.
Qed.
