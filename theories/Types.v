From HB Require Import structures.
From mathcomp Require Import boot.
Require Import Unify.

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

Lemma mem_catP (T : eqType) (x : T) s1 s2 :
  reflect (x \in s1 \/ x \in s2) (x \in s1 ++ s2).
Proof. rewrite mem_cat. exact: orP. Qed.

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

Fixpoint typ_size T :=
  match T with
  | typ_unit => 0
  | typ_fvar _ => 0
  | typ_bvar _ => 0
  | typ_ref T => typ_size T
  | typ_arrow T1 T2 => typ_size T1 + typ_size T2
  end.+1.

Lemma typ_size_nonzero : forall T, 0 < typ_size T.
Proof. by case. Qed.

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

Corollary typ_fv_subst_intro s T x y :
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

(* Unification is proved once on trees (Unify.v). A node label codes a symbol
   in nat + nat: inl n is the bound variable n and inr k the k-th type
   constructor, so a new constructor leaves the other codes unchanged. *)
Definition typ_label (s : nat + nat) :=
  match s with inl n => n.*2 | inr k => k.*2.+1 end.
Arguments typ_label : simpl never.

Definition typ_symbol n : nat + nat := if odd n then inr n./2 else inl n./2.

Lemma typ_labelK : cancel typ_label typ_symbol.
Proof. by case => ?; rewrite /typ_symbol /typ_label /= ?odd_double ?doubleK ?uphalf_double. Qed.

Lemma typ_symbolK : cancel typ_symbol typ_label.
Proof. move => n. rewrite /typ_symbol -[n in RHS]odd_double_half. by case: (odd n). Qed.

Lemma typ_label_eq s1 s2 : (typ_label s1 == typ_label s2) = (s1 == s2).
Proof. apply: inj_eq. exact: can_inj typ_labelK. Qed.

Fixpoint tree_of_typ T : tree :=
  match T with
  | typ_unit => tree_node (typ_label (inr 0)) [::]
  | typ_fvar x => tree_fvar x
  | typ_bvar n => tree_node (typ_label (inl n)) [::]
  | typ_ref T => tree_node (typ_label (inr 1)) [:: tree_of_typ T]
  | typ_arrow T1 T2 => tree_node (typ_label (inr 2)) [:: tree_of_typ T1; tree_of_typ T2]
  end.

(* The symbol coded by n applied to Ts; ill-formed nodes become typ_unit,
   so that typ_of_tree commutes with every substitution. *)
Definition typ_of_node n Ts :=
  match typ_symbol n, Ts with
  | inl n, [::] => typ_bvar n
  | inr 1, [:: T] => typ_ref T
  | inr 2, [:: T1; T2] => typ_arrow T1 T2
  | _, _ => typ_unit
  end.

Fixpoint typ_of_tree (t : tree) : typ :=
  match t with
  | tree_fvar x => typ_fvar x
  | tree_node n ts => typ_of_node n (map typ_of_tree ts)
  end.

Lemma typ_subst_typ_of_node s n Ts :
  typ_subst s (typ_of_node n Ts) = typ_of_node n (map (typ_subst s) Ts).
Proof. by rewrite /typ_of_node; case: (typ_symbol n) Ts => [ ? | [ | [ | [ | ? ] ] ] ] [ | ? [ | ? [ | ? ? ] ] ]. Qed.

Lemma typ_fv_typ_of_node n Ts : {subset typ_fv (typ_of_node n Ts) <= flatten (map typ_fv Ts)}.
Proof.
  rewrite /typ_of_node.
  by case: (typ_symbol n) Ts => [ ? | [ | [ | [ | ? ] ] ] ] [ | ? [ | ? [ | ? ? ] ] ] //= ?; rewrite ?cats0.
Qed.

Lemma typ_bv_typ_of_node n Ts x :
  x \in typ_bv (typ_of_node n Ts) -> (typ_label (inl x) == n) || (x \in flatten (map typ_bv Ts)).
Proof.
  rewrite /typ_of_node. move: (typ_symbolK n).
  case: (typ_symbol n) Ts => [ ? | [ | [ | [ | ? ] ] ] ] [ | ? [ | ? [ | ? ? ] ] ] //= <-;
  by rewrite ?inE ?cats0 ?typ_label_eq /= ?orbF.
Qed.

Lemma tree_of_typK : cancel tree_of_typ typ_of_tree.
Proof. by elim => //= [ ? | ? -> | ? -> ? -> ]; rewrite /typ_of_node typ_labelK. Qed.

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

Lemma tree_labels_tree_of_typ T x :
  (typ_label (inl x) \in tree_labels (tree_of_typ T)) = (x \in typ_bv T).
Proof.
  by elim: T => //= [ | ? | ? IHT | ? IHT1 ? IHT2 ];
  rewrite !inE ?cats0 ?mem_cat ?IHT ?IHT1 ?IHT2 typ_label_eq.
Qed.

Lemma typ_fv_typ_of_tree t : {subset typ_fv (typ_of_tree t) <= tree_fv t}.
Proof.
  elim/GenTree.tree_ind: t => [ [ ] ? ? // | ? ts IH ? /typ_fv_typ_of_node ].
  elim: ts IH => //= ? ? IHts [ IHt /IHts {}IHts ].
  by rewrite !mem_cat => /orP [ /IHt | /IHts ] ->; rewrite ?orbT.
Qed.

Lemma typ_bv_typ_of_tree t x : x \in typ_bv (typ_of_tree t) -> typ_label (inl x) \in tree_labels t.
Proof.
  elim/GenTree.tree_ind: t => // ? ts IH /typ_bv_typ_of_node /=.
  rewrite inE => /orP [ -> // | Hin ]. apply /orP /or_intror. move: Hin.
  elim: ts IH => //= ? ? IHts [ IHt /IHts {}IHts ].
  by rewrite !mem_cat => /orP [ /IHt | /IHts ] ->; rewrite ?orbT.
Qed.

Definition typ_unify T1 T2 :=
  omap (fun s => typ_of_tree \o s) (tree_unify (tree_of_typ T1) (tree_of_typ T2)).

Theorem typ_unify_sound T1 T2 s :
  typ_unify T1 T2 = Some s ->
  typ_subst s T1 = typ_subst s T2.
Proof.
  rewrite /typ_unify. case Hunify: tree_unify => [ ? | ] // [ <- ].
  by rewrite -(tree_of_typK T1) -(tree_of_typK T2) -!typ_of_tree_subst (tree_unify_sound _ _ _ Hunify).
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
  case Hunify: tree_unify => [ ? | ] // [ <- ] ? ? /typ_fv_typ_of_tree /(tree_fv_unify _ _ _ Hunify).
  by rewrite !tree_fv_tree_of_typ.
Qed.

Theorem typ_bv_unify T1 T2 s :
  typ_unify T1 T2 = Some s ->
  forall x y, y \in typ_bv (s x) -> y \in typ_bv T1 \/ y \in typ_bv T2.
Proof.
  rewrite /typ_unify.
  case Hunify: tree_unify => [ ? | ] // [ <- ] ? ? /typ_bv_typ_of_tree /(tree_labels_unify _ _ _ Hunify).
  by rewrite !tree_labels_tree_of_typ.
Qed.
