From mathcomp Require Import boot.
From Stdlib Require Wf_nat.

(* MathComp < 2.4 set this globally; the proofs rely on its goal order. *)
Set SsrOldRewriteGoalsOrder.

(* First-order terms: variables (inl), rigid constants (inr) and labelled nodes.
   Types embed into them, so unification is proved once for every type language. *)
Notation tree := (GenTree.tree (nat + nat)).
Notation tree_fvar x := (GenTree.Leaf (inl x)).
Notation tree_bvar n := (GenTree.Leaf (inr n)).
Notation tree_node := GenTree.Node.

Fixpoint tree_fv (t : tree) : seq nat :=
  match t with
  | tree_fvar x => [:: x]
  | tree_bvar _ => [::]
  | tree_node _ ts => flatten (map tree_fv ts)
  end.

Fixpoint tree_bv (t : tree) : seq nat :=
  match t with
  | tree_fvar _ => [::]
  | tree_bvar n => [:: n]
  | tree_node _ ts => flatten (map tree_bv ts)
  end.

Fixpoint tree_subst s (t : tree) : tree :=
  match t with
  | tree_fvar x => s x
  | tree_bvar n => tree_bvar n
  | tree_node n ts => tree_node n (map (tree_subst s) ts)
  end.

Fixpoint tree_size (t : tree) :=
  if t is tree_node _ ts then (sumn (map tree_size ts)).+1 else 1.

Lemma tree_subst_fvar t : tree_subst (fun x => tree_fvar x) t = t.
Proof.
  elim/GenTree.tree_ind: t => [ [ ] // | ? ts IH /= ].
  congr tree_node. by elim: ts IH => //= ? ? IHts [ -> /IHts -> ].
Qed.

Lemma tree_subst_ext s s' t :
  { in tree_fv t, s =1 s' } ->
  tree_subst s t = tree_subst s' t.
Proof.
  elim/GenTree.tree_ind: t => [ [ ? /= -> // | // ] | ? ts IH /= Hext ].
  - by rewrite inE.
  - congr tree_node. elim: ts IH Hext => //= ? ? IHts [ IHt /IHts {}IHts ] Hext.
    by rewrite IHt ?IHts // => ? Hin; apply /Hext; rewrite mem_cat Hin ?orbT.
Qed.

Corollary tree_subst_fvar_eq s t :
  { in tree_fv t, s =1 (fun x => tree_fvar x) } ->
  tree_subst s t = t.
Proof.
  move => /tree_subst_ext ->.
  by rewrite tree_subst_fvar.
Qed.

Lemma tree_subst_comp s s' t :
  tree_subst s (tree_subst s' t) = tree_subst (tree_subst s \o s') t.
Proof.
  elim/GenTree.tree_ind: t => [ [ ] // | ? ts IH /= ].
  congr tree_node. by elim: ts IH => //= ? ? IHts [ -> /IHts -> ].
Qed.

Lemma tree_fv_subst s t x :
  (x \in tree_fv (tree_subst s t)) = has (fun y => x \in tree_fv (s y)) (tree_fv t).
Proof.
  elim/GenTree.tree_ind: t => [ [ ? /= | // ] | ? ts IH /= ].
  - by rewrite orbF.
  - by elim: ts IH => //= ? ? IHts [ IHt /IHts ]; rewrite mem_cat has_cat IHt => ->.
Qed.

Corollary tree_fv_subst_elim s t x :
  x \in tree_fv (tree_subst s t) ->
  exists2 y, x \in tree_fv (s y) & y \in tree_fv t.
Proof.
  rewrite tree_fv_subst => /hasP [ ? ]. eauto.
Qed.

Lemma tree_bv_subst s x t :
  (x \in tree_bv (tree_subst s t))
  = (x \in tree_bv t) || has (fun y => x \in tree_bv (s y)) (tree_fv t).
Proof.
  elim/GenTree.tree_ind: t => [ [ ? /= | ? /= ] | ? ts IH /= ]; rewrite ?orbF //.
  by elim: ts IH => //= ? ? IHts [ IHt /IHts ]; rewrite !mem_cat has_cat IHt => ->; rewrite orbACA.
Qed.

Corollary tree_bv_subst_elim s t x :
  x \in tree_bv (tree_subst s t) ->
  x \in tree_bv t \/ exists2 y, x \in tree_bv (s y) & y \in tree_fv t.
Proof.
  rewrite tree_bv_subst => /orP [ | /hasP [ ? ] ]; eauto.
Qed.

Lemma tree_subst_single_notin u t x (Hnotin : x \notin tree_fv t) :
  tree_subst [eta (fun y => tree_fvar y) with x |-> u] t = t.
Proof.
  rewrite tree_subst_fvar_eq => // y /= Hin.
  by move: (@eqP _ y x) Hin Hnotin => [ -> -> | ].
Qed.

Lemma unifies_occur_aux s x t :
  x \in tree_fv t -> tree_size (tree_subst s t) <= tree_size (s x) -> t = tree_fvar x.
Proof.
  elim/GenTree.tree_ind: t => [ [ ? /= | // ] | ? ts ].
  - by rewrite inE => /eqP <-.
  - elim: ts => //= ? ? IHts [ IHt /IHts {}IHts ].
    rewrite mem_cat => /orP [ /IHt {}IHt | /IHts {}IHts ] Hsize.
    + move: IHt (Hsize) => -> /=.
      * by rewrite ltnNge leq_addr.
      * exact: (leq_trans (leq_addr _ _) (ltnW Hsize)).
    + by move: (IHts (leq_ltn_trans (leq_addl _ _) Hsize)).
Qed.

Corollary unifies_occur s t x :
  s x = tree_subst s t ->
  x \in tree_fv t ->
  t = tree_fvar x.
Proof.
  move => Hsize /(unifies_occur_aux s).
  rewrite Hsize leqnn. eauto.
Qed.

Definition tree_subst_seq :=
  foldl (fun t '(x, u) => tree_subst [eta (fun y => tree_fvar y) with x |-> u] t).

Lemma tree_subst_seq_node n : forall s ts,
  tree_subst_seq (tree_node n ts) s = tree_node n (map (tree_subst_seq^~ s) ts).
Proof. elim => [ | [ ? ? ] ? IH ] /= ?; [ by rewrite map_id | by rewrite IH -map_comp ]. Qed.

Lemma tree_subst_seq_bvar n : forall s,
  tree_subst_seq (tree_bvar n) s = tree_bvar n.
Proof. by elim => [ | [ ] ]. Qed.

Corollary tree_subst_seq_cat : forall t s s',
  tree_subst_seq t (s ++ s') = tree_subst_seq (tree_subst_seq t s) s'.
Proof. exact: foldl_cat. Qed.

Corollary map_tree_subst_seq_cat ts s s' :
  map (tree_subst_seq^~ (s ++ s')) ts = map (tree_subst_seq^~ s') (map (tree_subst_seq^~ s) ts).
Proof. rewrite -map_comp. apply: eq_map => ?. exact: tree_subst_seq_cat. Qed.

Lemma tree_subst_seq_tree_subst : forall s t,
  tree_subst_seq t s = tree_subst (tree_subst_seq^~s \o (fun x => tree_fvar x)) t.
Proof.
  elim => [ | [ ? ? ] ? IH ] /= ?.
  - by rewrite tree_subst_fvar.
  - rewrite IH tree_subst_comp.
    apply /tree_subst_ext => ? ? /=.
    by rewrite -IH.
Qed.

(* Unifies the children of two nodes, the last ones first. *)
Definition unify_seq (f : tree -> tree -> seq (nat * tree) -> option (seq (nat * tree))) :=
  fix unify_seq ts us s :=
    match ts, us with
    | [::], [::] => Some s
    | t :: ts, u :: us => oapp (f t u) None (unify_seq ts us s)
    | _, _ => None
    end.

Section UnifyInner.
  Variable unify : tree -> tree -> seq (nat * tree) -> option (seq (nat * tree)).

  Definition flex_flex x y s :=
    if x == y then Some s
    else
      match s with
      | [::] => Some [:: (x, tree_fvar y)]
      | (z, u) :: s =>
          omap (cons (z, u))
            (unify
              (tree_subst [eta (fun w => tree_fvar w) with z |-> u] (tree_fvar x))
              (tree_subst [eta (fun w => tree_fvar w) with z |-> u] (tree_fvar y)) s)
      end.

  Definition flex_rigid x t2 s :=
    match s with
    | [::] =>
        if x \in tree_fv t2 then None
        else Some [:: (x, t2)]
    | (z, u) :: s =>
        omap (cons (z, u))
          (unify
            (tree_subst [eta (fun w => tree_fvar w) with z |-> u] (tree_fvar x))
            (tree_subst [eta (fun w => tree_fvar w) with z |-> u] t2) s)
    end.

  Fixpoint tree_unify_inner t1 t2 s :=
    match t1, t2 with
    | tree_fvar x, tree_fvar y => flex_flex x y s
    | tree_fvar x, _ => flex_rigid x t2 s
    | _, tree_fvar y => flex_rigid y t1 s
    | tree_bvar x, tree_bvar y =>
        if x == y then Some s else None
    | tree_node n ts, tree_node m us =>
        if n == m then unify_seq tree_unify_inner ts us s else None
    | _, _ => None
    end.

  Hypothesis tree_unify_sound :
    forall t1 t2 s s',
    unify t1 t2 s = Some s' ->
    exists2 s'', s' = s ++ s'' &
    tree_subst_seq t1 s' = tree_subst_seq t2 s'.

  Lemma flex_rigid_sound x t2 s' : forall s,
    flex_rigid x t2 s = Some s' ->
    exists2 s'', s' = s ++ s'' &
    tree_subst_seq (tree_fvar x) s' = tree_subst_seq t2 s'.
  Proof.
    move => [ | [ ? ? ] s ] /=.
    - case: ifP => // Hin [ <- ] /=.
      rewrite eqxx tree_subst_single_notin ?Hin; eauto.
    - case Heq: (unify _ _ s) => [ ? | ] // [ <- ] /=.
      move: (tree_unify_sound _ _ _ _ Heq) => [ ? -> -> ]. eauto.
  Qed.

  Lemma flex_flex_sound x y s s' :
    flex_flex x y s = Some s' ->
    exists2 s'', s' = s ++ s'' &
    tree_subst_seq (tree_fvar x) s' = tree_subst_seq (tree_fvar y) s'.
  Proof.
    move: (flex_rigid_sound x (tree_fvar y) s' s).
    rewrite /flex_flex /flex_rigid /= inE.
    case: eqP => [ -> _ [ <- ] | ]; eauto.
    exists [::]; eauto. by rewrite cats0.
  Qed.

  Lemma unify_seq_sound f : forall ts,
    foldr (fun t => and (forall u s s',
      f t u s = Some s' ->
      exists2 s'', s' = s ++ s'' &
      tree_subst_seq t s' = tree_subst_seq u s')) True ts ->
    forall us s s',
    unify_seq f ts us s = Some s' ->
    exists2 s'', s' = s ++ s'' &
    map (tree_subst_seq^~ s') ts = map (tree_subst_seq^~ s') us.
  Proof.
    elim => [ _ | ? ts IH [ Hf /IH {}IH ] ] [ | ? us ] //= s ? => [ [ <- ] | ].
    - exists [::] => //. by rewrite cats0.
    - case Heq: (unify_seq f ts us s) => [ ? | ] //= /Hf [ ? -> -> ].
      move: (IH _ _ _ Heq) => [ ? -> Hmap ].
      rewrite (map_tree_subst_seq_cat ts) (map_tree_subst_seq_cat us) Hmap.
      move: catA => <-. eauto.
  Qed.

  Lemma tree_unify_inner_sound :
    forall t1 t2 s s',
    tree_unify_inner t1 t2 s = Some s' ->
    exists2 s'', s' = s ++ s'' &
    tree_subst_seq t1 s' = tree_subst_seq t2 s'.
  Proof.
    elim/GenTree.tree_ind =>
      [ [ ? [ [ ? ? ? /flex_flex_sound | ? ? ? /flex_rigid_sound ] | ? ? ? ? /flex_rigid_sound ]
        | ? [ [ ? ? ? /flex_rigid_sound [ ? -> -> ] | ? ? ? ] | ? ? ? ? // ] ]
      | ? ? IH [ [ ? ? ? /flex_rigid_sound [ ? -> -> ] | ? ? ? // ] | ? ? ? ? ] ] /=; eauto.
    - case: eqP => // -> [ <- ].
      exists [::] => //. by rewrite cats0.
    - case: eqP => // <- /(unify_seq_sound _ _ IH) [ ? -> Hmap ].
      rewrite !tree_subst_seq_node Hmap. eauto.
  Qed.

  Fixpoint valid_subst_seq L s : Prop :=
    if s is (x, t) :: s
    then (x \in L) && (x \notin tree_fv t) /\ {subset tree_fv t <= L} /\ valid_subst_seq (rem x L) s
    else True.

  Variable L : seq nat.
  Variable tree_unify_complete :
    forall L',
    size L' < size L ->
    forall s s' t1 t2,
    uniq L' ->
    valid_subst_seq L' s ->
    {subset tree_fv t1 <= L'} ->
    {subset tree_fv t2 <= L'} ->
    tree_subst s' (tree_subst_seq t1 s)
    = tree_subst s' (tree_subst_seq t2 s) ->
    exists sd,
    valid_subst_seq L' (s ++ sd) /\
    unify t1 t2 s = Some (s ++ sd) /\
    exists s0, forall t,
    tree_subst s' t = tree_subst s0 (tree_subst_seq t sd).

  Lemma flex_rigid_complete x t2 : forall s s',
    uniq L ->
    valid_subst_seq L s ->
    x \in L ->
    {subset tree_fv t2 <= L} ->
    tree_subst s' (tree_subst_seq (tree_fvar x) s)
    = tree_subst s' (tree_subst_seq t2 s) ->
    t2 <> tree_fvar x ->
    exists sd,
    valid_subst_seq L (s ++ sd) /\
    flex_rigid x t2 s = Some (s ++ sd) /\
    exists s0, forall t,
    tree_subst s' t = tree_subst s0 (tree_subst_seq t sd).
  Proof.
    move => [ | [ z ? ] ? ] /= s' Huniq =>
      [ ? | [ /andP [ Hz Hoccur ] [ HT Hvalid ] ] ] Hx HT2 Hunifies => [ | ? ].
    - case Hoccur : (x \in tree_fv t2).
      { by rewrite (unifies_occur _ _ _ Hunifies Hoccur). }
      exists [:: (x, t2)] => /=. rewrite Hx Hoccur. do !split => //.
      exists s' => ?.
      rewrite tree_subst_comp.
      apply /tree_subst_ext => z ? /=.
      by case: (@eqP _ z x) => [ -> | ].
    - rewrite Hz Hoccur /=.
      have := tree_unify_complete _ _ _ _ _ _ (rem_uniq _ Huniq) Hvalid _ _ Hunifies.
      case => [ | y | y | ? [ ? [ -> /= ] ] ].
      { rewrite size_rem // prednK //.
        case: posnP => [ /size0nil HL | // ].
        by rewrite HL in Hz. }
      { rewrite rem_filter // mem_filter /=.
        case: (@eqP _ x z) => [ _ | /eqP ? ] /=.
        - case: (@eqP _ y z) => [ -> | ? /HT // ].
          by rewrite (negbTE Hoccur).
        - rewrite inE => /eqP ->.
          by rewrite Hx andbT. }
      { rewrite rem_filter // mem_filter /= => /tree_fv_subst_elim /= [ w ].
        case: (@eqP _ w z) => /= [ _ | /eqP ? ].
        - case: (@eqP _ y z) => /= [ -> | ? /HT // ].
          by rewrite (negbTE Hoccur).
        - rewrite inE => /eqP -> /HT2 ->.
          by rewrite andbT. }
      eauto 6.
  Qed.

  Lemma flex_flex_complete x y s s' :
    uniq L ->
    valid_subst_seq L s ->
    x \in L ->
    y \in L ->
    tree_subst s' (tree_subst_seq (tree_fvar x) s)
    = tree_subst s' (tree_subst_seq (tree_fvar y) s) ->
    exists sd,
    valid_subst_seq L (s ++ sd) /\
    flex_flex x y s = Some (s ++ sd) /\
    exists s0, forall t,
    tree_subst s' t = tree_subst s0 (tree_subst_seq t sd).
  Proof.
    move => ? ? ? ? ?.
    move: (flex_rigid_complete x (tree_fvar y) s s').
    rewrite /flex_rigid /flex_flex /= inE.
    case: (@eqP _ x y) => [ -> | ? ].
    - exists [::]. rewrite cats0. eauto.
    - apply => // [ ? | [ /esym ] // ].
      by rewrite inE => /eqP ->.
  Qed.

  Lemma unify_seq_complete f : forall ts,
    foldr (fun t => and (forall u s s',
      uniq L ->
      valid_subst_seq L s ->
      { subset tree_fv t <= L } ->
      { subset tree_fv u <= L } ->
      tree_subst s' (tree_subst_seq t s) = tree_subst s' (tree_subst_seq u s) ->
      exists sd,
      valid_subst_seq L (s ++ sd) /\
      f t u s = Some (s ++ sd) /\
      exists s0, forall t,
      tree_subst s' t = tree_subst s0 (tree_subst_seq t sd))) True ts ->
    forall us s s',
    uniq L ->
    valid_subst_seq L s ->
    { subset flatten (map tree_fv ts) <= L } ->
    { subset flatten (map tree_fv us) <= L } ->
    map (tree_subst s') (map (tree_subst_seq^~ s) ts)
    = map (tree_subst s') (map (tree_subst_seq^~ s) us) ->
    exists sd,
    valid_subst_seq L (s ++ sd) /\
    unify_seq f ts us s = Some (s ++ sd) /\
    exists s0, forall t,
    tree_subst s' t = tree_subst s0 (tree_subst_seq t sd).
  Proof.
    elim => [ _ | ? ? IH [ Hf /IH {}IH ] ] [ | u us ] //= s s' ? ? => [ _ _ _ | HT1 HT2 [ ? ? ] ].
    - exists [::]. rewrite cats0. eauto.
    - case: (IH us s s') => // [ ? Hin | ? Hin | sd [ ? [ -> /= [ s'' Hgen ] ] ] ].
      { by rewrite HT1 // mem_cat Hin orbT. }
      { by rewrite HT2 // mem_cat Hin orbT. }
      case: (Hf u (s ++ sd) s'') => // [ ? Hin | ? Hin | | sd' [ ] ].
      { by rewrite HT1 // mem_cat Hin. }
      { by rewrite HT2 // mem_cat Hin. }
      { by rewrite !tree_subst_seq_cat -!Hgen. }
      rewrite -!catA => ? [ -> [ s''' Hgen' ] ].
      exists (sd ++ sd'); do !split => //.
      exists s''' => ?.
      by rewrite Hgen Hgen' tree_subst_seq_cat.
  Qed.

  Theorem tree_unify_inner_complete :
    forall t1 t2 s s',
    uniq L ->
    valid_subst_seq L s ->
    { subset tree_fv t1 <= L } ->
    { subset tree_fv t2 <= L } ->
    tree_subst s' (tree_subst_seq t1 s) = tree_subst s' (tree_subst_seq t2 s) ->
    exists sd,
    valid_subst_seq L (s ++ sd) /\
    tree_unify_inner t1 t2 s = Some (s ++ sd) /\
    exists s0, forall t,
    tree_subst s' t = tree_subst s0 (tree_subst_seq t sd).
  Proof.
    elim/GenTree.tree_ind => [ [ ? | x ] | ? ? ? ] [ [ ? | y ] | ? ? ] /= ? ? ? ? HT1 HT2 Hunifies.
    - apply /flex_flex_complete => //; [ apply /HT1 | apply /HT2 ]; by rewrite inE.
    - apply /flex_rigid_complete => //. apply /HT1. by rewrite inE.
    - apply /flex_rigid_complete => //. apply /HT1. by rewrite inE.
    - apply /flex_rigid_complete => //. apply /HT2. by rewrite inE.
    - case: (@eqP _ x y) => [ _ | ? ].
      + exists [::]. rewrite cats0. eauto.
      + move: Hunifies. by rewrite !tree_subst_seq_bvar /= => -[ ].
    - move: Hunifies. by rewrite tree_subst_seq_bvar tree_subst_seq_node.
    - apply /flex_rigid_complete => //. apply /HT2. by rewrite inE.
    - move: Hunifies. by rewrite tree_subst_seq_bvar tree_subst_seq_node.
    - move: Hunifies. rewrite !tree_subst_seq_node /= => -[ <- ? ].
      rewrite eqxx. exact: unify_seq_complete.
  Qed.

  Definition bound_subst_seq : seq (nat * tree) -> Prop :=
    foldr (fun '(_, t) => and {subset tree_bv t <= L}) True.

  Hypothesis tree_bv_unify :
    forall t1 t2 s s',
    bound_subst_seq s ->
    {subset tree_bv t1 <= L} ->
    {subset tree_bv t2 <= L} ->
    unify t1 t2 s = Some s' ->
    bound_subst_seq s'.

  Lemma flex_rigid_bound x t2 s' : forall s,
    bound_subst_seq s ->
    {subset tree_bv t2 <= L} ->
    flex_rigid x t2 s = Some s' ->
    bound_subst_seq s'.
  Proof.
    move => [ ? ? /= | [ z ? ] s /= [ HT ? ] HT2 ].
    - by case: ifP => // _ [ <- ].
    - case Hunify: (unify _ _ s) => [ ? | ] // [ <- ].
      split; eauto.
      apply: (tree_bv_unify _ _ _ _ _ _ _ Hunify) => // ? => [ | /tree_bv_subst_elim [ /HT2 // | [ y /= ] ] ].
      + by case: (x == z) => // /HT.
      + by case: (y == z) => // /HT.
  Qed.

  Lemma flex_flex_bound x y s s' :
    bound_subst_seq s ->
    flex_flex x y s = Some s' ->
    bound_subst_seq s'.
  Proof.
    move: (flex_rigid_bound x (tree_fvar y) s' s).
    rewrite /flex_rigid /flex_flex /= inE.
    case: (x == y) => [ _ ? [ <- ] // | Hflex_rigid ? ].
    exact /Hflex_rigid.
  Qed.

  Lemma unify_seq_bound f : forall ts,
    foldr (fun t => and (forall u s s',
      bound_subst_seq s ->
      {subset tree_bv t <= L} ->
      {subset tree_bv u <= L} ->
      f t u s = Some s' ->
      bound_subst_seq s')) True ts ->
    forall us s s',
    bound_subst_seq s ->
    {subset flatten (map tree_bv ts) <= L} ->
    {subset flatten (map tree_bv us) <= L} ->
    unify_seq f ts us s = Some s' ->
    bound_subst_seq s'.
  Proof.
    elim => [ _ | ? ts IH [ Hf /IH {}IH ] ] [ | ? us ] //= s ? => [ ? _ _ [ <- ] // | ? HT1 HT2 ].
    case Hunify: (unify_seq f ts us s) => [ ? | ] //=.
    apply /Hf => [ | ? Hin | ? Hin ].
    - apply: (IH _ _ _ _ _ _ Hunify) => // ? Hin;
      [ apply /HT1 | apply /HT2 ]; by rewrite mem_cat Hin orbT.
    - apply /HT1. by rewrite mem_cat Hin.
    - apply /HT2. by rewrite mem_cat Hin.
  Qed.

  Lemma tree_unify_inner_bound : forall t1 t2 s s',
    bound_subst_seq s ->
    {subset tree_bv t1 <= L} ->
    {subset tree_bv t2 <= L} ->
    tree_unify_inner t1 t2 s = Some s' ->
    bound_subst_seq s'.
  Proof.
    elim/GenTree.tree_ind =>
      [ [ ? [ [ ? ? ? ? ? ? /flex_flex_bound | ? ? ? ? ? ? /flex_rigid_bound ] | ? ? ? ? ? ? ? /flex_rigid_bound ]
        | x [ [ ? ? ? ? ? ? /flex_rigid_bound | y ? ? ? ? ? ] | ? ? ? ? ? ? ? // ] ]
      | n ? ? [ [ ? ? ? ? ? ? /flex_rigid_bound | ? ? ? ? ? ? // ] | m ? ? ? ? ? ? ] ] /=; eauto.
    - by case: (x == y) => // -[ <- ].
    - case: (n == m) => //. exact: unify_seq_bound.
  Qed.
End UnifyInner.

Fixpoint tree_unify_outer n t1 t2 s :=
  if n is n.+1
  then tree_unify_inner (tree_unify_outer n) t1 t2 s
  else if t1 == t2 then Some s else None.

Lemma tree_unify_outer_sound : forall n t1 t2 s s',
  tree_unify_outer n t1 t2 s = Some s' ->
  exists2 s'', s' = s ++ s'' &
  tree_subst_seq t1 s' = tree_subst_seq t2 s'.
Proof.
  elim => /= [ t1 t2 ? ? | ? /tree_unify_inner_sound // ].
  case: (@eqP _ t1 t2) => // -> [ <- ]. exists [::] => //. by rewrite cats0.
Qed.

Lemma tree_unify_outer_complete :
  forall L n s s' t1 t2,
  size L <= n ->
  uniq L ->
  valid_subst_seq L s ->
  { subset tree_fv t1 <= L } ->
  { subset tree_fv t2 <= L } ->
  tree_subst s' (tree_subst_seq t1 s) = tree_subst s' (tree_subst_seq t2 s) ->
  exists sd,
  valid_subst_seq L (s ++ sd) /\
  tree_unify_outer n t1 t2 s = Some (s ++ sd) /\
  exists s0, forall t,
  tree_subst s' t = tree_subst s0 (tree_subst_seq t sd).
Proof.
  elim /(well_founded_induction (Wf_nat.well_founded_ltof _ (@size nat)))
    => ? IH n ? ? t1 t2 Hleq ? ? HT1 HT2 Hunifies.
  case: (posnP n) Hleq => [ -> | Hpos ] Hleq /=.
  - rewrite (_ : t1 == t2).
    { exists [::]. rewrite cats0 /=. eauto. }
    move: leqn0 Hleq HT1 HT2 Hunifies => -> /eqP /size0nil -> HT1 HT2.
    by rewrite !tree_subst_seq_tree_subst !tree_subst_comp !tree_subst_fvar_eq => [ -> | ? /HT2 | ? /HT1 ].
  - rewrite -(prednK Hpos) /=.
    apply /tree_unify_inner_complete => // ? Hlt ? ? ? ?.
    apply /IH.
    + exact /ltP.
    + rewrite -ltnS (prednK Hpos).
      exact: (leq_trans Hlt).
Qed.

Lemma tree_unify_outer_bound L :
  forall n t1 t2 s s',
  bound_subst_seq L s ->
  {subset tree_bv t1 <= L} ->
  {subset tree_bv t2 <= L} ->
  tree_unify_outer n t1 t2 s = Some s' ->
  bound_subst_seq L s'.
Proof.
  elim => /= [ t1 t2 ? ? | ? ? ].
  - by case: (t1 == t2) => // ? ? ? [ <- ].
  - exact /tree_unify_inner_bound.
Qed.

Definition tree_unify t1 t2 :=
  omap (fun s => tree_subst_seq^~s \o (fun x => tree_fvar x))
    (tree_unify_outer (size (tree_fv t1 ++ tree_fv t2)) t1 t2 [::]).

Lemma valid_subst_seq_fv : forall s L,
  uniq L ->
  valid_subst_seq L s ->
  forall x t, x \in tree_fv (tree_subst_seq t s) -> (x \in tree_fv t) || (x \in L).
Proof.
  elim => /= [ ? ? ? ? ? -> // | [ y ? ] ? IH ? Huniq [ /andP [ ? ? ] [ HT0 Hvalid ] ] ? ? /(IH _ (rem_uniq _ Huniq) Hvalid) /orP [ /tree_fv_subst_elim /= [ x ] | ] ].
  - case: (@eqP _ x y) => /= [ -> /HT0 -> | ? ].
    + by rewrite orbT.
    + by rewrite inE => /eqP -> ->.
  - rewrite (rem_filter _ Huniq) mem_filter => /= /andP [ ? -> ].
    by rewrite orbT.
Qed.

Theorem tree_unify_sound t1 t2 s :
  tree_unify t1 t2 = Some s ->
  tree_subst s t1 = tree_subst s t2.
Proof.
  rewrite /tree_unify.
  case Hunify: (tree_unify_outer _ t1 t2 [::]) => [ ? | ] // [ <- ].
  move: (tree_unify_outer_sound _ _ _ _ _ Hunify) => /= [ ? [ ?  ] ].
  by rewrite !tree_subst_seq_tree_subst.
Qed.

Lemma tree_unify_complete_aux t1 t2 s :
  tree_subst s t1 = tree_subst s t2 ->
  exists s', tree_unify t1 t2 = Some s' /\
  (exists s0, forall t, tree_subst s t = tree_subst s0 (tree_subst s' t)) /\
  (forall x y, x \in tree_fv (s' y) -> x = y \/ x \in tree_fv t1 \/ x \in tree_fv t2).
Proof.
  rewrite /tree_unify => ?.
  case: (tree_unify_outer_complete (undup (tree_fv t1 ++ tree_fv t2)) (size (tree_fv t1 ++ tree_fv t2)) [::] s t1 t2)
    => //= [ | | ? | ? | sd [ Hvalid [ -> [ s0 Hgen ] ] ] ].
  - by rewrite size_undup.
  - exact: undup_uniq.
  - by rewrite mem_undup mem_cat => ->.
  - rewrite mem_undup mem_cat => ->. exact: orbT.
  - exists (tree_subst_seq^~sd \o (fun x => tree_fvar x)).
    split => //; split => [ | ? ? /(valid_subst_seq_fv _ _ (undup_uniq _) Hvalid) /= /orP [ ] ].
    + exists s0 => ?. by rewrite Hgen tree_subst_seq_tree_subst.
    + rewrite inE => /eqP; eauto.
    + rewrite mem_undup mem_cat => /orP [ ? | ? ]; eauto.
Qed.

Theorem tree_unify_complete t1 t2 s :
  tree_subst s t1 = tree_subst s t2 ->
  exists s', tree_unify t1 t2 = Some s' /\
  exists s0, forall t, tree_subst s t = tree_subst s0 (tree_subst s' t).
Proof.
  move => /tree_unify_complete_aux [ s' [ -> [ ? _ ] ] ].
  by exists s'.
Qed.

Theorem tree_fv_unify t1 t2 s (Hunify : tree_unify t1 t2 = Some s) :
  forall x y, x \in tree_fv (s y) -> x = y \/ x \in tree_fv t1 \/ x \in tree_fv t2.
Proof.
  by move: (tree_unify_sound _ _ _ Hunify) (Hunify) => /tree_unify_complete_aux [ ? [ -> [ ] ] ] _ ? [ <- ].
Qed.

Theorem tree_bv_unify t1 t2 s :
  tree_unify t1 t2 = Some s ->
  forall x y, y \in tree_bv (s x) -> y \in tree_bv t1 \/ y \in tree_bv t2.
Proof.
  rewrite /tree_unify.
  have H : forall s L, bound_subst_seq L s -> forall x t, { subset tree_bv t <= L } -> x \in tree_bv (tree_subst_seq t s) -> x \in L.
  { elim => [ ? ? ? ? | [ y ? ] ? IH ? /= [ HT0 ? ] ? ? HT  ].
    - apply.
    - apply /IH => // ? /tree_bv_subst_elim [ /HT | [ x ] ] //=.
      by case: (x == y) => // /HT0. }
  case Hunify: (tree_unify_outer _ t1 t2 [::]) => [ ? | ] // [ <- ] ? x Hbv.
  have : x \in tree_bv t1 ++ tree_bv t2.
  { apply: H Hbv => //.
    apply: tree_unify_outer_bound Hunify => // ?; rewrite mem_cat => -> //.
    by rewrite orbT. }
  rewrite mem_cat => /orP [ ? | ? ]; eauto.
Qed.
