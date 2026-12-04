From mathcomp Require Import boot.
From Corelib Require Import Program.Tactics.
Require Import Util.

Inductive trm :=
  | trm_unit
  | trm_var (n : nat)
  | trm_loc (l : nat)
  | trm_abs (t : trm)
  | trm_app (t1 t2 : trm)
  | trm_ref (t : trm)
  | trm_deref (t : trm)
  | trm_update (t1 t2 : trm)
  | trm_let (t1 t2 : trm).

Fixpoint trm_rename r t :=
  match t with
  | trm_unit => trm_unit
  | trm_var n => trm_var (r n)
  | trm_loc l => trm_loc l
  | trm_abs t => trm_abs (trm_rename (upren r) t)
  | trm_app t1 t2 => trm_app (trm_rename r t1) (trm_rename r t2)
  | trm_ref t1 => trm_ref (trm_rename r t1)
  | trm_deref t1 => trm_deref (trm_rename r t1)
  | trm_update t1 t2 => trm_update (trm_rename r t1) (trm_rename r t2)
  | trm_let t1 t2 => trm_let (trm_rename r t1) (trm_rename (upren r) t2)
  end.

Program Instance TrmRename : Rename trm :=
  { var := trm_var; rename := trm_rename }.
Next Obligation.
  elim: t r r' H => [ | n | l | t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] r r' Hr //=.
  - by rewrite Hr.
  - congr trm_abs; apply: IH => x; apply: eq_upren => _; exact: Hr.
  - by rewrite (IH1 _ _ Hr) (IH2 _ _ Hr).
  - by rewrite (IH _ _ Hr).
  - by rewrite (IH _ _ Hr).
  - by rewrite (IH1 _ _ Hr) (IH2 _ _ Hr).
  - rewrite (IH1 _ _ Hr); congr trm_let; apply: IH2 => x; apply: eq_upren => _; exact: Hr.
Qed.

Program Instance TrmRenameLemmas : RenameLemmas trm.
Next Obligation.
  elim: t => //= [ t IH | t1 -> t2 -> | t -> | t -> | t1 -> t2 -> | t1 -> t2 IH ] //.
  - congr trm_abs; exact: rename_id_upren.
  - congr trm_let; exact: rename_id_upren.
Qed.
Next Obligation.
  elim: t r r' => //= [ t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] r r'.
  - congr trm_abs; exact: rename_rename_comp_upren.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: rename_rename_comp_upren.
Qed.

Fixpoint trm_subst s t :=
  match t with
  | trm_unit => trm_unit
  | trm_var n => s n
  | trm_loc l => trm_loc l
  | trm_abs t => trm_abs (trm_subst (up s) t)
  | trm_app t1 t2 => trm_app (trm_subst s t1) (trm_subst s t2)
  | trm_ref t => trm_ref (trm_subst s t)
  | trm_deref t => trm_deref (trm_subst s t)
  | trm_update t1 t2 => trm_update (trm_subst s t1) (trm_subst s t2)
  | trm_let t1 t2 => trm_let (trm_subst s t1) (trm_subst (up s) t2)
  end.

Program Instance TrmSubst : Subst trm := { subst := trm_subst }.
Next Obligation.
  elim: t s s' H => [ | n | l | t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] s s' Hs //=.
  - congr trm_abs; apply: IH => x; apply: eq_up => _; exact: Hs.
  - by rewrite (IH1 _ _ Hs) (IH2 _ _ Hs).
  - by rewrite (IH _ _ Hs).
  - by rewrite (IH _ _ Hs).
  - by rewrite (IH1 _ _ Hs) (IH2 _ _ Hs).
  - rewrite (IH1 _ _ Hs); congr trm_let; apply: IH2 => x; apply: eq_up => _; exact: Hs.
Qed.

Program Instance TrmSubstLemmas : SubstLemmas trm.
Next Obligation.
  elim: t => //= [ t IH | t1 -> t2 -> | t -> | t -> | t1 -> t2 -> | t1 -> t2 IH ] //.
  - congr trm_abs; exact: subst_id_up.
  - congr trm_let; exact: subst_id_up.
Qed.
Next Obligation.
  elim: t r => //= [ t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] r.
  - congr trm_abs; exact: rename_subst_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: rename_subst_up.
Qed.
Next Obligation.
  elim: t r s => //= [ t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] r s.
  - congr trm_abs; exact: subst_rename_comp_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: subst_rename_comp_up.
Qed.
Next Obligation.
  elim: t r s => //= [ t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] r s.
  - congr trm_abs; exact: rename_subst_comp_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: rename_subst_comp_up.
Qed.

Program Instance TrmSubstLemmas' : SubstLemmas' trm.
Next Obligation.
  elim: t s s' => //= [ t IH | t1 IH1 t2 IH2 | t IH | t IH | t1 IH1 t2 IH2 | t1 IH1 t2 IH2 ] s s'.
  - congr trm_abs; exact: subst_subst_comp_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: subst_subst_comp_up.
Qed.

Definition value v :=
  match v with
  | trm_unit => true
  | trm_abs _ => true
  | trm_loc _ => true
  | _ => false
  end.

Lemma value_rename : forall r v, value (rename r v) = value v.
Proof. by move => ? [ ]. Qed.

Lemma value_subst : forall s v, value v -> value (subst s v).
Proof. by move => ? [ ]. Qed.

Inductive cbv H : trm -> seq trm -> trm -> Prop :=
  | cbv_app t11 v2 :
      value v2 ->
      cbv H (trm_app (trm_abs t11) v2) H (subst (scons v2 var) t11)
  | cbv_app_1 H' t1 t1' t2 :
      cbv H t1 H' t1' ->
      cbv H (trm_app t1 t2) H' (trm_app t1' t2)
  | cbv_app_2 H' v1 t2 t2' :
      value v1 ->
      cbv H t2 H' t2' ->
      cbv H (trm_app v1 t2) H' (trm_app v1 t2')
  | cbv_ref v :
      value v ->
      cbv H (trm_ref v) (rcons H v) (trm_loc (size H))
  | cbv_ref_1 H' t t' :
      cbv H t H' t' ->
      cbv H (trm_ref t) H' (trm_ref t')
  | cbv_deref l v :
      (forall d, nth d H l = v) ->
      cbv H (trm_deref (trm_loc l)) H v
  | cbv_deref_1 H' t t' :
      cbv H t H' t' ->
      cbv H (trm_deref t) H' (trm_deref t')
  | cbv_update l v2 :
      value v2 ->
      cbv H (trm_update (trm_loc l) v2) (set_nth trm_unit H l v2) trm_unit
  | cbv_update_1 H' t1 t1' t2 :
      cbv H t1 H' t1' ->
      cbv H (trm_update t1 t2) H' (trm_update t1' t2)
  | cbv_update_2 H' v1 t2 t2' :
      value v1 ->
      cbv H t2 H' t2' ->
      cbv H (trm_update v1 t2) H' (trm_update v1 t2')
  | cbv_let v1 t2 :
      value v1 ->
      cbv H (trm_let v1 t2) H (subst (scons v1 var) t2)
  | cbv_let_1 H' t1 t1' t2 :
      cbv H t1 H' t1' ->
      cbv H (trm_let t1 t2) H' (trm_let t1' t2).

Hint Constructors cbv.

Lemma cbv_valueF {H t H' t'} :
  cbv H t H' t' ->
  value t = false.
Proof. by case. Qed.

Lemma cbv_inv H t H' t' :
  cbv H t H' t' ->
  match t with
  | trm_app t1 t2 =>
      if ~~ value t1 then exists2 t1', cbv H t1 H' t1' & t' = trm_app t1' t2
      else if ~~ value t2 then exists2 t2', cbv H t2 H' t2' & t' = trm_app t1 t2'
      else exists2 t11, t1 = trm_abs t11 & H' = H /\ t' = subst (scons t2 var) t11
  | trm_ref t1 =>
      if ~~ value t1 then exists2 t1', cbv H t1 H' t1' & t' = trm_ref t1'
      else H' = rcons H t1 /\ t' = trm_loc (size H)
  | trm_deref t1 =>
      if ~~ value t1 then exists2 t1', cbv H t1 H' t1' & t' = trm_deref t1'
      else exists2 l, t1 = trm_loc l & H' = H /\ forall d, nth d H l = t'
  | trm_update t1 t2 =>
      if ~~ value t1 then exists2 t1', cbv H t1 H' t1' & t' = trm_update t1' t2
      else if ~~ value t2 then exists2 t2', cbv H t2 H' t2' & t' = trm_update t1 t2'
      else exists2 l, t1 = trm_loc l & H' = set_nth trm_unit H l t2 /\ t' = trm_unit
  | trm_let t1 t2 =>
      if ~~ value t1 then exists2 t1', cbv H t1 H' t1' & t' = trm_let t1' t2
      else H' = H /\ t' = subst (scons t1 var) t2
  | _ => False
  end.
Proof.
  case=> {t H' t'} /=.
  - by move=> t11 v2 ->; exists t11.
  - by move=> H' t1 t1' t2 Hc; rewrite (cbv_valueF Hc); exists t1'.
  - by move=> H' v1 t2 t2' -> Hc; rewrite (cbv_valueF Hc); exists t2'.
  - by move=> v ->.
  - by move=> H' t t' Hc; rewrite (cbv_valueF Hc); exists t'.
  - by move=> l v Hnth; exists l.
  - by move=> H' t t' Hc; rewrite (cbv_valueF Hc); exists t'.
  - by move=> l v2 ->; exists l.
  - by move=> H' t1 t1' t2 Hc; rewrite (cbv_valueF Hc); exists t1'.
  - by move=> H' v1 t2 t2' -> Hc; rewrite (cbv_valueF Hc); exists t2'.
  - by move=> v1 t2 ->.
  - by move=> H' t1 t1' t2 Hc; rewrite (cbv_valueF Hc); exists t1'.
Qed.

Lemma cbv_det H t H' t' :
  cbv H t H' t' ->
  forall H'' t'', cbv H t H'' t'' -> H' = H'' /\ t' = t''.
Proof.
  elim=> {t H' t'} /= [ t11 v2 Hv | H' t1 t1' t2 Hc IH | H' v1 t2 t2' Hv Hc IH
    | v Hv | H' t t' Hc IH | l v Hnth | H' t t' Hc IH
    | l v2 Hv | H' t1 t1' t2 Hc IH | H' v1 t2 t2' Hv Hc IH
    | v1 t2 Hv | H' t1 t1' t2 Hc IH ] H'' t'' /cbv_inv /=.
  - by rewrite Hv => -[ ? [ <- ] [ -> -> ] ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv => -[ -> -> ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by case=> ? [ <- ] [ -> Hnth' ]; rewrite -(Hnth trm_unit) -(Hnth' trm_unit).
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv => -[ ? [ <- ] [ -> -> ] ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv => -[ -> -> ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
Qed.
