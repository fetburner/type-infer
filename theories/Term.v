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
  elim: t r r' H => [ | ? | ? | ? IH | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? IH2 ] ? ? Hr //=.
  - by rewrite Hr.
  - congr trm_abs; apply: IH => ?; apply: eq_upren => _; exact: Hr.
  - by rewrite (IH1 _ _ Hr) (IH2 _ _ Hr).
  - by rewrite (IH _ _ Hr).
  - by rewrite (IH _ _ Hr).
  - by rewrite (IH1 _ _ Hr) (IH2 _ _ Hr).
  - rewrite (IH1 _ _ Hr); congr trm_let; apply: IH2 => ?; apply: eq_upren => _; exact: Hr.
Qed.

Program Instance TrmRenameLemmas : RenameLemmas trm.
Next Obligation.
  elim: t => //= [ ? ? | ? -> ? -> | ? -> | ? -> | ? -> ? -> | ? -> ? ? ] //.
  - congr trm_abs; exact: rename_id_upren.
  - congr trm_let; exact: rename_id_upren.
Qed.
Next Obligation.
  elim: t r r' => //= [ ? ? | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? ? ] ? ?.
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
  elim: t s s' H => [ | ? | ? | ? IH | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? IH2 ] ? ? Hs //=.
  - congr trm_abs; apply: IH => ?; apply: eq_up => _; exact: Hs.
  - by rewrite (IH1 _ _ Hs) (IH2 _ _ Hs).
  - by rewrite (IH _ _ Hs).
  - by rewrite (IH _ _ Hs).
  - by rewrite (IH1 _ _ Hs) (IH2 _ _ Hs).
  - rewrite (IH1 _ _ Hs); congr trm_let; apply: IH2 => ?; apply: eq_up => _; exact: Hs.
Qed.

Program Instance TrmSubstLemmas : SubstLemmas trm.
Next Obligation.
  elim: t => //= [ ? ? | ? -> ? -> | ? -> | ? -> | ? -> ? -> | ? -> ? ? ] //.
  - congr trm_abs; exact: subst_id_up.
  - congr trm_let; exact: subst_id_up.
Qed.
Next Obligation.
  elim: t r => //= [ ? ? | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? ? ] ?.
  - congr trm_abs; exact: rename_subst_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: rename_subst_up.
Qed.
Next Obligation.
  elim: t r s => //= [ ? ? | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? ? ] ? ?.
  - congr trm_abs; exact: subst_rename_comp_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: subst_rename_comp_up.
Qed.
Next Obligation.
  elim: t r s => //= [ ? ? | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? ? ] ? ?.
  - congr trm_abs; exact: rename_subst_comp_up.
  - by rewrite IH1 IH2.
  - by rewrite IH.
  - by rewrite IH.
  - by rewrite IH1 IH2.
  - rewrite IH1; congr trm_let; exact: rename_subst_comp_up.
Qed.

Program Instance TrmSubstCompLemmas : SubstCompLemmas trm.
Next Obligation.
  elim: t s s' => //= [ ? ? | ? IH1 ? IH2 | ? IH | ? IH | ? IH1 ? IH2 | ? IH1 ? ? ] ? ?.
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
      onth H l = Some v ->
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

Hint Constructors cbv : core.

(* n steps of reduction. *)
Fixpoint cbv_n n H t H' t' : Prop :=
  if n is n'.+1 then exists H1 t1, cbv H t H1 t1 /\ cbv_n n' H1 t1 H' t'
  else H' = H /\ t' = t.

Lemma cbv_valueF {H t H' t'} :
  cbv H t H' t' ->
  value t = false.
Proof. by case. Qed.

Lemma cbv_inv H t H' t' :
  cbv H t H' t' ->
  match t with
  | trm_app t1 t2 =>
      if value t1 then
        if value t2 then exists2 t11, t1 = trm_abs t11 & H' = H /\ t' = subst (scons t2 var) t11
        else exists2 t2', cbv H t2 H' t2' & t' = trm_app t1 t2'
      else exists2 t1', cbv H t1 H' t1' & t' = trm_app t1' t2
  | trm_ref t1 =>
      if value t1 then H' = rcons H t1 /\ t' = trm_loc (size H)
      else exists2 t1', cbv H t1 H' t1' & t' = trm_ref t1'
  | trm_deref t1 =>
      if value t1 then exists2 l, t1 = trm_loc l & H' = H /\ onth H l = Some t'
      else exists2 t1', cbv H t1 H' t1' & t' = trm_deref t1'
  | trm_update t1 t2 =>
      if value t1 then
        if value t2 then exists2 l, t1 = trm_loc l & H' = set_nth trm_unit H l t2 /\ t' = trm_unit
        else exists2 t2', cbv H t2 H' t2' & t' = trm_update t1 t2'
      else exists2 t1', cbv H t1 H' t1' & t' = trm_update t1' t2
  | trm_let t1 t2 =>
      if value t1 then H' = H /\ t' = subst (scons t1 var) t2
      else exists2 t1', cbv H t1 H' t1' & t' = trm_let t1' t2
  | _ => False
  end.
Proof.
  case=> {t H' t'} /= [ t11 ? -> | ? ? t1' ? Hc | ? ? ? t2' -> Hc
    | ? -> | ? ? t' Hc | l ? ? | ? ? t' Hc
    | l ? -> | ? ? t1' ? Hc | ? ? ? t2' -> Hc
    | ? ? -> | ? ? t1' ? Hc ] //.
  - by exists t11.
  - by rewrite (cbv_valueF Hc); exists t1'.
  - by rewrite (cbv_valueF Hc); exists t2'.
  - by rewrite (cbv_valueF Hc); exists t'.
  - by exists l.
  - by rewrite (cbv_valueF Hc); exists t'.
  - by exists l.
  - by rewrite (cbv_valueF Hc); exists t1'.
  - by rewrite (cbv_valueF Hc); exists t2'.
  - by rewrite (cbv_valueF Hc); exists t1'.
Qed.

Lemma cbv_det H t H' t' :
  cbv H t H' t' ->
  forall H'' t'', cbv H t H'' t'' -> H' = H'' /\ t' = t''.
Proof.
  elim=> {t H' t'} /= [ ? ? Hv | ? ? ? ? Hc IH | ? ? ? ? Hv Hc IH
    | ? Hv | ? ? ? Hc IH | ? ? Hl | ? ? ? Hc IH
    | ? ? Hv | ? ? ? ? Hc IH | ? ? ? ? Hv Hc IH
    | ? ? Hv | ? ? ? ? Hc IH ] ? ? /cbv_inv /=.
  - by rewrite Hv => -[ ? [ <- ] [ -> -> ] ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv => -[ -> -> ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by case=> ? [ <- ] [ -> ]; rewrite Hl => -[ -> ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv => -[ ? [ <- ] [ -> -> ] ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
  - by rewrite Hv => -[ -> -> ].
  - by rewrite (cbv_valueF Hc) => -[ ? /IH [ -> -> ] -> ].
Qed.
