From mathcomp Require Import boot.

(* Fresh type variables are picked above the maximum of the variables in use. *)
Definition maximum := foldr maxn 0.

Lemma maximum_sup : forall xs x, x \in xs -> x <= maximum xs.
Proof.
  elim => //= ? ? IH ?.
  rewrite in_cons => /orP [ /eqP <- | /IH ];
  rewrite leq_max ?leqnn // => ->.
  by rewrite orbT.
Qed.

Lemma fresh_notin k (xs : seq nat) y :
  (forall x, x \in xs -> x <= k) -> k.+1 + y \notin xs.
Proof. move => Hk. apply /negP => /Hk. by rewrite addSn ltnNge leq_addr. Qed.

Definition gensym V := (maximum V).+1.

Lemma gensym_fresh V : gensym V \notin V.
Proof. rewrite -[gensym V]addn0. exact /fresh_notin /maximum_sup. Qed.

Lemma gensym_sub V : {subset V <= gensym V :: V}.
Proof. move => ?. exact: predU1r. Qed.

Lemma gensym_neq {V y} : y \in V -> (y == gensym V) = false.
Proof. move => ?. by apply: (contraNF _ (gensym_fresh V)) => /eqP <-. Qed.
