(** * Least fixpoints and the dual companion

  The tower and companion of [b] in the dual lattice.
  After Schäfer and Smolka, Tower Induction and Up-to Techniques for CCS with
  Fixed Points, RAMiCS 2017 (companion_mu.v, Corollary 35). *)

Require Import lattice tower companion.
Set Implicit Arguments.

Section s.
 Context {X} {L: CompleteLattice X}.

 Abbreviation D := (@Dual X L).

 Program Definition dualize (f: mon X): @mon X D := {| body := f |}.
 Next Obligation. intros x y H. cbn in *. now apply f. Qed.

 Variable b: mon X.
 Abbreviation b' := (dualize b).

 (** ** the least fixpoint *)

 Definition lfp := @tower.gfp X D b'.

 Theorem lfp_fp: b lfp == lfp.
 Proof. exact (@tower.gfp_fp X D b'). Qed.

 Theorem lfp_leq x: b x <= x -> lfp <= x.
 Proof. exact (@tower.leq_gfp X D b' x). Qed.

 (** ** the initial chain *)

 Abbreviation CoChain := (@tower.Chain X D b').

 Definition sup_closed (P: X -> Prop) := forall T, T <= P -> P (sup T).

 Proposition cotower (P: X -> Prop):
   sup_closed P ->
   (forall x: CoChain, P (elem x) -> P (b (elem x))) ->
   forall x: CoChain, P (elem x).
 Proof. exact (@tower.tower X D b' P). Qed.

 Lemma b_cochain (x: CoChain): elem x <= b (elem x).
 Proof. exact (@tower.b_chain X D b' x). Qed.

 Lemma lfp_cochain (x: CoChain): elem x <= lfp.
 Proof. exact (@tower.gfp_chain X D b' x). Qed.

 (** ** the dual companion *)

 Program Definition l: mon X := {| body := @companion.t X D b' |}.
 Next Obligation. intros x y H. exact (@Hbody X D _ y x H). Qed.

 Lemma l_dec x: l x <= x.
 Proof. exact (@companion.id_t X D b' x). Qed.

 Lemma l_idem x: l (l x) == l x.
 Proof. exact (@companion.t_idem X D b' x). Qed.

 Lemma l_compat: b ° l <= l ° b.
 Proof. intro x. exact (@companion.compat_t X D b' x). Qed.

 Lemma l_b x: b (l x) == l (b (l x)).
 Proof. exact (@companion.bt_tbt X D b' x). Qed.

 Lemma l_unfold x: l x <= b (l x).
 Proof. exact (@companion.bt_t X D b' x). Qed.

 Lemma l_cochain (x: CoChain): elem x <= l (elem x).
 Proof. exact (@chain.t_chain X D b' x). Qed.

 Lemma Cl x: exists c: CoChain, elem c == l x.
 Proof.
   destruct (@chain.Ct X D b' x) as [c [Cc E]].
   exists (tower.chain Cc). exact E.
 Qed.

 Theorem lfp_l: lfp == l top.
 Proof. symmetry. exact (@chain.gfp_tower X D b'). Qed.

 (** ** functions above the dual companion *)

 Proposition leq_l (g: mon X): l <= g <-> forall x: CoChain, elem x <= g (elem x).
 Proof. exact (@chain.leq_t' X D b' (dualize g)). Qed.

 Corollary l_upto (g: mon X):
   (forall x: CoChain, elem x <= g (elem x) -> b (elem x) <= g (b (elem x))) ->
   l <= g.
 Proof.
   intro H. apply leq_l. refine (@cotower (fun x => x <= g x) _ H).
   exact (@tower.inf_closed_leq X D (dualize g)).
 Qed.

End s.
