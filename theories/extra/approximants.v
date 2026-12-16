(** * The dual companion and the finite approximants

  For [b] continuous on families of finite approximants, the dual companion
  is the supremum of the approximants below its argument.
  Abstracted from Schäfer and Smolka, Tower Induction and Up-to Techniques for
  CCS with Fixed Points, RAMiCS 2017 (companion_size.v, stated there for
  typing in System F). *)

Require Import lattice tower companion dual.
Set Implicit Arguments.

Section s.
 Context {X} {L: CompleteLattice X}.
 Variable b: mon X.

 Fixpoint A n := match n with O => bot | S n => b (A n) end.

 Lemma A_S n: A n <= A (S n).
 Proof. induction n; cbn. apply leq_bx. now apply b. Qed.

 Lemma A_mon m n: (m <= n)%nat -> A m <= A n.
 Proof. induction 1. reflexivity. now rewrite IHle, A_S. Qed.

 Lemma A_cochain n: exists c: @tower.Chain X Dual (dualize b), elem c == A n.
 Proof.
   induction n as [|n [c E]].
   - exists (@tower.chain X Dual (dualize b) _ (@tower.Cinf X Dual (dualize b) (fun _ => False) (fun _ F => match F with end))).
     apply antisym; cbn; [apply sup_spec; tauto | apply leq_bx].
   - exists (@tower.chain_b X Dual (dualize b) c). cbn. now rewrite E.
 Qed.

 Program Definition approx: mon X :=
   {| body x := sup (fun y => exists n, A n <= x /\ y = A n) |}.
 Next Obligation.
   intros x y H. apply sup_spec. intros z [n [Hn ->]].
   apply leq_xsup. exists n. split; trivial. now rewrite Hn.
 Qed.

 Lemma approx_l: approx <= l b.
 Proof.
   intro x. apply sup_spec. intros y [n [Hn ->]].
   destruct (A_cochain n) as [c E]. rewrite <-E in Hn |- *.
   rewrite (l_cochain c). now apply (l b).
 Qed.

 Hypothesis cont: forall N: nat -> Prop,
   (forall m n, (m <= n)%nat -> N n -> N m) ->
   b (sup (fun y => exists n, N n /\ y = A n)) <=
   sup (fun y => exists n, N n /\ y = b (A n)).

 Lemma l_approx: l b <= approx.
 Proof.
   apply l_upto. intros c H. rewrite H at 1. cbn.
   rewrite (cont (fun n => A n <= elem c)).
   - apply sup_spec. intros y [n [Hn ->]].
     apply leq_xsup. exists (S n). split; trivial. cbn. now apply b.
   - intros m n mn Hn. now rewrite (A_mon mn).
 Qed.

 Theorem l_approx_eq: l b == approx.
 Proof. apply antisym. apply l_approx. apply approx_l. Qed.

 Corollary kleene: lfp b == sup (fun y => exists n, y = A n).
 Proof.
   rewrite lfp_l, (l_approx_eq top). cbn. apply antisym.
   - apply sup_spec. intros y [n [_ ->]]. apply leq_xsup. now exists n.
   - apply sup_spec. intros y [n ->]. apply leq_xsup. exists n. split; [apply leq_xt|reflexivity].
 Qed.

End s.
