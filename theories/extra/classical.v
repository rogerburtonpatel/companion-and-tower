(** * Classical properties of the final chain

  After Schäfer and Smolka, Tower Induction and Up-to Techniques for CCS with
  Fixed Points, RAMiCS 2017 (companion_xm.v). *)

Require Import lattice tower.
Set Implicit Arguments.

Section s.
 Context {X} {L: CompleteLattice X}.
 Variable b: mon X.
 Abbreviation C := (C b).

 Section double.
  Variable R: X -> X -> Prop.
  Hypothesis Rb: forall x y, C x -> C y -> R x y -> R y x -> R y (b x).
  Hypothesis Rinf: forall T x, C x -> T <= C -> (forall y, T y -> R x y) -> R x (inf T).

  Lemma C_ind2 x y: C x -> C y -> R x y.
  Proof.
    intros Cx Cy. revert x Cx. induction Cy as [y Cy IH|T HT IH]; intros x Cx.
    - apply Rb; [assumption|assumption| |now apply IH].
      induction Cx as [x Cx IHx|T' HT' IHT].
      + apply Rb; trivial. now apply IH.
      + now apply Rinf.
    - apply Rinf; trivial. intros z Tz. now apply IH.
  Qed.
 End double.

 Hypothesis xm: forall P: Prop, P \/ ~P.

 Lemma C_b_linear x y: C x -> C y -> x <= y \/ y <= b x.
 Proof.
   apply (@C_ind2 (fun x y => x <= y \/ y <= b x)); cbn.
   - intros u v _ _ [uv|vu] _.
     right. now apply b.
     now left.
   - intros T u _ _ IH.
     destruct (xm (exists v, T v /\ ~ u <= v)) as [[v [Tv uv]]|N].
     + right. transitivity v. now apply leq_infx.
       destruct (IH v Tv) as [?|?]; tauto.
     + left. apply inf_spec. intros v Tv.
       destruct (xm (u <= v)) as [?|uv]; trivial.
       exfalso. apply N. now exists v.
 Qed.

 Corollary C_linear' x y: C x -> C y -> x <= y \/ y <= x.
 Proof.
   intros Cx Cy. destruct (C_b_linear Cx Cy) as [?|yb]. now left.
   right. rewrite yb. exact (b_chain (chain Cx)).
 Qed.

 Proposition tower_classical (P: X -> Prop):
   (forall T, T <= C -> (forall x y, T x -> T y -> x <= y \/ y <= x) ->
         T <= P -> P (inf T)) ->
   (forall x: Chain b, P (elem x) -> P (b (elem x))) ->
   forall x: Chain b, P (elem x).
 Proof.
   intros Hinf Hb [x Cx]; cbn.
   induction Cx as [x Cx IH|T HT IH].
   - exact (Hb (chain Cx) IH).
   - apply Hinf.
     + exact HT.
     + intros u v Tu Tv. apply C_linear'; [apply HT, Tu|apply HT, Tv].
     + exact IH.
 Qed.

End s.
