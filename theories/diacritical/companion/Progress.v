From Stdlib Require Import Utf8.
From Coinduction Require Import lattice.

Section Progress.
Context {L : Type} {LL : CompleteLattice L}.

Variable progress : L → L → Prop.
Notation "R ↣ S" := (progress R S) (at level 70).

Class Progress : Prop :=
  { progress_monotone_l : ∀ R Q S : L, R <= Q → Q ↣ S → R ↣ S
  ; progress_monotone_r : ∀ R Q S : L, Q <= S → R ↣ Q → R ↣ S
  ; progress_limit_l    : ∀ (A : L → Prop) S,
      (∀ R, A R → R ↣ S) → sup A ↣ S
  }.

Context {PP : Progress}.

#[export] Instance progress_Proper :
  Proper (leq --> leq ++> Basics.impl) progress.
Proof.
intros R R' HR S S' HS H.
eapply progress_monotone_l; [ eassumption | ].
eapply progress_monotone_r; [ eassumption | ].
assumption.
Qed.

Lemma progress_limit_l' I (P : I → Prop) (f : I → L) S :
  (∀ i, P i → f i ↣ S) → sup' P f ↣ S.
Proof.
intro H. eapply progress_monotone_l;
  [ | apply (progress_limit_l (λ x, ∃ i, P i ∧ x = f i)) ].
+ apply sup_spec. intros i Hi. apply leq_xsup. eauto.
+ intros R [ i [ Hi -> ] ]. now apply H.
Qed.

Lemma progress_bot S : bot ↣ S.
Proof.
eapply progress_monotone_l; [ | apply (progress_limit_l (λ _, False)) ].
+ apply leq_bx.
+ tauto.
Qed.

Definition similarity := sup (λ R, R ↣ R).

Lemma sim_similarity : similarity ↣ similarity.
Proof.
apply progress_limit_l.
intros R Rsim; eapply progress_monotone_r; [ | eassumption ].
apply leq_xsup; assumption.
Qed.

End Progress.

Arguments progress_monotone_l {L LL progress _}.
Arguments progress_monotone_r {L LL progress _}.
Arguments progress_limit_l    {L LL progress _}.
Arguments progress_limit_l'   {L LL progress _ I P f S}.
Arguments progress_bot        {L LL progress _}.

Section DiProgress.
Context {L : Type} {LL : CompleteLattice L}.

Variable p : L → L → Prop.
Variable a : L → L → Prop.

Context {PP : Progress p} {PA : Progress a}.
Notation "R '↣ₚ' S" := (p R S) (at level 70).
Notation "R '↣ₐ' S" := (a R S) (at level 70).

Definition di_similarity := sup (λ R, R ↣ₚ R ∧ R ↣ₐ R).

Lemma di_similarity_p_sim : di_similarity ↣ₚ di_similarity.
Proof.
apply progress_limit_l; intros R HR.
eapply progress_monotone_r; [ | apply HR ].
apply leq_xsup; assumption.
Qed.

Lemma di_similarity_a_sim : di_similarity ↣ₐ di_similarity.
Proof.
apply progress_limit_l; intros R HR.
eapply progress_monotone_r; [ | apply HR ].
apply leq_xsup; assumption.
Qed.

Lemma di_similarity_sim :
  di_similarity ↣ₚ di_similarity ∧ di_similarity ↣ₐ di_similarity.
Proof. split; [ apply di_similarity_p_sim | apply di_similarity_a_sim ]. Qed.

End DiProgress.
