From Stdlib Require Import Utf8.
From Coinduction Require Import lattice.
From Diacritical Require Import companion.Progress companion.Evolution.

Section Companion.
Context {L : Type} {LL : CompleteLattice L}.

Variable p : L → L → Prop.
Variable a : L → L → Prop.

Notation "R '↣ₚ' S" := (p R S) (at level 70).
Notation "R '↣ₐ' S" := (a R S) (at level 70).
Notation "f ↝ₚ g" := (p_evolution p f g) (at level 70).
Notation "f ↝ₐ g" := (a_evolution p a f g) (at level 70).

Definition compatible (f : L_lift L) := f ↝ₚ f ∧ f ↝ₐ f.
Definition compan : L_lift L := sup compatible.

Notation u := (fst compan).
Notation w := (snd compan).

Context {PP : Progress p} {PA : Progress a}.

Lemma compan_compatible : compatible compan.
Proof.
split; apply progress_limit_l; intros f Hf;
  (apply progress_monotone_r with (Q := f); [ apply leq_xsup; assumption | apply Hf ]).
Qed.

Lemma ucompan_p_compatible : u ↝[p] u.
Proof. apply compan_compatible. Qed.

Lemma ucompan_a_compatible : u ↝[a] w.
Proof. apply compan_compatible. Qed.

Lemma ucompan_compatible : u ↝[p] u ∧ u ↝[a] w.
Proof. split; [ apply ucompan_p_compatible | apply ucompan_a_compatible ]. Qed.

Lemma wcompan_p_compatible : w ↝[p] w.
Proof. apply compan_compatible. Qed.

Lemma wcompan_a_compatible : w ↝[p # a] w.
Proof. apply compan_compatible. Qed.

Lemma wcompan_compatible : w ↝[p] w ∧ w ↝[p # a] w.
Proof. split; [ apply wcompan_p_compatible | apply wcompan_a_compatible ]. Qed.

Lemma compat_below_compan f : compatible f → f <= compan.
Proof. apply leq_xsup. Qed.

Lemma id_compatible : compatible p_id.
Proof. split; split; split; cbn; auto. Qed.

Lemma id_below_compan : p_id <= compan.
Proof. apply compat_below_compan, id_compatible. Qed.

Lemma id_below_ucompan : id <= u.
Proof. apply id_below_compan. Qed.

Lemma id_below_wcompan : id <= w.
Proof. apply id_below_compan. Qed.

Lemma compan2_compatible : compatible (compan • compan).
Proof.
split.
+ apply p_evolution_comp; apply compan_compatible.
+ apply a_evolution_comp; apply compan_compatible.
Qed.

Lemma compan_idempotent : compan • compan <= compan.
Proof. apply compat_below_compan, compan2_compatible. Qed.

Lemma ucompan_idempotent : u ° u <= u.
Proof. apply compan_idempotent. Qed.

Lemma wcompan_idempotent : w ° w <= w.
Proof. apply compan_idempotent. Qed.

Lemma ucompan_idempotent' R : u (u R) <= u R.
Proof. apply ucompan_idempotent. Qed.

Lemma wcompan_idempotent' R : w (w R) <= w R.
Proof. apply wcompan_idempotent. Qed.

Lemma compan_is_disim :
  compan = di_similarity (p_evolution p) (a_evolution p a).
Proof. reflexivity. Qed.

Lemma disim_const_compatible :
  compatible (const (di_similarity p a), const (di_similarity p a)).
Proof.
split; split; cbn; split; intros; apply (di_similarity_sim p a).
Qed.

Lemma disim_const_below_compan :
  (const (di_similarity p a), const (di_similarity p a)) <= compan.
Proof. apply compat_below_compan, disim_const_compatible. Qed.

Lemma disim_const_below_ucompan : const (di_similarity p a) <= u.
Proof. apply disim_const_below_compan. Qed.

Lemma disim_const_below_wcompan : const (di_similarity p a) <= w.
Proof. apply disim_const_below_compan. Qed.

Theorem soundness (R : L) :
  R ↣ₚ u R → R ↣ₐ w R → R <= di_similarity p a.
Proof.
intros Hpas Hact.
assert (Hu : u R ↣ₚ u R).
{ eapply progress_monotone_r; [ apply ucompan_idempotent' | ].
  apply ucompan_p_compatible; assumption. }
assert (Hua : u R ↣ₐ w R).
{ eapply progress_monotone_r; [ apply wcompan_idempotent' | ].
  apply ucompan_a_compatible; assumption. }
transitivity (w (u R)).
+ transitivity (u R); [ apply id_below_ucompan | apply id_below_wcompan ].
+ apply leq_xsup; split.
  - apply wcompan_p_compatible; assumption.
  - eapply progress_monotone_r; [ | apply wcompan_a_compatible; eassumption ].
    rewrite wcompan_idempotent'. apply w. apply id_below_ucompan.
Qed.

Theorem soundness_f (s f : mon L) (R : L) :
  R ↣ₚ s R → R ↣ₐ f R → (s, f) <= compan → R <= di_similarity p a.
Proof.
intros Hs Hf [ Hsu Hfw ].
apply soundness; eapply progress_monotone_r; try eassumption.
+ apply Hsu.
+ apply Hfw.
Qed.

Lemma soundness_id_sim R :
  R ↣ₚ R → R ↣ₐ di_similarity p a → R <= di_similarity p a.
Proof.
intros Hpas Hact; apply (soundness_f id (const (di_similarity p a))).
+ assumption.
+ assumption.
+ split; [ apply id_below_ucompan | apply disim_const_below_wcompan ].
Qed.

End Companion.

Section CompanionUW.
Context {L : Type} {LL : CompleteLattice L}.

Variable p : L → L → Prop.
Variable a : L → L → Prop.

Context {PP : Progress p} {PA : Progress a}.

Notation u := (fst (compan p a)).
Notation w := (snd (compan p a)).

Lemma ucompan_below_wcompan : u <= w.
Proof.
assert (Huu : (u, u) <= compan p a).
{ apply (soundness_id_sim (p_evolution p) (a_evolution p a)).
  + split; split; intros R S HRS; apply (ucompan_p_compatible p a); assumption.
  + split; split; intros R S.
    - apply (ucompan_a_compatible p a).
    - intros _; apply (ucompan_a_compatible p a).
}
apply Huu.
Qed.

End CompanionUW.
