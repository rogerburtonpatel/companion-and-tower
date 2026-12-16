From Stdlib Require Import Utf8.
From Coinduction Require Import lattice tower.
From DiacriticalMonotone Require Import Evolution.

Section Companion.
Context {L : Type} {LL : CompleteLattice L}.

Variables p a : mon L.

Notation "f ↝ₚ g" := (p_evolution p f g) (at level 70).
Notation "f ↝ₐ g" := (a_evolution p a f g) (at level 70).

Definition compatible (f : L_lift L) := f ↝ₚ f ∧ f ↝ₐ f.
Definition compan : L_lift L := sup compatible.

Notation u := (fst compan).
Notation w := (snd compan).

Lemma compan_compatible : compatible compan.
Proof.
split; split; cbn [fst snd].
+ apply (evolution_sup' _ _ compatible (λ f, fst f)); intros f Hf.
  eapply evolution_leq_r; [ | apply Hf ]. apply fst_monotone, leq_xsup, Hf.
+ apply (evolution_sup' _ _ compatible (λ f, snd f)); intros f Hf.
  eapply evolution_leq_r; [ | apply Hf ]. apply snd_monotone, leq_xsup, Hf.
+ apply (evolution_sup' _ _ compatible (λ f, fst f)); intros f Hf.
  eapply evolution_leq_r; [ | apply Hf ]. apply snd_monotone, leq_xsup, Hf.
+ apply (r_evolution_sup' _ _ _ compatible (λ f, snd f)); intros f Hf.
  eapply r_evolution_leq_r; [ | apply Hf ]. apply snd_monotone, leq_xsup, Hf.
Qed.

Lemma ucompan_p_compatible : u ↝[p] u.
Proof. apply compan_compatible. Qed.

Lemma ucompan_a_compatible : u ↝[a] w.
Proof. apply compan_compatible. Qed.

Lemma wcompan_p_compatible : w ↝[p] w.
Proof. apply compan_compatible. Qed.

Lemma wcompan_a_compatible : w ↝[p # a] w.
Proof. apply compan_compatible. Qed.

Lemma compat_below_compan f : compatible f → f <= compan.
Proof. apply leq_xsup. Qed.

Lemma id_compatible : compatible p_id.
Proof.
split; split; intro S; cbn; try reflexivity.
apply stab_a.
Qed.

Lemma id_below_ucompan : id <= u.
Proof. apply (compat_below_compan _ id_compatible). Qed.

Lemma id_below_wcompan : id <= w.
Proof. apply (compat_below_compan _ id_compatible). Qed.

Lemma compan_idempotent : compan • compan <= compan.
Proof.
apply compat_below_compan. split.
+ apply p_evolution_comp; apply compan_compatible.
+ apply a_evolution_comp; apply compan_compatible.
Qed.

Lemma ucompan_idempotent R : u (u R) <= u R.
Proof. apply compan_idempotent. Qed.

Lemma wcompan_idempotent R : w (w R) <= w R.
Proof. apply compan_idempotent. Qed.

Lemma gfp_const_compatible :
  compatible (const (gfp (cap p a)), const (gfp (cap p a))).
Proof.
assert (Hp : gfp (cap p a) <= p (gfp (cap p a)))
  by (etransitivity; [ apply gfp_pfp | apply cap_l ]).
assert (Ha : gfp (cap p a) <= a (gfp (cap p a)))
  by (etransitivity; [ apply gfp_pfp | apply cap_r ]).
split; split; intro S; cbn; assumption.
Qed.

Lemma gfp_below_ucompan R : gfp (cap p a) <= u R.
Proof. apply (compat_below_compan _ gfp_const_compatible). Qed.

Lemma gfp_below_wcompan R : gfp (cap p a) <= w R.
Proof. apply (compat_below_compan _ gfp_const_compatible). Qed.

Theorem soundness (R : L) :
  R <= p (u R) → R <= a (w R) → R <= gfp (cap p a).
Proof.
intros Hpas Hact.
assert (Hu : u R <= p (u R)).
{ transitivity (u (p (u R))); [ apply u, Hpas | ].
  transitivity (p (u (u R))); [ apply ucompan_p_compatible | ].
  apply p, ucompan_idempotent. }
assert (Hua : u R <= a (w R)).
{ transitivity (u (a (w R))); [ apply u, Hact | ].
  transitivity (a (w (w R))); [ apply ucompan_a_compatible | ].
  apply a, wcompan_idempotent. }
transitivity (w (u R)).
+ transitivity (u R); [ apply id_below_ucompan | apply id_below_wcompan ].
+ apply leq_gfp. apply cap_spec. split.
  - transitivity (w (p (u R))); [ apply w, Hu | apply wcompan_p_compatible ].
  - transitivity (a (w (w R))).
    * exact (proj1 (r_evolution_iff p a w w) wcompan_a_compatible (u R) (w R) Hu Hua).
    * apply a. transitivity (w R); [ apply wcompan_idempotent | apply w, id_below_ucompan ].
Qed.

Theorem soundness_f (s f : mon L) (R : L) :
  R <= p (s R) → R <= a (f R) → (s, f) <= compan → R <= gfp (cap p a).
Proof.
intros Hs Hf [ Hsu Hfw ].
apply soundness.
+ transitivity (p (s R)); [ exact Hs | apply p, Hsu ].
+ transitivity (a (f R)); [ exact Hf | apply a, Hfw ].
Qed.

Lemma ucompan_below_wcompan : u <= w.
Proof.
assert (H : (u, cup u w) <= compan).
{ apply compat_below_compan. split; split; cbn [fst snd].
  + apply ucompan_p_compatible.
  + apply evolution_cup.
    - eapply evolution_leq_r; [ apply cup_l | apply ucompan_p_compatible ].
    - eapply evolution_leq_r; [ apply cup_r | apply wcompan_p_compatible ].
  + eapply evolution_leq_r; [ apply cup_r | apply ucompan_a_compatible ].
  + apply r_evolution_cup.
    - eapply r_evolution_leq_r; [ apply cup_r | ].
      intro S. etransitivity; [ | apply ucompan_a_compatible ].
      cbn. apply u, stab_a.
    - eapply r_evolution_leq_r; [ apply cup_r | apply wcompan_a_compatible ]. }
intro R. transitivity (cup u w R); [ apply cup_l | apply H ].
Qed.

End Companion.
