From Stdlib Require Import Utf8.
From Coinduction Require Import lattice.
From Diacritical Require Import
  companion.Progress companion.Evolution companion.Companion companion.HigherOrder.

Section UpToImproved.
Context {L : Type} {LL : CompleteLattice L}.

Variable p : L → L → Prop.
Variable a : L → L → Prop.

Context {PP : Progress p} {PA : Progress a}.

Notation "R '↣ₚ' S" := (p R S) (at level 70).
Notation "R '↣ₐ' S" := (a R S) (at level 70).
Notation "f ↝ₚ g" := (p_evolution p f g) (at level 70).
Notation "f ↝ₐ g" := (a_evolution p a f g) (at level 70).

Notation u := (fst (compan p a)).
Notation w := (snd (compan p a)).

Notation U := (fst (compan (p_evolution p) (a_evolution p a))).
Notation W := (snd (compan (p_evolution p) (a_evolution p a))).

Notation "⊥" := (bot : mon L).

Variables s f : mon L.

Definition U_weak_better : mon L :=
  inf (λ h, f <= h ∧ U_weak p a (s, h) <= h ∧ h ° U_strong p a (s, ⊥) <= h).

Lemma f_of_U_weak_better : f <= U_weak_better.
Proof. apply inf_spec; tauto. Qed.

Lemma U_weak_of_U_weak_better :
  U_weak p a (s, U_weak_better) <= U_weak_better.
Proof.
apply inf_spec; intros h [ H1 [ H2 H3 ] ].
etransitivity; [ | exact H2 ].
apply snd_monotone, (Hbody U); split; [ reflexivity | ].
apply leq_infx; auto.
Qed.

Lemma U_weak_better_comp_U_strong :
  U_weak_better ° U_strong p a (s, ⊥) <= U_weak_better.
Proof.
apply inf_spec; intros h [ H1 [ H2 H3 ] ].
etransitivity; [ | exact H3 ].
apply comp_leq; [ | reflexivity ].
apply leq_infx; auto.
Qed.

Variable Hsp : s ↝[ p ]     U_strong p a (s, ⊥).
Variable Hfp : f ↝[ p ]     U_weak_better.
Variable Hsa : s ↝[ a ]     W_weak p a (s, f).
Variable Hfa : f ↝[ p # a ] W_weak p a (s, f).

Lemma U_strong_bot_cl_pas : U_strong p a (s, ⊥) ↝[p] U_strong p a (s, ⊥).
Proof.
assert (Hev : (s, ⊥) ↝ₚ U (s, ⊥)) by
  (split; [ exact Hsp | apply (bot_evolution p) ]).
apply (ucompan_p_compatible (p_evolution p) (a_evolution p a)) in Hev.
eapply progress_monotone_r; [ | apply Hev ].
apply fst_monotone, (ucompan_idempotent' _ _).
Qed.

Lemma U_strong_bot_cl_act : U_strong p a (s, ⊥) ↝[p # a] W_weak p a (s, f).
Proof.
assert (Hev : (s, ⊥) ↝ₐ W (s, f)) by
  (split; [ exact Hsa | apply (bot_r_evolution p a) ]).
apply (ucompan_a_compatible (p_evolution p) (a_evolution p a)) in Hev.
eapply progress_monotone_l; [ apply (U_strong_U_weak _ _) | ].
eapply progress_monotone_r; [ | apply Hev ].
apply snd_monotone, (wcompan_idempotent' _ _).
Qed.

Lemma U_weak_better_pas : U_weak_better ↝[p] U_weak_better.
Proof.
assert (Hind : U_weak_better <= sup (λ h, h ↝[p] U_weak_better)).
{ apply leq_infx; split; [ | split ].
+ apply leq_xsup; assumption.
+ apply leq_xsup.
  assert (Hev_s : (s, sup (λ h, h ↝[ p] U_weak_better)) ↝ₚ
    (U_strong p a (s, ⊥), U_weak_better)).
  { split; [ assumption | ].
    apply progress_limit_l; auto.
  }
  apply (ucompan_p_compatible (p_evolution p) (a_evolution p a)) in Hev_s.
  destruct Hev_s as [ _ Hev_s ].
  eapply progress_monotone_r; [ | apply Hev_s ].
  etransitivity; [ | apply U_weak_of_U_weak_better ].
  rewrite <- (U_weak_U _ _).
  apply snd_monotone, (Hbody U); split.
  - cbn [fst]. apply fst_monotone, (Hbody U); split; [ reflexivity | apply leq_bx ].
  - apply (f_U_weak' _ _).
+ apply leq_xsup.
  eapply progress_monotone_r; [ apply U_weak_better_comp_U_strong | ].
  apply evolution_comp; [ | apply U_strong_bot_cl_pas ].
  apply progress_limit_l; auto.
}
eapply progress_monotone_l; [ apply Hind | ].
apply progress_limit_l; auto.
Qed.

Lemma U_weak_better_act : U_weak_better ↝[p # a] W_weak p a (s, f).
Proof.
assert (Hind : U_weak_better <= sup (λ h, h ↝[p # a] W_weak p a (s, f))).
{ apply leq_infx; split; [ | split ].
+ apply leq_xsup; assumption.
+ apply leq_xsup.
  assert (Hev_s : (s, sup (λ h, h ↝[p # a] W_weak p a (s, f))) ↝ₐ W (s, f)).
  { split; [ assumption | ].
    apply progress_limit_l; auto.
  }
  apply (ucompan_a_compatible (p_evolution p) (a_evolution p a)) in Hev_s.
  eapply progress_monotone_r; [ | apply Hev_s ].
  apply snd_monotone, (wcompan_idempotent' _ _).
+ apply leq_xsup.
  eapply progress_monotone_r; [ apply (comp_W_weak _ _) | ].
  apply r_evolution_comp;
    [ | apply U_strong_bot_cl_pas | apply U_strong_bot_cl_act ].
  apply progress_limit_l; auto.
}
eapply progress_monotone_l; [ apply Hind | ].
apply progress_limit_l; auto.
Qed.

Theorem make_upto_better : (s, f) <= compan p a.
Proof.
transitivity (s, U_weak_better);
  [ split; [ reflexivity | apply f_of_U_weak_better ] | ].
apply (make_upto _ _).
+ eapply progress_monotone_r; [ | eassumption ].
  apply fst_monotone, (Hbody U).
  split; [ reflexivity | apply leq_bx ].
+ eapply progress_monotone_r; [ | apply U_weak_better_pas ].
  apply (f_U_weak' _ _).
+ eapply progress_monotone_r; [ | eassumption ].
  apply snd_monotone, (Hbody W).
  split; [ reflexivity | apply f_of_U_weak_better ].
+ eapply progress_monotone_r; [ | apply U_weak_better_act ].
  apply snd_monotone, (Hbody W).
  split; [ reflexivity | apply f_of_U_weak_better ].
Qed.

End UpToImproved.
