From Stdlib Require Import Utf8.
From Coinduction Require Import lattice tower.
From DiacriticalMonotone Require Import Evolution Companion HigherOrder.

Section UpToImproved.
Context {L : Type} {LL : CompleteLattice L}.

Variables p a : mon L.

Notation P := (HigherOrder.P p).
Notation A := (HigherOrder.A p a).
Notation U := (fst (compan P A)).
Notation W := (snd (compan P A)).
Notation "⊥" := (bot : mon L).

Lemma HO_U_p x y : x <= P y → U x <= P (U y).
Proof. apply (proj1 (evolution_iff _ _ _) (ucompan_p_compatible P A)). Qed.

Lemma HO_U_a x y : x <= A y → U x <= A (W y).
Proof. apply (proj1 (evolution_iff _ _ _) (ucompan_a_compatible P A)). Qed.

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

Lemma U_bot_p : U (s, ⊥) <= P (U (s, ⊥)).
Proof.
transitivity (P (U (U (s, ⊥)))).
+ apply HO_U_p, P_spec. split; [ exact Hsp | apply evolution_bot ].
+ apply (Hbody P), (ucompan_idempotent P A).
Qed.

Lemma U_strong_bot_cl_pas : U_strong p a (s, ⊥) ↝[p] U_strong p a (s, ⊥).
Proof. apply (pev_strong _ _ _ (proj1 (P_spec p _ _) U_bot_p)). Qed.

Lemma U_strong_bot_cl_act : U_strong p a (s, ⊥) ↝[p # a] W_weak p a (s, f).
Proof.
assert (H : U (s, ⊥) <= A (W (s, f))).
{ transitivity (A (W (W (s, f)))).
  + apply HO_U_a, A_spec. split; [ exact Hsa | apply r_evolution_bot ].
  + apply (Hbody A), (wcompan_idempotent P A). }
eapply r_evolution_leq_l; [ apply U_strong_U_weak | ].
apply (aev_weak _ _ _ _ (proj1 (A_spec p a _ _) H)).
Qed.

Lemma U_weak_better_pas : U_weak_better ↝[p] U_weak_better.
Proof.
assert (Hind : U_weak_better <= sup (λ h, h ↝[p] U_weak_better)).
{ apply leq_infx; split; [ | split ].
+ apply leq_xsup; assumption.
+ apply leq_xsup.
  assert (Hev : (s, sup (λ h, h ↝[p] U_weak_better)) <= P (U_strong p a (s, ⊥), U_weak_better)).
  { apply P_spec. split; [ assumption | apply evolution_sup; auto ]. }
  apply HO_U_p, P_spec in Hev.
  eapply evolution_leq_r; [ | apply (pev_weak _ _ _ Hev) ].
  etransitivity; [ | apply U_weak_of_U_weak_better ].
  transitivity (U_weak p a (U (s, U_weak_better))); [ | apply U_weak_U ].
  apply snd_monotone, (Hbody U); split.
  - cbn [fst]. apply fst_monotone, (Hbody U); split; [ reflexivity | apply leq_bx ].
  - apply (f_U_weak p a (s, U_weak_better)).
+ apply leq_xsup.
  eapply evolution_leq_r; [ apply U_weak_better_comp_U_strong | ].
  apply evolution_comp; [ | apply U_strong_bot_cl_pas ].
  apply evolution_sup; auto.
}
eapply evolution_leq_l; [ apply Hind | ].
apply evolution_sup; auto.
Qed.

Lemma U_weak_better_act : U_weak_better ↝[p # a] W_weak p a (s, f).
Proof.
assert (Hind : U_weak_better <= sup (λ h, h ↝[p # a] W_weak p a (s, f))).
{ apply leq_infx; split; [ | split ].
+ apply leq_xsup; assumption.
+ apply leq_xsup.
  assert (Hev : (s, sup (λ h, h ↝[p # a] W_weak p a (s, f))) <= A (W (s, f))).
  { apply A_spec. split; [ assumption | apply r_evolution_sup; auto ]. }
  apply HO_U_a, A_spec in Hev.
  eapply r_evolution_leq_r; [ | apply (aev_weak _ _ _ _ Hev) ].
  apply W_weak_W.
+ apply leq_xsup.
  eapply r_evolution_leq_r; [ apply comp_W_weak | ].
  apply r_evolution_comp;
    [ | apply U_strong_bot_cl_pas | apply U_strong_bot_cl_act ].
  apply r_evolution_sup; auto.
}
eapply r_evolution_leq_l; [ apply Hind | ].
apply r_evolution_sup; auto.
Qed.

Theorem make_upto_better : (s, f) <= compan p a.
Proof.
transitivity (s, U_weak_better);
  [ split; [ reflexivity | apply f_of_U_weak_better ] | ].
apply make_upto.
+ eapply evolution_leq_r; [ | eassumption ].
  apply fst_monotone, (Hbody U). split; [ reflexivity | apply leq_bx ].
+ eapply evolution_leq_r; [ | apply U_weak_better_pas ].
  apply (f_U_weak p a (s, U_weak_better)).
+ eapply evolution_leq_r; [ | eassumption ].
  apply snd_monotone, (Hbody W). split; [ reflexivity | apply f_of_U_weak_better ].
+ eapply r_evolution_leq_r; [ | apply U_weak_better_act ].
  apply snd_monotone, (Hbody W). split; [ reflexivity | apply f_of_U_weak_better ].
Qed.

End UpToImproved.
