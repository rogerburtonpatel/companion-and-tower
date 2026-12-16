From Stdlib Require Import Utf8.
From Coinduction Require Import lattice tower.
From Diacritical Require companion.Progress companion.Evolution companion.Companion.
From DiacriticalMonotone Require Evolution Companion.

Module PP := Diacritical.companion.Progress.
Module PE := Diacritical.companion.Evolution.
Module PC := Diacritical.companion.Companion.
Module ME := DiacriticalMonotone.Evolution.
Module MC := DiacriticalMonotone.Companion.

Section Bridge.
Context {L : Type} {LL : CompleteLattice L}.

Definition progress_of (b : mon L) : L → L → Prop := λ R S, R <= b S.

#[export] Instance progress_of_Progress (b : mon L) : PP.Progress (progress_of b).
Proof.
split; unfold progress_of.
+ intros R Q S H1 H2. now rewrite H1.
+ intros R Q S H1 H2. rewrite H2. now apply b.
+ intros A S H. now apply sup_spec.
Qed.

Variables p a : mon L.

Lemma r_evolution_bridge f g :
  PE.r_evolution (progress_of p) (progress_of a) f g ↔ ME.r_evolution p a f g.
Proof.
rewrite ME.r_evolution_iff. split.
+ intros H R S HR HRS. exact (PE.r_evolve _ _ _ _ H R S HR HRS).
+ intro H. split. exact H.
Qed.

Lemma evolution_bridge_gen (b : mon L) f g :
  PE.evolution (progress_of b) f g ↔ ME.evolution b f g.
Proof.
rewrite ME.evolution_iff. split.
+ intros H R S HRS. exact (PE.evolve _ _ _ H R S HRS).
+ intro H. split. exact H.
Qed.

Lemma compatible_bridge (x : PE.L_lift L) :
  PC.compatible (progress_of p) (progress_of a) x ↔ MC.compatible p a x.
Proof.
split.
+ intros [ [ Hps Hpw ] [ Has Haw ] ]. split; split.
  - apply evolution_bridge_gen, Hps.
  - apply evolution_bridge_gen, Hpw.
  - apply evolution_bridge_gen, Has.
  - apply r_evolution_bridge, Haw.
+ intros [ [ Hps Hpw ] [ Has Haw ] ]. split; split.
  - apply evolution_bridge_gen, Hps.
  - apply evolution_bridge_gen, Hpw.
  - apply evolution_bridge_gen, Has.
  - apply r_evolution_bridge, Haw.
Qed.

Theorem compan_bridge :
  PC.compan (progress_of p) (progress_of a) == MC.compan p a.
Proof.
apply antisym; apply sup_spec; intros x Hx; apply leq_xsup;
  apply compatible_bridge; assumption.
Qed.

Theorem di_similarity_bridge :
  PP.di_similarity (progress_of p) (progress_of a) == gfp (cap p a).
Proof.
apply antisym.
+ apply sup_spec. intros R [ Hp Ha ]. apply leq_gfp. now apply cap_spec.
+ apply leq_xsup. pose proof (gfp_pfp (cap p a)) as H.
  apply cap_spec in H. exact H.
Qed.

End Bridge.
