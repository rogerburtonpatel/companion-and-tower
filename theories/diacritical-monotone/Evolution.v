From Stdlib Require Import Utf8.
From Coinduction Require Import lattice tower.

Notation L_lift L := (mon L * mon L)%type.

Definition p_comp {L : Type} {LL : CompleteLattice L} (f g : L_lift L) : L_lift L :=
  (fst f ° fst g, snd f ° snd g).

Notation "f • g" := (p_comp f g) (at level 50).

Definition p_id {L : Type} {LL : CompleteLattice L} : L_lift L := (id, id).

Section Evolution.
Context {L : Type} {LL : CompleteLattice L}.

Variables p a : mon L.

Program Definition stab : mon L :=
  {| body S := gfp (cap p (const (a S))) |}.
Next Obligation.
intros S S' H. apply gfp_leq. intro R. cbn.
apply cap_leq; [ reflexivity | now apply a ].
Qed.

Lemma stab_p S : stab S <= p (stab S).
Proof. cbn. etransitivity; [ apply gfp_pfp | apply cap_l ]. Qed.

Lemma stab_a S : stab S <= a S.
Proof. cbn. etransitivity; [ apply gfp_pfp | apply cap_r ]. Qed.

Lemma leq_stab R S : R <= p R → R <= a S → R <= stab S.
Proof. intros Hp Ha. apply leq_gfp. cbn. now apply cap_spec. Qed.

Definition evolution (f g : mon L) := f ° p <= p ° g.

Definition r_evolution (f g : mon L) := f ° stab <= a ° g.

Lemma evolution_iff f g :
  evolution f g ↔ ∀ R S, R <= p S → f R <= p (g S).
Proof.
split.
+ intros H R S HRS. rewrite HRS. apply H.
+ intros H S. apply H. reflexivity.
Qed.

Lemma r_evolution_iff f g :
  r_evolution f g ↔ ∀ R S, R <= p R → R <= a S → f R <= a (g S).
Proof.
split.
+ intros H R S Hp Ha. rewrite (leq_stab _ _ Hp Ha). apply H.
+ intros H S. apply H; [ apply stab_p | apply stab_a ].
Qed.

Lemma evolution_comp f₁ f₂ g₁ g₂ :
  evolution f₁ g₁ → evolution f₂ g₂ → evolution (f₁ ° f₂) (g₁ ° g₂).
Proof.
intros H₁ H₂ S. cbn. rewrite (H₂ S). apply H₁.
Qed.

Lemma r_evolution_comp f₁ f₂ g₁ g₂ :
  r_evolution f₁ g₁ → evolution f₂ f₂ → r_evolution f₂ g₂ →
    r_evolution (f₁ ° f₂) (g₁ ° g₂).
Proof.
rewrite !r_evolution_iff, evolution_iff.
intros H₁ Hf H₂ R S Hp Ha. apply H₁.
+ now apply Hf.
+ now apply H₂.
Qed.

Lemma evolution_leq_l f f' g : f <= f' → evolution f' g → evolution f g.
Proof. intros Hf H S. rewrite (Hf (p S)). apply H. Qed.

Lemma evolution_leq_r f g g' : g <= g' → evolution f g → evolution f g'.
Proof. intros Hg H S. rewrite (H S). cbn. apply p, Hg. Qed.

Lemma r_evolution_leq_l f f' g : f <= f' → r_evolution f' g → r_evolution f g.
Proof. intros Hf H S. rewrite (Hf (stab S)). apply H. Qed.

Lemma r_evolution_leq_r f g g' : g <= g' → r_evolution f g → r_evolution f g'.
Proof. intros Hg H S. rewrite (H S). cbn. apply a, Hg. Qed.

Lemma evolution_sup (F : mon L → Prop) g :
  (∀ f, F f → evolution f g) → evolution (sup F) g.
Proof. intros H S. cbn. apply sup_spec. intros f Hf. apply (H f Hf S). Qed.

Lemma r_evolution_sup (F : mon L → Prop) g :
  (∀ f, F f → r_evolution f g) → r_evolution (sup F) g.
Proof. intros H S. cbn. apply sup_spec. intros f Hf. apply (H f Hf S). Qed.

Lemma evolution_sup' I (P : I → Prop) (h : I → mon L) g :
  (∀ i, P i → evolution (h i) g) → evolution (sup' P h) g.
Proof. intros H S. cbn. apply sup_spec. intros i Hi. apply (H i Hi S). Qed.

Lemma r_evolution_sup' I (P : I → Prop) (h : I → mon L) g :
  (∀ i, P i → r_evolution (h i) g) → r_evolution (sup' P h) g.
Proof. intros H S. cbn. apply sup_spec. intros i Hi. apply (H i Hi S). Qed.

Lemma evolution_cup f₁ f₂ g :
  evolution f₁ g → evolution f₂ g → evolution (cup f₁ f₂) g.
Proof. intros H₁ H₂ S. cbn. apply cup_spec. split; [ apply H₁ | apply H₂ ]. Qed.

Lemma r_evolution_cup f₁ f₂ g :
  r_evolution f₁ g → r_evolution f₂ g → r_evolution (cup f₁ f₂) g.
Proof. intros H₁ H₂ S. cbn. apply cup_spec. split; [ apply H₁ | apply H₂ ]. Qed.

Lemma evolution_bot g : evolution bot g.
Proof. intro S. apply leq_bx. Qed.

Lemma r_evolution_bot g : r_evolution bot g.
Proof. intro S. apply leq_bx. Qed.

End Evolution.

Arguments stab {L LL} p a.
Arguments evolution {L LL} p f g.
Arguments r_evolution {L LL} p a f g.

Notation "f '↝[' p ']' g" := (evolution p f g) (at level 70).
Notation "f '↝[' p '#' a ']' g" := (r_evolution p a f g) (at level 70).

Section PairEvolution.
Context {L : Type} {LL : CompleteLattice L}.

Variables p a : mon L.

Record p_evolution (f g : L_lift L) : Prop :=
  { pev_strong : fst f ↝[p] fst g
  ; pev_weak   : snd f ↝[p] snd g
  }.

Record a_evolution (f g : L_lift L) : Prop :=
  { aev_strong : fst f ↝[a] snd g
  ; aev_weak   : snd f ↝[p # a] snd g
  }.

Lemma p_evolution_comp f₁ f₂ g₁ g₂ :
  p_evolution f₁ g₁ → p_evolution f₂ g₂ → p_evolution (f₁ • f₂) (g₁ • g₂).
Proof.
intros H₁ H₂; split; apply evolution_comp; apply H₁ || apply H₂.
Qed.

Lemma a_evolution_comp f₁ f₂ g₁ g₂ :
  a_evolution f₁ g₁ → p_evolution f₂ f₂ → a_evolution f₂ g₂ →
    a_evolution (f₁ • f₂) (g₁ • g₂).
Proof.
intros H Hp Ha; split; cbn.
+ apply evolution_comp; [ apply H | apply Ha ].
+ apply r_evolution_comp; [ apply H | apply Hp | apply Ha ].
Qed.

End PairEvolution.

Arguments p_evolution {L LL} p f g.
Arguments a_evolution {L LL} p a f g.
