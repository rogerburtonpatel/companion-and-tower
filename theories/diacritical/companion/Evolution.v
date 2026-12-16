From Stdlib Require Import Utf8.
From Coinduction Require Import lattice.
From Diacritical Require Import companion.Progress.

Notation L_lift L := (mon L * mon L)%type.

Definition p_comp {L : Type} {LL : CompleteLattice L} (f g : L_lift L) : L_lift L :=
  (fst f ° fst g, snd f ° snd g).

Notation "f • g" := (p_comp f g) (at level 50).

Definition p_id {L : Type} {LL : CompleteLattice L} : L_lift L := (id, id).

Section BasicEvolution.
Context {L : Type} {LL : CompleteLattice L}.

Variable p : L → L → Prop.
Variable a : L → L → Prop.

Notation "R '↣ₚ' S" := (p R S) (at level 70).
Notation "R '↣ₐ' S" := (a R S) (at level 70).

Context {PP : Progress p} {PA : Progress a}.

Record evolution (f g : mon L) : Prop :=
  { evolve : ∀ R S, R ↣ₚ S → f R ↣ₚ g S }.

Record r_evolution (f g : mon L) : Prop :=
  { r_evolve : ∀ R S, R ↣ₚ R → R ↣ₐ S → f R ↣ₐ g S }.

#[export] Instance Progress_evolution : Progress evolution.
Proof.
split.
+ intros f g h Hfg Hgh; split; intros R S HRS.
  eapply progress_monotone_l; [ apply Hfg | apply Hgh, HRS ].
+ intros f g h Hgh Hfg; split; intros R S HRS.
  eapply progress_monotone_r; [ apply Hgh | apply Hfg, HRS ].
+ intros A g Hg; split; intros R S HRS.
  cbn. apply progress_limit_l'. intros f Hf.
  apply Hg; assumption.
Qed.

#[export] Instance Progress_r_evolution : Progress r_evolution.
Proof.
split.
+ intros f g h Hfg Hgh; split; intros R S HR HRS.
  eapply progress_monotone_l; [ apply Hfg | apply Hgh; assumption ].
+ intros f g h Hgh Hfg; split; intros R S HR HRS.
  eapply progress_monotone_r; [ apply Hgh | apply Hfg; assumption ].
+ intros A g Hg; split; intros R S HR HRS.
  cbn. apply progress_limit_l'. intros f Hf.
  apply Hg; assumption.
Qed.

Lemma evolution_comp f₁ f₂ g₁ g₂ :
  evolution f₁ g₁ → evolution f₂ g₂ → evolution (f₁ ° f₂) (g₁ ° g₂).
Proof.
intros H₁ H₂; split; intros; apply H₁; apply H₂; assumption.
Qed.

Lemma r_evolution_comp f₁ f₂ g₁ g₂ :
  r_evolution f₁ g₁ → evolution f₂ f₂ → r_evolution f₂ g₂ →
    r_evolution (f₁ ° f₂) (g₁ ° g₂).
Proof.
intros H₁ Hf H₂; split; intros; apply H₁.
+ apply Hf; assumption.
+ apply H₂; assumption.
Qed.

End BasicEvolution.

Notation "f '↝[' p ']' g" := (evolution p f g) (at level 70).
Notation "f '↝[' p '#' a ']' g" := (r_evolution p a f g) (at level 70).

Section Evolution.
Context {L : Type} {LL : CompleteLattice L}.

Variable p : L → L → Prop.
Variable a : L → L → Prop.

Context {PP : Progress p} {PA : Progress a}.

Notation "R '↣ₚ' S" := (p R S) (at level 70).
Notation "R '↣ₐ' S" := (a R S) (at level 70).

Record p_evolution (f g : L_lift L) : Prop :=
  { pev_strong : fst f ↝[p] fst g
  ; pev_weak   : snd f ↝[p] snd g
  }.

Record a_evolution (f g : L_lift L) : Prop :=
  { aev_strong : fst f ↝[a] snd g
  ; aev_weak   : snd f ↝[p # a] snd g
  }.

Notation "f ↝ₚ g" := (p_evolution f g) (at level 70).
Notation "f ↝ₐ g" := (a_evolution f g) (at level 70).

#[export] Instance Progress_p_evolution : Progress p_evolution.
Proof.
split.
+ intros f g h [ Hs Hw ] [ Hgs Hgw ]; split.
  - eapply progress_monotone_l; eassumption.
  - eapply progress_monotone_l; eassumption.
+ intros f g h [ Hs Hw ] [ Hfs Hfw ]; split.
  - eapply progress_monotone_r; eassumption.
  - eapply progress_monotone_r; eassumption.
+ intros A g Hg; split.
  - apply (progress_limit_l' (P:=A) (f:=λ i, fst i)).
    intros f Hf; apply Hg in Hf; apply Hf.
  - apply (progress_limit_l' (P:=A) (f:=λ i, snd i)).
    intros f Hf; apply Hg in Hf; apply Hf.
Qed.

#[export] Instance Progress_a_evolution : Progress a_evolution.
Proof.
split.
+ intros f g h [ Hs Hw ] [ Hgs Hgw ]; split.
  - eapply progress_monotone_l; eassumption.
  - eapply progress_monotone_l; eassumption.
+ intros f g h [ Hs Hw ] [ Hfs Hfw ]; split.
  - eapply progress_monotone_r; eassumption.
  - eapply progress_monotone_r; eassumption.
+ intros A g Hg; split.
  - apply (progress_limit_l' (P:=A) (f:=λ i, fst i)).
    intros f Hf; apply Hg in Hf; apply Hf.
  - apply (progress_limit_l' (P:=A) (f:=λ i, snd i)).
    intros f Hf; apply Hg in Hf; apply Hf.
Qed.

Lemma p_evolution_comp f₁ f₂ g₁ g₂ :
  f₁ ↝ₚ g₁ → f₂ ↝ₚ g₂ → f₁ • f₂ ↝ₚ g₁ • g₂.
Proof.
intros H₁ H₂; split; apply evolution_comp; apply H₁ || apply H₂.
Qed.

Lemma a_evolution_comp f₁ f₂ g₁ g₂ :
  f₁ ↝ₐ g₁ → f₂ ↝ₚ f₂ → f₂ ↝ₐ g₂ → f₁ • f₂ ↝ₐ g₁ • g₂.
Proof.
intros H Hp Ha; split; cbn.
+ apply evolution_comp; [ apply H | apply Ha ].
+ apply r_evolution_comp; [ apply H | apply Hp | apply Ha ].
Qed.

End Evolution.
