From Stdlib Require Import Utf8.
From Coinduction Require Import lattice.
From Diacritical Require Import companion.Progress companion.Evolution companion.Companion.

Section HigherOrder.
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

Definition U_strong (sf : L_lift L) : mon L := fst (U sf).
Definition U_weak   (sf : L_lift L) : mon L := snd (U sf).
Definition W_strong (sf : L_lift L) : mon L := fst (W sf).
Definition W_weak   (sf : L_lift L) : mon L := snd (W sf).

Theorem make_upto s f :
  s ↝[ p ]   U_strong (s, f) →
  f ↝[ p ]     U_weak (s, f) →
  s ↝[ a ]     W_weak (s, f) →
  f ↝[ p # a ] W_weak (s, f) →
    (s, f) <= compan p a.
Proof.
intros; apply (soundness _ _); split; assumption.
Qed.

Lemma D_s_monotone (sf sf' : L_lift L) : sf <= sf' →
  ((fst sf ° fst sf, fst sf ° snd sf) : L_lift L) <= (fst sf' ° fst sf', fst sf' ° snd sf').
Proof.
destruct sf as [ s f ]; destruct sf' as [ s' f' ].
intros [ Hs Hf ]; split; cbv [fst snd] in *.
+ rewrite Hs; reflexivity.
+ rewrite Hs, Hf; reflexivity.
Qed.

Lemma D_w_monotone (sf sf' : L_lift L) : sf <= sf' →
  ((fst sf ° fst sf, snd sf ° snd sf) : L_lift L) <= (fst sf' ° fst sf', snd sf' ° snd sf').
Proof.
destruct sf as [ s f ]; destruct sf' as [ s' f' ].
intros [ Hs Hf ]; split; cbv [fst snd] in *.
+ rewrite Hs; reflexivity.
+ rewrite Hf; reflexivity.
Qed.

Definition D_s : mon (L_lift L) :=
  {| body sf := (fst sf ° fst sf, fst sf ° snd sf)
  ;  Hbody   := D_s_monotone
  |}.

Definition D_w : mon (L_lift L) :=
  {| body sf := (fst sf ° fst sf, snd sf ° snd sf)
  ;  Hbody   := D_w_monotone
  |}.

Lemma D_compatible :
  compatible (p_evolution p) (a_evolution p a) (D_s, D_w).
Proof.
split; split; split; intros [ s f ] [ s' f' ].
+ intro Hp; split; cbn.
  - apply evolution_comp; apply Hp.
  - apply evolution_comp; apply Hp.
+ intro Hp; split; cbn.
  - apply evolution_comp; apply Hp.
  - apply evolution_comp; apply Hp.
+ intro Hp; split; cbn.
  - apply evolution_comp; apply Hp.
  - split; intros; apply Hp, Hp; assumption.
+ intros Hp Ha; split.
  - cbn; split; intros; apply Ha, Ha; assumption.
  - apply r_evolution_comp; apply Hp || apply Ha.
Qed.

Lemma D_below_compan : (D_s, D_w) <= compan (p_evolution p) (a_evolution p a).
Proof. apply compat_below_compan, D_compatible. Qed.

Lemma D_s_below_U : D_s <= U.
Proof. apply D_below_compan. Qed.

Lemma D_w_below_W : D_w <= W.
Proof. apply D_below_compan. Qed.

Lemma Cw_monotone (sf sf' : L_lift L) : sf <= sf' →
  ((bot, snd sf ° w) : L_lift L) <= (bot, snd sf' ° w).
Proof.
destruct sf as [ s f ]; destruct sf' as [ s' f' ].
intros [ Hs Hf ]; split; cbv [fst snd] in *.
+ reflexivity.
+ rewrite Hf; reflexivity.
Qed.

Definition Cw : mon (L_lift L) :=
  {| body sf := (bot, snd sf ° w)
  ;  Hbody   := Cw_monotone
  |}.

Lemma bot_evolution g : (bot : mon L) ↝[p] g.
Proof. split; intros; apply progress_bot. Qed.

Lemma bot_r_evolution g : (bot : mon L) ↝[p # a] g.
Proof. split; intros; apply progress_bot. Qed.

Lemma Cw_compatible :
  compatible (p_evolution p) (a_evolution p a) (Cw, Cw).
Proof.
split; split; split; intros [ s f ] [ s' f' ]; cbn.
+ intro Hp; split; cbn.
  - apply bot_evolution.
  - apply evolution_comp; [ apply Hp | apply (wcompan_compatible _ _) ].
+ intro Hp; split; cbn.
  - apply bot_evolution.
  - apply evolution_comp; [ apply Hp | apply (wcompan_compatible _ _) ].
+ intro Hp; split; cbn.
  - split; intros; apply progress_bot.
  - apply r_evolution_comp.
    * apply Hp.
    * apply (wcompan_compatible _ _).
    * apply (wcompan_compatible _ _).
+ intros Hp Ha; split; cbn.
  - split; intros; apply progress_bot.
  - split; intros R S HR HRS.
    apply Ha; apply (wcompan_compatible _ _); assumption.
Qed.

Lemma Cw_below_compan :
  (Cw, Cw) <= compan (p_evolution p) (a_evolution p a).
Proof. apply compat_below_compan, Cw_compatible. Qed.

Lemma Cw_below_U : Cw <= U.
Proof. apply Cw_below_compan. Qed.

Lemma s_U_strong sf : fst sf <= U_strong sf.
Proof.
assert (H : sf <= U sf) by apply (id_below_ucompan _ _).
apply H.
Qed.

Lemma u_U_strong sf : u <= U_strong sf.
Proof.
assert (H : compan p a <= U sf) by apply (disim_const_below_ucompan _ _).
apply H.
Qed.

Lemma id_U_strong sf : id <= U_strong sf.
Proof.
etransitivity; [ apply (id_below_ucompan p a) | apply u_U_strong ].
Qed.

Lemma U_strong_U sf : U_strong (U sf) <= U_strong sf.
Proof.
unfold U_strong. apply fst_monotone, (ucompan_idempotent' _ _).
Qed.

Lemma comp_U_strong sf : U_strong sf ° U_strong sf <= U_strong sf.
Proof.
change (fst (D_s (U sf)) <= U_strong sf).
transitivity (fst (U (U sf))).
+ apply fst_monotone, D_s_below_U.
+ apply U_strong_U.
Qed.

Lemma f_U_weak sf : snd sf <= U_weak sf.
Proof.
assert (H : sf <= U sf) by apply (id_below_ucompan _ _).
apply H.
Qed.

Lemma f_U_weak' s f : f <= U_weak (s, f).
Proof. apply (f_U_weak (s, f)). Qed.

Lemma w_U_weak sf : w <= U_weak sf.
Proof.
assert (H : compan p a <= U sf) by apply (disim_const_below_ucompan _ _).
apply H.
Qed.

Lemma u_U_weak sf : u <= U_weak sf.
Proof.
etransitivity; [ apply (ucompan_below_wcompan p a) | apply w_U_weak ].
Qed.

Lemma id_U_weak sf : id <= U_weak sf.
Proof.
etransitivity; [ apply (id_below_wcompan p a) | apply w_U_weak ].
Qed.

Lemma U_weak_U sf : U_weak (U sf) <= U_weak sf.
Proof.
unfold U_weak. apply snd_monotone, (ucompan_idempotent' _ _).
Qed.

Lemma comp_U_strong_weak sf : U_strong sf ° U_weak sf <= U_weak sf.
Proof.
change (snd (D_s (U sf)) <= U_weak sf).
transitivity (snd (U (U sf))).
+ apply snd_monotone, D_s_below_U.
+ apply U_weak_U.
Qed.

Lemma comp_U_weak_w sf : U_weak sf ° w <= U_weak sf.
Proof.
change (snd (Cw (U sf)) <= U_weak sf).
transitivity (snd (U (U sf))).
+ apply snd_monotone, Cw_below_U.
+ apply U_weak_U.
Qed.

Lemma U_strong_U_weak sf : U_strong sf <= U_weak sf.
Proof.
etransitivity; [ | apply comp_U_strong_weak ].
intro R; apply (Hbody (U_strong sf)).
apply id_U_weak.
Qed.

Lemma s_W_strong sf : fst sf <= W_strong sf.
Proof.
assert (H : sf <= W sf) by apply (id_below_wcompan _ _).
apply H.
Qed.

Lemma u_W_strong sf : u <= W_strong sf.
Proof.
assert (H : compan p a <= W sf) by apply (disim_const_below_wcompan _ _).
apply H.
Qed.

Lemma id_W_strong sf : id <= W_strong sf.
Proof.
etransitivity; [ apply (id_below_ucompan p a) | apply u_W_strong ].
Qed.

Lemma U_W_strong sf : U_strong sf <= W_strong sf.
Proof.
unfold U_strong, W_strong. apply fst_monotone, (ucompan_below_wcompan _ _).
Qed.

Lemma W_strong_W sf : W_strong (W sf) <= W_strong sf.
Proof.
unfold W_strong. apply fst_monotone, (wcompan_idempotent' _ _).
Qed.

Lemma comp_W_strong sf : W_strong sf ° W_strong sf <= W_strong sf.
Proof.
change (fst (D_s (W sf)) <= W_strong sf).
transitivity (fst (W (W sf))).
+ apply fst_monotone. transitivity (U (W sf)).
  - apply D_s_below_U.
  - apply (ucompan_below_wcompan _ _).
+ apply W_strong_W.
Qed.

Lemma f_W_weak sf : snd sf <= W_weak sf.
Proof.
assert (H : sf <= W sf) by apply (id_below_wcompan _ _).
apply H.
Qed.

Lemma w_W_weak sf : w <= W_weak sf.
Proof.
assert (H : compan p a <= W sf) by apply (disim_const_below_wcompan _ _).
apply H.
Qed.

Lemma u_W_weak sf : u <= W_weak sf.
Proof.
etransitivity; [ apply (ucompan_below_wcompan p a) | apply w_W_weak ].
Qed.

Lemma id_W_weak sf : id <= W_weak sf.
Proof.
etransitivity; [ apply (id_below_wcompan p a) | apply w_W_weak ].
Qed.

Lemma U_W_weak sf : U_weak sf <= W_weak sf.
Proof.
unfold U_weak, W_weak. apply snd_monotone, (ucompan_below_wcompan _ _).
Qed.

Lemma W_weak_W sf : W_weak (W sf) <= W_weak sf.
Proof.
unfold W_weak. apply snd_monotone, (wcompan_idempotent' _ _).
Qed.

Lemma comp_W_weak sf : W_weak sf ° W_weak sf <= W_weak sf.
Proof.
change (snd (D_w (W sf)) <= W_weak sf).
transitivity (snd (W (W sf))).
+ apply snd_monotone, D_w_below_W.
+ apply W_weak_W.
Qed.

End HigherOrder.
