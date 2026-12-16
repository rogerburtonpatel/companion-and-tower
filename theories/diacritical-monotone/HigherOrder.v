From Stdlib Require Import Utf8.
From Coinduction Require Import lattice tower.
From DiacriticalMonotone Require Import Evolution Companion.

Section B.
Context {L : Type} {LL : CompleteLattice L}.

Lemma Bm_mon (q r : mon L) :
  Proper (leq ==> leq) (λ g : mon L, sup (λ f : mon L, f ° q <= r ° g)).
Proof.
intros g g' H. apply sup_spec. intros f Hf. apply leq_xsup.
rewrite Hf. now apply comp_leq.
Qed.

Definition Bm (q r : mon L) : mon (mon L) := {| body := _ ; Hbody := Bm_mon q r |}.

Lemma Bm_spec q r f g : f <= Bm q r g ↔ f ° q <= r ° g.
Proof.
split.
+ intros H x. transitivity (Bm q r g (q x)); [ apply H | ].
  cbn. apply sup_spec. intros h Hh. apply Hh.
+ intro H. now apply leq_xsup.
Qed.

End B.

Section HigherOrder.
Context {L : Type} {LL : CompleteLattice L}.

Variables p a : mon L.

Lemma P_mon : Proper (leq ==> leq)
  (λ sf : L_lift L, (Bm p p (fst sf), Bm p p (snd sf))).
Proof. intros x y [ H1 H2 ]. split; cbn [fst snd]; now apply Hbody. Qed.

Lemma A_mon : Proper (leq ==> leq)
  (λ sf : L_lift L, (Bm a a (snd sf), Bm (stab p a) a (snd sf))).
Proof. intros x y [ H1 H2 ]. split; cbn [fst snd]; now apply Hbody. Qed.

Definition P : mon (L_lift L) := {| body := _ ; Hbody := P_mon |}.
Definition A : mon (L_lift L) := {| body := _ ; Hbody := A_mon |}.

Lemma P_spec x y : x <= P y ↔ p_evolution p x y.
Proof.
split.
+ intros [ H1 H2 ]. split; apply Bm_spec; assumption.
+ intros [ H1 H2 ]. split; apply Bm_spec; assumption.
Qed.

Lemma A_spec x y : x <= A y ↔ a_evolution p a x y.
Proof.
split.
+ intros [ H1 H2 ]. split; apply Bm_spec; assumption.
+ intros [ H1 H2 ]. split; apply Bm_spec; assumption.
Qed.

Theorem compan_gfp : compan p a == gfp (cap P A).
Proof.
apply antisym.
+ apply sup_spec. intros f [ Hp Ha ]. apply leq_gfp. apply cap_spec.
  split; [ apply P_spec | apply A_spec ]; assumption.
+ apply leq_xsup. pose proof (gfp_pfp (cap P A)) as H.
  apply cap_spec in H. destruct H as [ Hp Ha ].
  split; [ apply P_spec | apply A_spec ]; assumption.
Qed.

Notation u := (fst (compan p a)).
Notation w := (snd (compan p a)).
Notation U := (fst (compan P A)).
Notation W := (snd (compan P A)).

Definition U_strong (sf : L_lift L) : mon L := fst (U sf).
Definition U_weak   (sf : L_lift L) : mon L := snd (U sf).
Definition W_strong (sf : L_lift L) : mon L := fst (W sf).
Definition W_weak   (sf : L_lift L) : mon L := snd (W sf).

Theorem make_upto s f :
  s ↝[ p ]     U_strong (s, f) →
  f ↝[ p ]     U_weak (s, f) →
  s ↝[ a ]     W_weak (s, f) →
  f ↝[ p # a ] W_weak (s, f) →
    (s, f) <= compan p a.
Proof.
intros Hsp Hfp Hsa Hfa. rewrite compan_gfp. apply soundness.
+ apply P_spec. split; assumption.
+ apply A_spec. split; assumption.
Qed.

Lemma compan_below_HO sf : compan p a <= U sf ∧ compan p a <= W sf.
Proof.
rewrite compan_gfp. split; [ apply gfp_below_ucompan | apply gfp_below_wcompan ].
Qed.

Lemma HO_p_compatible (F : mon (L_lift L)) :
  (∀ x y, p_evolution p x y → p_evolution p (F x) (F y)) → F ↝[P] F.
Proof.
intro H. apply evolution_iff. intros x y Hxy. apply P_spec, H, P_spec, Hxy.
Qed.

Lemma HO_a_compatible (F G : mon (L_lift L)) :
  (∀ x y, a_evolution p a x y → a_evolution p a (F x) (G y)) → F ↝[A] G.
Proof.
intro H. apply evolution_iff. intros x y Hxy. apply A_spec, H, A_spec, Hxy.
Qed.

Lemma HO_r_compatible (F : mon (L_lift L)) :
  (∀ x y, p_evolution p x x → a_evolution p a x y → a_evolution p a (F x) (F y)) →
  F ↝[P # A] F.
Proof.
intro H. apply r_evolution_iff. intros x y Hx Hxy.
apply A_spec, H; [ apply P_spec | apply A_spec ]; assumption.
Qed.

Lemma D_s_monotone : Proper (leq ==> leq)
  (λ sf : L_lift L, (fst sf ° fst sf, fst sf ° snd sf)).
Proof. intros x y [ H1 H2 ]. split; cbn [fst snd]; now apply comp_leq. Qed.

Lemma D_w_monotone : Proper (leq ==> leq)
  (λ sf : L_lift L, (fst sf ° fst sf, snd sf ° snd sf)).
Proof. intros x y [ H1 H2 ]. split; cbn [fst snd]; now apply comp_leq. Qed.

Definition D_s : mon (L_lift L) := {| body := _ ; Hbody := D_s_monotone |}.
Definition D_w : mon (L_lift L) := {| body := _ ; Hbody := D_w_monotone |}.

Lemma D_compatible : compatible P A (D_s, D_w).
Proof.
split; split; cbn [fst snd].
+ apply HO_p_compatible. intros x y H. split; apply evolution_comp; apply H.
+ apply HO_p_compatible. intros x y H. split; apply evolution_comp; apply H.
+ apply HO_a_compatible. intros x y H. split.
  - apply evolution_comp; apply H.
  - apply r_evolution_iff. intros R S HR HRS. cbn.
    apply (proj1 (evolution_iff _ _ _) (aev_strong _ _ _ _ H)).
    exact (proj1 (r_evolution_iff _ _ _ _) (aev_weak _ _ _ _ H) R S HR HRS).
+ apply HO_r_compatible. intros x y Hp Ha. split.
  - apply evolution_comp; apply Ha.
  - apply r_evolution_comp; apply Hp || apply Ha.
Qed.

Lemma Cw_monotone : Proper (leq ==> leq)
  (λ sf : L_lift L, ((bot : mon L), snd sf ° w)).
Proof. intros x y [ H1 H2 ]. split; cbn [fst snd]; [ reflexivity | now apply comp_leq ]. Qed.

Definition Cw : mon (L_lift L) := {| body := _ ; Hbody := Cw_monotone |}.

Lemma Cw_compatible : compatible P A (Cw, Cw).
Proof.
split; split; cbn [fst snd].
+ apply HO_p_compatible. intros x y H. split; cbn [fst snd].
  - apply evolution_bot.
  - apply evolution_comp; [ apply H | apply wcompan_p_compatible ].
+ apply HO_p_compatible. intros x y H. split; cbn [fst snd].
  - apply evolution_bot.
  - apply evolution_comp; [ apply H | apply wcompan_p_compatible ].
+ apply HO_a_compatible. intros x y H. split; cbn [fst snd].
  - apply evolution_bot.
  - apply r_evolution_comp; [ apply H | apply wcompan_p_compatible | apply wcompan_a_compatible ].
+ apply HO_r_compatible. intros x y Hp Ha. split; cbn [fst snd].
  - apply evolution_bot.
  - apply r_evolution_comp; [ apply Ha | apply wcompan_p_compatible | apply wcompan_a_compatible ].
Qed.

Lemma D_below_HO : D_s <= U ∧ D_w <= W.
Proof. apply (compat_below_compan P A _ D_compatible). Qed.

Lemma Cw_below_U : Cw <= U.
Proof. apply (compat_below_compan P A _ Cw_compatible). Qed.

Lemma s_U_strong sf : fst sf <= U_strong sf.
Proof. apply (proj1 (id_below_ucompan P A sf)). Qed.

Lemma f_U_weak sf : snd sf <= U_weak sf.
Proof. apply (proj2 (id_below_ucompan P A sf)). Qed.

Lemma s_W_strong sf : fst sf <= W_strong sf.
Proof. apply (proj1 (id_below_wcompan P A sf)). Qed.

Lemma f_W_weak sf : snd sf <= W_weak sf.
Proof. apply (proj2 (id_below_wcompan P A sf)). Qed.

Lemma u_U_strong sf : u <= U_strong sf.
Proof. apply (proj1 (proj1 (compan_below_HO sf))). Qed.

Lemma w_U_weak sf : w <= U_weak sf.
Proof. apply (proj2 (proj1 (compan_below_HO sf))). Qed.

Lemma u_W_strong sf : u <= W_strong sf.
Proof. apply (proj1 (proj2 (compan_below_HO sf))). Qed.

Lemma w_W_weak sf : w <= W_weak sf.
Proof. apply (proj2 (proj2 (compan_below_HO sf))). Qed.

Lemma u_U_weak sf : u <= U_weak sf.
Proof. etransitivity; [ apply ucompan_below_wcompan | apply w_U_weak ]. Qed.

Lemma u_W_weak sf : u <= W_weak sf.
Proof. etransitivity; [ apply ucompan_below_wcompan | apply w_W_weak ]. Qed.

Lemma id_U_strong sf : id <= U_strong sf.
Proof. etransitivity; [ apply id_below_ucompan | apply u_U_strong ]. Qed.

Lemma id_U_weak sf : id <= U_weak sf.
Proof. etransitivity; [ apply id_below_wcompan | apply w_U_weak ]. Qed.

Lemma id_W_strong sf : id <= W_strong sf.
Proof. etransitivity; [ apply id_below_ucompan | apply u_W_strong ]. Qed.

Lemma id_W_weak sf : id <= W_weak sf.
Proof. etransitivity; [ apply id_below_wcompan | apply w_W_weak ]. Qed.

Lemma U_strong_U sf : U_strong (U sf) <= U_strong sf.
Proof. apply fst_monotone, (ucompan_idempotent P A). Qed.

Lemma U_weak_U sf : U_weak (U sf) <= U_weak sf.
Proof. apply snd_monotone, (ucompan_idempotent P A). Qed.

Lemma W_strong_W sf : W_strong (W sf) <= W_strong sf.
Proof. apply fst_monotone, (wcompan_idempotent P A). Qed.

Lemma W_weak_W sf : W_weak (W sf) <= W_weak sf.
Proof. apply snd_monotone, (wcompan_idempotent P A). Qed.

Lemma U_W_strong sf : U_strong sf <= W_strong sf.
Proof. apply fst_monotone, (ucompan_below_wcompan P A). Qed.

Lemma U_W_weak sf : U_weak sf <= W_weak sf.
Proof. apply snd_monotone, (ucompan_below_wcompan P A). Qed.

Lemma comp_U_strong sf : U_strong sf ° U_strong sf <= U_strong sf.
Proof.
transitivity (fst (U (U sf))); [ change (fst (D_s (U sf)) <= fst (U (U sf))); apply fst_monotone, (proj1 D_below_HO) | apply U_strong_U ].
Qed.

Lemma comp_U_strong_weak sf : U_strong sf ° U_weak sf <= U_weak sf.
Proof.
transitivity (snd (U (U sf))); [ change (snd (D_s (U sf)) <= snd (U (U sf))); apply snd_monotone, (proj1 D_below_HO) | apply U_weak_U ].
Qed.

Lemma comp_U_weak_w sf : U_weak sf ° w <= U_weak sf.
Proof.
transitivity (snd (U (U sf))); [ change (snd (Cw (U sf)) <= snd (U (U sf))); apply snd_monotone, Cw_below_U | apply U_weak_U ].
Qed.

Lemma U_strong_U_weak sf : U_strong sf <= U_weak sf.
Proof.
etransitivity; [ | apply comp_U_strong_weak ].
intro R; apply (Hbody (U_strong sf)). apply id_U_weak.
Qed.

Lemma comp_W_weak sf : W_weak sf ° W_weak sf <= W_weak sf.
Proof.
transitivity (snd (W (W sf))); [ change (snd (D_w (W sf)) <= snd (W (W sf))); apply snd_monotone, (proj2 D_below_HO) | apply W_weak_W ].
Qed.

Lemma comp_W_strong sf : W_strong sf ° W_strong sf <= W_strong sf.
Proof.
transitivity (fst (W (W sf))); [ | apply W_strong_W ].
change (fst (D_s (W sf)) <= fst (W (W sf))). apply fst_monotone. transitivity (U (W sf)); [ apply (proj1 D_below_HO) | apply (ucompan_below_wcompan P A) ].
Qed.

End HigherOrder.
