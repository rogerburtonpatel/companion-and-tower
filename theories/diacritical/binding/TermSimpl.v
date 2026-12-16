From Stdlib Require Import Utf8.
Require Import Diacritical.binding.Core.
Require Import Diacritical.binding.Properties.

Create HintDb term_simpl.
Create HintDb term_simpl_raw.

Ltac fold_fmap_goal :=
  repeat match goal with
  | |- context[ ?map ?A ?B ?f ?t ] =>
    match map with
    | @fmap ?Obj ?Arr ?F ?m _ => fail 1
    | _ =>
      match type of map with
      | ∀ A B : ?Obj, _ → ?F A → ?F B =>
        change (map A B f t) with (@fmap Obj _ F map _ A B f t)
      end
    end
  end.

Ltac fold_fmap_in H :=
  repeat match type of H with
  | context[ ?map ?A ?B ?f ?t ] =>
    match map with
    | @fmap ?Obj ?Arr ?F ?m _ => fail 1
    | _ =>
      match type of map with
      | ∀ A B : ?Obj, _ → ?F A → ?F B =>
        change (map A B f t) with (@fmap Obj _ F map _ A B f t) in H
      end
    end
  end.

Tactic Notation "fold_fmap" := fold_fmap_goal.
Tactic Notation "fold_fmap" "in" hyp(H) := fold_fmap_in H.

Ltac fold_bind_goal :=
  repeat match goal with
  | |- context[ ?bnd ?A ?B ?f ?t ] =>
    match bnd with
    | @bind ?Obj ?Sub ?F ?b _ => fail 1
    | _ =>
      match type of bnd with
      | ∀ A B : ?Obj, _ → ?F A → ?F B =>
        change (bnd A B f t) with (@bind Obj _ F bnd _ A B f t)
      end
    end
  end.

Ltac fold_bind_in H :=
  repeat match type of H with
  | context[ ?bnd ?A ?B ?f ?t ] =>
    match bnd with
    | @bind ?Obj ?Sub ?F ?b _ => fail 1
    | _ =>
      match type of bnd with
      | ∀ A B : ?Obj, _ → ?F A → ?F B =>
        change (bnd A B f t) with (@bind Obj _ F bnd _ A B f t) in H
      end
    end
  end.

Tactic Notation "fold_bind" := fold_bind_goal.
Tactic Notation "fold_bind" "in" hyp(H) := fold_bind_in H.

Ltac fold_fmap_and_bind_goal :=
  repeat match goal with
  | |- context[ ?ff ?A ?B ?f ?t ] =>
    match ff with
    | @fmap ?Obj ?Arr ?F ?m _ => fail 1
    | @bind ?Obj ?Sub ?F ?m _ => fail 1
    | _ =>
      match type of ff with
      | ∀ A B : ?Obj, _ → ?F A → ?F B =>
        change (ff A B f t) with (@fmap Obj _ F ff _ A B f t) ||
        change (ff A B f t) with (@bind Obj _ F ff _ A B f t)
      end
    end
  end.

Ltac fold_fmap_and_bind_in H :=
  repeat match type of H with
  | context[ ?ff ?A ?B ?f ?t ] =>
    match ff with
    | @fmap ?Obj ?Arr ?F ?m _ => fail 1
    | @bind ?Obj ?Sub ?F ?m _ => fail 1
    | _ =>
      match type of ff with
      | ∀ A B : ?Obj, _ → ?F A → ?F B =>
        change (ff A B f t) with (@fmap Obj _ F ff _ A B f t) in H ||
        change (ff A B f t) with (@bind Obj _ F ff _ A B f t) in H
      end
    end
  end.

Tactic Notation "fold_fmap_and_bind" := fold_fmap_and_bind_goal.
Tactic Notation "fold_fmap_and_bind" "in" hyp(H) := fold_fmap_and_bind_in H.

Ltac fold_shift_goal :=
  repeat match goal with
  | |- context[ @fmap ?Obj ?Arr ?G ?map ?MF ?A _
         (@mk_shift ?Obj ?Arr ?Inc ?Sh ?A)
         ?t
       ] =>
    change (@fmap Obj Arr G map MF A _ (@mk_shift Obj Arr Inc Sh A) t)
    with (@shift Obj Arr G map MF Inc Sh A t)
  end.

Ltac fold_shift_in H :=
  repeat match type of H with
  | context[ @fmap ?Obj ?Arr ?G ?map ?MF ?A _
      (@mk_shift ?Obj ?Arr ?Inc ?Sh ?A)
      ?t
    ] =>
    change (@fmap Obj Arr G map MF A _ (@mk_shift Obj Arr Inc Sh A) t)
    with (@shift Obj Arr G map MF Inc Sh A t) in H
  end.

Tactic Notation "fold_shift" := fold_shift_goal.
Tactic Notation "fold_shift" "in" hyp(H) := fold_shift_in H.

Ltac fold_subst_goal :=
  repeat match goal with
  | |- context[ @bind ?Obj ?Sub ?G ?bnd ?BF _ ?A
         (@mk_subst ?Obj ?Sub ?F ?Inc ?Sb ?A ?v)
         ?t
       ] =>
    change (@bind Obj Sub G bnd BF _ A (@mk_subst Obj Sub F Inc Sb A v) t)
    with (@subst Obj Sub G bnd BF F Inc Sb A t v)
  end.

Ltac fold_subst_in H :=
  repeat match type of H with
  | context[ @bind ?Obj ?Sub ?G ?bnd ?BF _ ?A
      (@mk_subst ?Obj ?Sub ?F ?Inc ?Sb ?A ?v)
      ?t
    ] =>
    change (@bind Obj Sub G bnd BF _ A (@mk_subst Obj Sub F Inc Sb A v) t)
    with (@subst Obj Sub G bnd BF F Inc Sb A t v) in H
  end.

Tactic Notation "fold_subst" := fold_subst_goal.
Tactic Notation "fold_subst" "in" hyp(H) := fold_subst_in H.

Ltac term_simpl_goal :=
  repeat (
    unfold subst, shift, bind, fmap; simpl;
    repeat (autorewrite with term_simpl_raw; simpl);
    fold_fmap_and_bind; fold_shift; fold_subst;
    repeat match goal with
    | |- context[ fmap ?f (subst ?t ?v) ] => rewrite (fmap_subst f t v)
    | |- context[ fmap (liftA (G:=?Inc) ?f) (shift (Inc:=?Inc) ?t) ] =>
      rewrite (fmap_liftA_shift_comm f t)
    | |- context[ bind ?f (subst ?t ?v) ] => rewrite (bind_subst f t v)
    | |- context[ bind (liftS (G:=?Inc) ?f) (shift (Inc:=?Inc) ?t) ] =>
      rewrite (bind_liftS_shift_comm f t)
    | |- context[ subst (Inc:=?Inc) (shift (Inc:=?Inc) ?t) ?v ] =>
      rewrite (subst_shift_id t v)
    end;
    try autorewrite with term_simpl
  ).

Ltac term_simpl_in H :=
  repeat (
    unfold subst, shift, bind, fmap in H; simpl in H;
    repeat (autorewrite with term_simpl_raw in H; simpl in H);
    fold_fmap_and_bind in H; fold_shift in H; fold_subst in H;
    repeat match type of H with
    | context[ fmap ?f (subst ?t ?v) ] => rewrite (fmap_subst f t v) in H
    | context[ fmap (liftA (G:=?Inc) ?f) (shift (Inc:=?Inc) ?t) ] =>
      rewrite (fmap_liftA_shift_comm f t) in H
    | context[ bind ?f (subst ?t ?v) ] => rewrite (bind_subst f t v) in H
    | context[ bind (liftS (G:=?Inc) ?f) (shift (Inc:=?Inc) ?t) ] =>
      rewrite (bind_liftS_shift_comm f t) in H
    | context[ subst (Inc:=?Inc) (shift (Inc:=?Inc) ?t) ?v ] =>
      rewrite (subst_shift_id t v) in H
    end;
    try autorewrite with term_simpl in H
  ).

Tactic Notation "term_simpl" := term_simpl_goal.
Tactic Notation "term_simpl" "in" hyp(H) := term_simpl_in H.