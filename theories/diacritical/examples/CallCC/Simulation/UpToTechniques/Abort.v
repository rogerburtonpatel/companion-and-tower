(************************************************************************)
(* Copyright 2017 Piotr Polesiuk                                        *)
(* CC BY 4.0                                                            *)
(*                                                                      *)
(* This file contains the correctness proof for abort.                  *)
(************************************************************************)

From Stdlib Require Import Utf8.
Require Import Diacritical.progress.Lib.
Require Import Diacritical.examples.CallCC.ContLang.Lib.
Require Import Diacritical.examples.CallCC.Simulation.Core.
Require Import Diacritical.examples.CallCC.Simulation.UpToTechniques.Core.
Require Import Diacritical.examples.CallCC.Simulation.UpToTechniques.Continuity.
Require Import Diacritical.examples.CallCC.Simulation.UpToTechniques.Monotonicity.

#[global] Instance Evolution_abort :
  abort !↝ combo_str & combo.
Proof.
  intros R Q S Hpr; split;
    [ take abort; take_done; apply Hpr
    | take abort; take_done; apply Hpr | ].
  intros e [ Σ α p₁ p₂ Hp ]; simpl.
  exists p₂; split; [ apply red_rtc1; constructor | ].
  take_done; pr_assumption.
Qed.