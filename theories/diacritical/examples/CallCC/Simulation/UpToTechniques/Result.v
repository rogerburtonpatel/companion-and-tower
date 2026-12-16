(************************************************************************)
(* Copyright 2017 Piotr Polesiuk                                        *)
(* CC BY 4.0                                                            *)
(*                                                                      *)
(* This file contains the correctness proof for result.                 *)
(************************************************************************)

From Stdlib Require Import Utf8.
Require Import Diacritical.progress.Lib.
Require Import Diacritical.examples.CallCC.ContLang.Lib.
Require Import Diacritical.examples.CallCC.Simulation.Core.
Require Import Diacritical.examples.CallCC.Simulation.UpToTechniques.Core.
Require Import Diacritical.examples.CallCC.Simulation.UpToTechniques.Continuity.
Require Import Diacritical.examples.CallCC.Simulation.UpToTechniques.Monotonicity.

#[global] Instance Evolution_result :
  result !↝ combo_str & combo.
Proof.
  intros R Q S Hpr; split;
    [ take result; take_done; apply Hpr
    | take result; take_done; apply Hpr | ].
  intros e [ Σ v₁ v₂ ]; simpl.
  exists v₂; reflexivity.
Qed.