/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBlochRegularity

/-! The harmless constant negative extension of a forward Bloch state is
locally absolutely continuous on the whole line. This supplies genuine
whole-line weak-derivative inputs for the compact cutoff packets. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet
open WholeLine

local instance matrixCompleteBlochAC : CompleteSpace (GeneralTransfer.Mat ℂ) := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => ℂ)
  exact inferInstanceAs (CompleteSpace (Fin 2→Fin 2→ℂ))

theorem continuumBlochState_clip (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (x : ℝ) :
    continuumBlochState q l E w x=continuumBlochState q l E w (max x 0) := by
  by_cases hx : 0≤x
  · rw [max_eq_left hx]
  · rw [max_eq_right (lt_of_not_ge hx).le,continuumBlochState_zero,
      continuumBlochState_of_neg q l E w x (lt_of_not_ge hx)]

theorem continuumBlochState_entry_locally_ac (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ)
    (a b : ℝ) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun x => continuumBlochState q l E w x i) a b := by
  let U := forwardPotential (boundedContinuumPeriodicPotential q l) 0
  let R := max (0:ℝ) (max a b)
  have hR : 0≤R := le_max_left _ _
  obtain ⟨K,hK⟩ := IntegralODE.halfLineSolution_lipschitzOn
    (GeneralTransfer.coefficientBound_nonneg U (E:ℂ))
    (GeneralTransfer.coefficient U (E:ℂ))
    (GeneralTransfer.coefficient_aestronglyMeasurable U (E:ℂ))
    (GeneralTransfer.coefficient_ae_bound U (E:ℂ)) 1 R hR
  change LipschitzOnWith K (GeneralTransfer.algebraTransfer U (E:ℂ)) (Icc (0:ℝ) R) at hK
  have hrow := (weightedEntryCLM w i).lipschitzWith.comp_lipschitzOnWith hK
  have hclip : MapsTo (fun x : ℝ => max x 0) (uIcc a b) (Icc (0:ℝ) R) := by
    intro x hx
    exact ⟨le_max_right _ _,max_le (hx.2.trans (le_max_right _ _)) hR⟩
  have hL := hrow.comp ((LipschitzWith.id.max_const (0:ℝ)).lipschitzOnWith
    (s:=uIcc a b)) hclip
  have hAC := hL.absolutelyContinuousOnInterval
  change AbsolutelyContinuousOnInterval
    (fun x : ℝ => weightedTransfer U (E:ℂ) w (max x 0) i) a b at hAC
  convert hAC using 1
  funext x
  rw [weightedTransfer_periodic_eq,← continuumBlochState_clip q l E w x]

theorem continuumBlochValue_locally_ac (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (continuumBlochValue q l E w) a b :=
  continuumBlochState_entry_locally_ac q l E w a b 0

theorem continuumBlochDerivative_locally_ac (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (continuumBlochDerivative q l E w) a b :=
  continuumBlochState_entry_locally_ac q l E w a b 1
end ACInstability.Floquet
