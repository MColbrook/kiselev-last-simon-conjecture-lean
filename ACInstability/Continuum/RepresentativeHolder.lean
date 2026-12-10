/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.RepresentativeFTC
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The actual L² interval integral and the half-Hölder trace estimate. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap ENNReal NNReal BoundedContinuousFunction

namespace ACInstability.Continuum

theorem halfLineMeasure_Ioc (x y : ℝ≥0) :
    halfLineMeasure (Ioc (x:ℝ) y) = ENNReal.ofReal ((y:ℝ)-x) := by
  change (volume.restrict (Ioi (0:ℝ))) (Ioc (x:ℝ) y) = _
  rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr
    (show Ioc (x:ℝ) y ⊆ Ioi 0 from fun _ h => x.property.trans_lt h.1),
    Real.volume_Ioc]

theorem norm_intervalIntegral_le_sqrt_mul (u : HalfLineL2) (x y : ℝ≥0)
    (hxy : x ≤ y) :
    ‖∫ t in (x:ℝ)..(y:ℝ), u t‖ ≤ Real.sqrt ((y:ℝ)-x) * ‖u‖ := by
  have hfinite : halfLineMeasure (Ioc (x:ℝ) y) ≠ ∞ := by
    rw [halfLineMeasure_Ioc]
    exact ENNReal.ofReal_ne_top
  let χ : HalfLineL2 := indicatorConstLp 2 measurableSet_Ioc hfinite (1:ℂ)
  have hinner : ⟪χ,u⟫_ℂ = ∫ t in (x:ℝ)..(y:ℝ), u t := by
    rw [L2.inner_def]
    calc
      _ = ∫ t, (Ioc (x:ℝ) y).indicator (fun t => u t) t ∂halfLineMeasure := by
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Ioc)
          (hμs:=hfinite) (c:=(1:ℂ))] with t ht
        change χ t = (Ioc (x:ℝ) y).indicator (fun _ => (1:ℂ)) t at ht
        rw [ht]
        by_cases hmem : t ∈ Ioc (x:ℝ) y
        · simp [hmem]
        · simp [hmem]
      _ = ∫ t in Ioc (x:ℝ) y, u t ∂halfLineMeasure := integral_indicator measurableSet_Ioc
      _ = ∫ t in Ioc (x:ℝ) y, u t := by
        change (∫ t, u t ∂((volume.restrict (Ioi (0:ℝ))).restrict (Ioc (x:ℝ) y))) = _
        rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
          (show Ioc (x:ℝ) y ⊆ Ioi 0 from fun _ h => x.property.trans_lt h.1)]
      _ = _ := (intervalIntegral.integral_of_le (show (x:ℝ) ≤ y from hxy)).symm
  have hnorm : ‖χ‖ = Real.sqrt ((y:ℝ)-x) := by
    dsimp only [χ]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [norm_one,one_mul,ENNReal.toReal_ofNat,measureReal_def,
      halfLineMeasure_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (show (x:ℝ) ≤ y from hxy)),
      Real.sqrt_eq_rpow]
  rw [← hinner]
  exact (norm_inner_le_norm χ u).trans_eq (by rw [hnorm])

/-- The spatial half-Hölder estimate uses the actual weak derivative norm. -/
theorem continuousRepresentative_norm_sub_le (u : sobolevH1) (x y : ℝ≥0) :
    ‖continuousRepresentative u y - continuousRepresentative u x‖ ≤
      Real.sqrt (|(y:ℝ)-x|) * ‖maximalDerivative u‖ := by
  rcases le_total x y with hxy | hyx
  · rw [continuousRepresentative_ftc]
    simpa only [abs_of_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ y from hxy))] using
      norm_intervalIntegral_le_sqrt_mul (maximalDerivative u) x y hxy
  · rw [norm_sub_rev,continuousRepresentative_ftc]
    simpa only [abs_of_nonpos (sub_nonpos.mpr (show (y:ℝ) ≤ x from hyx)),neg_sub] using
      norm_intervalIntegral_le_sqrt_mul (maximalDerivative u) y x hyx

end ACInstability.Continuum
