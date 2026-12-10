/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.GeneralTransferRegularity

/-! Scalar entry integral equations for the actual fundamental matrix.
This explicitly pulls bounded entry functionals through the proved matrix
Bochner integral. The resulting scalar identities avoid dependence on a
choice of equivalent finite-dimensional matrix norm in the statement. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator
namespace ACInstability.GeneralTransfer
variable {𝕜 : Type*} [RCLike 𝕜]

local instance matrixCompleteIntegral : CompleteSpace (Mat 𝕜) := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => 𝕜)
  exact inferInstanceAs (CompleteSpace (Fin 2→Fin 2→𝕜))

theorem algebraTransfer_integrand_intervalIntegrable
    (V : Continuum.BoundedRealPotential) (e : 𝕜) (x : ℝ) (hx : 0≤x) :
    IntervalIntegrable (fun s => generator (V s) e*algebraTransfer V e s) volume 0 x := by
  let hM := coefficientBound_nonneg V e
  let A := coefficient V e
  let hA := coefficient_aestronglyMeasurable V e
  let hAM := coefficient_ae_bound V e
  let f := IntegralODE.finiteHalfLineSolution hM A hA hAM 1 x hx
  have hi := IntegralODE.coefficient_curve_integrableOn hx hM A
    (IntegralODE.coefficient_measurable_Icc A hA x)
    (IntegralODE.coefficient_norm_Icc A hAM x) f
  have he : (fun s => A s (IntegralODE.extendCurve hx f s))=ᵐ[
      volume.restrict (Icc (0:ℝ) x)]
      (fun s => generator (V s) e*algebraTransfer V e s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change A s (IntegralODE.extendCurve hx f s)=A s
      (IntegralODE.halfLineSolution hM A hA hAM 1 s)
    rw [IntegralODE.halfLineSolution_eq_finite hM A hA hAM 1 x hx s hs]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (hi.congr he)

theorem algebraTransfer_entry_integral_eq
    (V : Continuum.BoundedRealPotential) (e : 𝕜) (x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    algebraTransfer V e x i j=(1:Mat 𝕜) i j+
      ∫ s in (0:ℝ)..x, (generator (V s) e*algebraTransfer V e s) i j := by
  have h := congrArg (entryCLM (𝕜:=𝕜) i j) (algebraTransfer_integral_eq V e x hx)
  rw [map_add,← (entryCLM (𝕜:=𝕜) i j).intervalIntegral_comp_comm
    (algebraTransfer_integrand_intervalIntegrable V e x hx)] at h
  exact h

theorem algebraTransfer_entry_integral_eq_explicit
    (V : Continuum.BoundedRealPotential) (e : 𝕜) (x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    algebraTransfer V e x i j=(if i=j then 1 else 0)+
      ∫ s in (0:ℝ)..x,
        (if i=0 then algebraTransfer V e s 1 j
          else (algebraMap ℝ 𝕜 (V s)-e)*algebraTransfer V e s 0 j) := by
  have h := algebraTransfer_entry_integral_eq V e x hx i j
  fin_cases i <;> simpa [generator,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] using h
end ACInstability.GeneralTransfer
