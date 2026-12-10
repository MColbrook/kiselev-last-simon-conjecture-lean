module

public import ACInstability.Continuum.GeneralTransferIntegral

/-! Genuine scalar initial-value equations for an arbitrary weighted column
of the measurable-coefficient fundamental. Bounded scalar row functionals
are explicitly commuted through the already proved matrix Bochner integral.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Matrix Matrix.Norms.Operator
namespace ACInstability.Floquet
open GeneralTransfer

local instance matrixCompleteWeighted : CompleteSpace (Mat ℂ) := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => ℂ)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ℂ))

def weightedEntryCLM (w : Fin 2 → ℂ) (i : Fin 2) : Mat ℂ →L[ℝ] ℂ :=
  (((ContinuousLinearMap.mul ℝ ℂ).flip (w 0)).comp (entryCLM i 0)) +
    (((ContinuousLinearMap.mul ℝ ℂ).flip (w 1)).comp (entryCLM i 1))

theorem weightedEntryCLM_apply (w : Fin 2 → ℂ) (i : Fin 2) (T : Mat ℂ) :
    weightedEntryCLM w i T = T i 0 * w 0 + T i 1 * w 1 := rfl

theorem weightedEntry_generator (v : ℝ) (z : ℂ) (w : Fin 2 → ℂ) (T : Mat ℂ) (i : Fin 2) :
    weightedEntryCLM w i (generator v z * T) =
      (if i = 0 then weightedEntryCLM w 1 T else
        ((v : ℂ) - z) * weightedEntryCLM w 0 T) := by
  fin_cases i <;>
    simp [weightedEntryCLM_apply, generator, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]
  all_goals ring

def weightedTransfer (U : Continuum.BoundedRealPotential) (z : ℂ)
    (w : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  fun i => weightedEntryCLM w i (algebraTransfer U z t)

theorem weightedTransfer_eq_mulVec (U : Continuum.BoundedRealPotential) (z : ℂ)
    (w : Fin 2 → ℂ) (t : ℝ) :
    weightedTransfer U z w t = algebraTransfer U z t *ᵥ w := by
  ext i
  simp [weightedTransfer, weightedEntryCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem weightedTransfer_zero (U : Continuum.BoundedRealPotential) (z : ℂ) (w : Fin 2 → ℂ) :
    weightedTransfer U z w 0 = w := by
  rw [weightedTransfer_eq_mulVec, algebraTransfer_zero, Matrix.one_mulVec]

theorem weightedTransfer_continuousOn (U : Continuum.BoundedRealPotential) (z : ℂ)
    (w : Fin 2 → ℂ) : ContinuousOn (weightedTransfer U z w) (Ici 0) := by
  apply continuousOn_pi.mpr
  intro i
  exact (weightedEntryCLM w i).continuous.comp_continuousOn (algebraTransfer_continuousOn U z)

theorem weightedTransfer_integral_eq (U : Continuum.BoundedRealPotential) (z : ℂ)
    (w : Fin 2 → ℂ) (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    weightedTransfer U z w t i = w i + ∫ s in (0 : ℝ)..t,
      (if i = 0 then weightedTransfer U z w s 1
       else ((U s : ℂ) - z) * weightedTransfer U z w s 0) := by
  have h := congrArg (weightedEntryCLM w i) (algebraTransfer_integral_eq U z t ht)
  rw [map_add, ← (weightedEntryCLM w i).intervalIntegral_comp_comm
    (algebraTransfer_integrand_intervalIntegrable U z t ht)] at h
  have hone : weightedEntryCLM w i (1 : Mat ℂ) = w i := by
    fin_cases i <;> simp [weightedEntryCLM_apply]
  rw [hone] at h
  change weightedEntryCLM w i (algebraTransfer U z t) = _
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact weightedEntry_generator (U s) z w (algebraTransfer U z s) i

theorem weightedTransfer_integrand_intervalIntegrable
    (U : Continuum.BoundedRealPotential) (z : ℂ) (w : Fin 2 → ℂ)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    IntervalIntegrable (fun s => if i = 0 then weightedTransfer U z w s 1
      else ((U s : ℂ) - z) * weightedTransfer U z w s 0) volume 0 t := by
  have hi := algebraTransfer_integrand_intervalIntegrable U z t ht
  have hw : IntervalIntegrable
      (fun s => weightedEntryCLM w i (generator (U s) z * algebraTransfer U z s)) volume 0 t :=
    ⟨(weightedEntryCLM w i).integrable_comp hi.1,
      (weightedEntryCLM w i).integrable_comp hi.2⟩
  simpa only [weightedTransfer, weightedEntry_generator] using hw
end ACInstability.Floquet
