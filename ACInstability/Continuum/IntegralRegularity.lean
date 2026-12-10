/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.HalfLineIntegralODE

/-! Local Lipschitz and absolute continuity of the actual bounded-measurable
linear integral solution. This regularity is proved from its integral identity;
no extra regularity of the time coefficient is required. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace ACInstability.IntegralODE
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem integral_solution_dist_le {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) (f : C(Icc a b,H))
    (hf : ∀ t : Icc a b, f t=u₀+∫ s in a..t.1,A s (extendCurve hab f s))
    (x y : ℝ) (hx : x∈Icc a b) (hy : y∈Icc a b) :
    dist (extendCurve hab f x) (extendCurve hab f y)≤M*‖f‖*dist x y := by
  have hi := coefficient_curve_integrableOn hab hM A hA hAM f
  have hix : IntervalIntegrable (fun s => A s (extendCurve hab f s)) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl hx.2))
  have hiy : IntervalIntegrable (fun s => A s (extendCurve hab f s)) volume a y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl hy.2))
  have hAM' : ∀ᵐ s : ℝ, s∈Icc a b → ‖A s‖≤M :=
    (ae_restrict_iff' measurableSet_Icc).mp hAM
  have hb : ∀ᵐ s : ℝ, s∈uIoc y x → ‖A s (extendCurve hab f s)‖≤M*‖f‖ := by
    filter_upwards [hAM'] with s hs hsyx
    have hsab : s∈Icc a b := uIcc_subset_Icc hy hx (uIoc_subset_uIcc hsyx)
    exact ((A s).le_opNorm _).trans
      (mul_le_mul (hs hsab) (norm_extendCurve_le hab f s) (norm_nonneg _) hM)
  rw [dist_eq_norm,extendCurve_of_mem hab f hx,extendCurve_of_mem hab f hy,
    hf ⟨x,hx⟩,hf ⟨y,hy⟩,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left hix hiy,Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hb

theorem solutionOn_lipschitzOn {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M) (u₀ : H) :
    LipschitzOnWith ⟨M*‖solutionOn hab hM A hA hAM u₀‖,by positivity⟩
      (extendCurve hab (solutionOn hab hM A hA hAM u₀)) (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact integral_solution_dist_le hab hM A hA hAM u₀ _
    (solutionOn_spec hab hM A hA hAM u₀) x y hx hy

theorem halfLineSolution_lipschitzOn {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (R : ℝ) (hR : 0≤R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (halfLineSolution hM A hA hAM u₀) (Icc (0:ℝ) R) := by
  let f := finiteHalfLineSolution hM A hA hAM u₀ R hR
  refine ⟨⟨M*‖f‖,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [halfLineSolution_eq_finite hM A hA hAM u₀ R hR x hx,
    halfLineSolution_eq_finite hM A hA hAM u₀ R hR y hy]
  exact integral_solution_dist_le hR hM A (coefficient_measurable_Icc A hA R)
    (coefficient_norm_Icc A hAM R) u₀ f
    (finiteHalfLineSolution_spec hM A hA hAM u₀ R hR) x y hx hy

theorem halfLineSolution_absolutelyContinuous {M : ℝ} (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (R : ℝ) (hR : 0≤R) :
    AbsolutelyContinuousOnInterval (halfLineSolution hM A hA hAM u₀) 0 R := by
  obtain ⟨K,hK⟩ := halfLineSolution_lipschitzOn hM A hA hAM u₀ R hR
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  rwa [uIcc_of_le hR]
end ACInstability.IntegralODE
