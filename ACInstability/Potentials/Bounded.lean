module

public import ACInstability.Potentials
public import ACInstability.Background
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Canonical bounded-potential wrappers for the actual Jacobi operators.
Their values are literally the constructed unit-site sequences. -/

public section
noncomputable section

open scoped BoundedContinuousFunction Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open ACInstability.Transfer

namespace ACInstability

@[expose] def boundedBackground : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete backgroundSite (1 / 8)
    (fun n => by rw [Real.norm_of_nonneg (backgroundSite_nonneg n)]; exact backgroundSite_le_eighth n)

@[expose] def boundedPerturbation : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete perturbationSite (height 3)
    (fun n => by rw [Real.norm_of_nonneg (perturbationSite_nonneg n)]; exact perturbationSite_le_first_height n)

@[expose] def boundedCappedPerturbation (J : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (cappedPerturbationSite J) (height (J + 3))
    (fun n => by rw [Real.norm_of_nonneg (cappedPerturbationSite_nonneg J n)]; exact min_le_right _ _)

@[simp] theorem boundedBackground_apply (n : ℕ) : boundedBackground n = backgroundSite n := rfl
@[simp] theorem boundedPerturbation_apply (n : ℕ) : boundedPerturbation n = perturbationSite n := rfl
@[simp] theorem boundedCappedPerturbation_apply (J n : ℕ) :
    boundedCappedPerturbation J n = cappedPerturbationSite J n := rfl

@[simp] theorem boundedBackground_coe : (boundedBackground : ℕ → ℝ) = backgroundSite := rfl
@[simp] theorem boundedPerturbation_coe : (boundedPerturbation : ℕ → ℝ) = perturbationSite := rfl
@[simp] theorem boundedCappedPerturbation_coe (J : ℕ) :
    (boundedCappedPerturbation J : ℕ → ℝ) = cappedPerturbationSite J := rfl

theorem boundedBackground_norm_le : ‖boundedBackground‖ ≤ 1 / 8 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr
  intro n
  rw [boundedBackground_apply, Real.norm_of_nonneg (backgroundSite_nonneg n)]
  exact backgroundSite_le_eighth n

theorem boundedCappedPerturbation_norm (J : ℕ) : ‖boundedCappedPerturbation J‖ = height (J + 3) := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (height_nonneg (J + 3))).mpr
    intro n
    rw [boundedCappedPerturbation_apply, Real.norm_of_nonneg (cappedPerturbationSite_nonneg J n)]
    exact min_le_right _ _
  · have h := (boundedCappedPerturbation J).norm_coe_le_norm 0
    simpa only [boundedCappedPerturbation_apply, cappedPerturbationSite_zero,
      Real.norm_of_nonneg (height_nonneg _)] using h

theorem boundedCappedPerturbation_norm_tendsto_zero :
    Tendsto (fun J : ℕ => ‖boundedCappedPerturbation J‖) atTop (nhds 0) := by
  simp_rw [boundedCappedPerturbation_norm]
  exact shifted_height_tendsto_zero

/-- The actual canonical potential supplied to the Jacobi operator has
uniformly bounded real Euclidean transfer matrices at almost every band energy. -/
theorem ae_boundedBackground_transfer_bound :
    ∀ᵐ E : ℝ ∂volume, E ∈ Ioo (-2 : ℝ) 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, euclideanOpNorm (discreteTransfer boundedBackground E n) ≤ C := by
  filter_upwards [Background.ae_background_discrete_transfer_bounded] with E hE hband
  obtain ⟨C, hC, hbound⟩ := hE hband
  exact ⟨C, hC, hbound⟩

end ACInstability
