module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.NormNum

/-! The actual bounded half-line Jacobi operator. Coordinates start at zero,
so coordinate `n` represents the source paper's site `n+1`; the missing
coordinate to the left of zero has Dirichlet value zero. -/

public noncomputable section
open scoped InnerProductSpace ENNReal BoundedContinuousFunction
namespace ACInstability.Discrete

/-- Complex square-summable sequences on the zero-based half-line. -/
abbrev State := lp (fun _ : ℕ => ℂ) 2

/-- Coordinate delta vector. -/
@[expose] def delta (n : ℕ) : State := lp.single 2 n 1

theorem delta_orthonormal : Orthonormal ℂ delta := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [delta, lp.inner_single_left, lp.single_apply, Pi.single_apply]

/-- The unilateral right shift, constructed as an isometry of Hilbert sums. -/
@[expose] def rightShiftIsometry : State →ₗᵢ[ℂ] State :=
  ((delta_orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily).linearIsometry

@[expose] def rightShift : State →L[ℂ] State :=
  rightShiftIsometry.toContinuousLinearMap

theorem rightShift_single (n : ℕ) (z : ℂ) :
    rightShift (lp.single 2 n z) = lp.single 2 (n+1) z := by
  change rightShiftIsometry (lp.single 2 n z) = _
  simp [rightShiftIsometry, LinearIsometry.toSpanSingleton_apply, delta,
    ← lp.single_smul]

theorem rightShift_zero_coordinate (u : State) : rightShift u 0 = 0 := by
  have h : (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 0).comp rightShift = 0 := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro n
    apply ContinuousLinearMap.ext
    intro z
    change rightShift (lp.single 2 n z) 0 = 0
    rw [rightShift_single]
    simp [lp.single_apply, Pi.single_apply]
  exact congrArg (fun T : State →L[ℂ] ℂ => T u) h

theorem rightShift_succ_coordinate (u : State) (n : ℕ) :
    rightShift u (n+1) = u n := by
  have h : (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (n+1)).comp rightShift =
      lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro k
    apply ContinuousLinearMap.ext
    intro z
    change rightShift (lp.single (E := fun _ : ℕ => ℂ) 2 k z) (n+1) =
      (lp.single (E := fun _ : ℕ => ℂ) 2 k z) n
    rw [rightShift_single]
    simp [lp.single_apply, Pi.single_apply]
  exact congrArg (fun T : State →L[ℂ] ℂ => T u) h

/-- The left shift is the Hilbert-space adjoint of the unilateral shift. -/
@[expose] def leftShift : State →L[ℂ] State := rightShift.adjoint

theorem leftShift_coordinate (u : State) (n : ℕ) : leftShift u n = u (n+1) := by
  have h := rightShift.adjoint_inner_right (delta n) u
  simpa [leftShift, delta, lp.inner_single_left, rightShift_single] using h

/-- Pointwise multiplication by a bounded real potential preserves ℓ². -/
@[expose] def potentialVector (v : ℕ →ᵇ ℝ) (u : State) : State :=
  ⟨fun n => (v n : ℂ) * u n, by
    apply ((lp.memℓp u).const_smul (‖v‖ : ℂ)).mono'
    intro n
    simpa [norm_mul, norm_smul, Complex.norm_real, abs_of_nonneg (norm_nonneg v)] using
      mul_le_mul_of_nonneg_right (v.norm_coe_le_norm n) (norm_nonneg (u n))⟩

@[expose] def potentialLinearMap (v : ℕ →ᵇ ℝ) : State →ₗ[ℂ] State where
  toFun := potentialVector v
  map_add' u w := by
    ext n
    change (v n : ℂ) * (u n + w n) = (v n : ℂ) * u n + (v n : ℂ) * w n
    exact mul_add _ _ _
  map_smul' z u := by ext n; simp [potentialVector, mul_left_comm]

theorem potentialVector_norm_le (v : ℕ →ᵇ ℝ) (u : State) :
    ‖potentialVector v u‖ ≤ ‖v‖ * ‖u‖ := by
  have h : ‖potentialVector v u‖ ≤ ‖(‖v‖ : ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    change ‖(v n : ℂ) * u n‖ ≤ ‖(‖v‖ : ℂ) * u n‖
    simpa [norm_mul,
      Complex.norm_real, abs_of_nonneg (norm_nonneg v)] using
      mul_le_mul_of_nonneg_right (v.norm_coe_le_norm n) (norm_nonneg (u n))
  rw [lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at h
  simpa [Complex.norm_real, abs_of_nonneg (norm_nonneg v)] using h

/-- The bounded diagonal multiplication operator by the real potential. -/
@[expose] def potentialOperator (v : ℕ →ᵇ ℝ) : State →L[ℂ] State :=
  (potentialLinearMap v).mkContinuous ‖v‖ (potentialVector_norm_le v)

@[simp] theorem potentialOperator_coordinate (v : ℕ →ᵇ ℝ) (u : State) (n : ℕ) :
    potentialOperator v u n = (v n : ℂ) * u n := rfl

theorem potentialOperator_inner (v : ℕ →ᵇ ℝ) (u w : State) :
    inner ℂ (potentialOperator v u) w = inner ℂ u (potentialOperator v w) := by
  simp only [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp [RCLike.inner_apply, mul_comm, mul_left_comm]

theorem potentialOperator_selfAdjoint (v : ℕ →ᵇ ℝ) :
    IsSelfAdjoint (potentialOperator v) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u w
  simp only [lp.inner_eq_tsum, potentialOperator_coordinate]
  apply tsum_congr
  intro n
  simp [RCLike.inner_apply, mul_assoc, mul_comm, mul_left_comm]

/-- The actual Dirichlet half-line Jacobi operator with unit off-diagonals. -/
@[expose] def jacobi (v : ℕ →ᵇ ℝ) : State →L[ℂ] State :=
  rightShift + leftShift + potentialOperator v

theorem jacobi_selfAdjoint (v : ℕ →ᵇ ℝ) : IsSelfAdjoint (jacobi v) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u w
  change inner ℂ ((rightShift u + leftShift u) + potentialOperator v u) w =
    inner ℂ u ((rightShift w + leftShift w) + potentialOperator v w)
  simp only [inner_add_left, inner_add_right, leftShift]
  rw [← rightShift.adjoint_inner_right u w, rightShift.adjoint_inner_left w u,
    potentialOperator_inner v u w]
  rw [add_comm (inner ℂ u (rightShift.adjoint w)) (inner ℂ u (rightShift w))]

theorem jacobi_zero_coordinate (v : ℕ →ᵇ ℝ) (u : State) :
    jacobi v u 0 = u 1 + (v 0 : ℂ) * u 0 := by
  simp [jacobi, rightShift_zero_coordinate, leftShift_coordinate]

theorem jacobi_succ_coordinate (v : ℕ →ᵇ ℝ) (u : State) (n : ℕ) :
    jacobi v u (n+1) = u n + u (n+2) + (v (n+1) : ℂ) * u (n+1) := by
  simp [jacobi, rightShift_succ_coordinate, leftShift_coordinate]

theorem rightShift_delta (n : ℕ) : rightShift (delta n) = delta (n+1) :=
  rightShift_single n 1

theorem leftShift_delta_zero : leftShift (delta 0) = 0 := by
  ext n
  simp [leftShift_coordinate, delta, lp.single_apply, Pi.single_apply]

theorem leftShift_delta_succ (n : ℕ) : leftShift (delta (n+1)) = delta n := by
  ext k
  simp [leftShift_coordinate, delta, lp.single_apply, Pi.single_apply]

theorem potentialOperator_delta (v : ℕ →ᵇ ℝ) (n : ℕ) :
    potentialOperator v (delta n) = (v n : ℂ) • delta n := by
  ext k
  change (v k : ℂ) * delta n k = (v n : ℂ) * delta n k
  by_cases hk : k = n
  · subst k; rfl
  · simp [delta, lp.single_apply, Pi.single_apply, hk]

theorem jacobi_delta_zero (v : ℕ →ᵇ ℝ) :
    jacobi v (delta 0) = delta 1 + (v 0 : ℂ) • delta 0 := by
  simp [jacobi, rightShift_delta, leftShift_delta_zero, potentialOperator_delta]

theorem jacobi_delta_succ (v : ℕ →ᵇ ℝ) (n : ℕ) :
    jacobi v (delta (n+1)) = delta (n+2) + delta n + (v (n+1) : ℂ) • delta (n+1) := by
  simp [jacobi, rightShift_delta, leftShift_delta_succ, potentialOperator_delta]

/-- A bounded operator commuting with the Jacobi operator and killing its
first site is zero. This is the unit-off-diagonal cyclicity argument. -/
theorem eq_zero_of_commute_jacobi_kill_first (v : ℕ →ᵇ ℝ)
    (P : State →L[ℂ] State) (hcomm : jacobi v * P = P * jacobi v)
    (hfirst : P (delta 0) = 0) : P = 0 := by
  have hone : P (delta 1) = 0 := by
    have h := congrArg (fun T : State →L[ℂ] State => T (delta 0)) hcomm
    change jacobi v (P (delta 0)) = P (jacobi v (delta 0)) at h
    simpa [hfirst, jacobi_delta_zero, map_add, map_smul] using h.symm
  have hnext (n : ℕ) (hn : P (delta n) = 0) (hn1 : P (delta (n+1)) = 0) :
      P (delta (n+2)) = 0 := by
    have h := congrArg (fun T : State →L[ℂ] State => T (delta (n+1))) hcomm
    change jacobi v (P (delta (n+1))) = P (jacobi v (delta (n+1))) at h
    simpa [hn, hn1, jacobi_delta_succ, map_add, map_smul] using h.symm
  have hpair (n : ℕ) : P (delta n) = 0 ∧ P (delta (n+1)) = 0 := by
    induction n with
    | zero => exact ⟨hfirst, hone⟩
    | succ n ih => exact ⟨ih.2, hnext n ih.1 ih.2⟩
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro n
  apply ContinuousLinearMap.ext
  intro z
  change P (lp.single (E := fun _ : ℕ => ℂ) 2 n z) = 0
  have hz : lp.single (E := fun _ : ℕ => ℂ) 2 n z = z • delta n := by
    simp [delta, ← lp.single_smul]
  rw [hz, map_smul, (hpair n).1, smul_zero]

end ACInstability.Discrete
