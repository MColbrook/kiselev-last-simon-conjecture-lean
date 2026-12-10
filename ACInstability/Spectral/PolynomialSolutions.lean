module
public import ACInstability.Spectral.ScalarMeasure
public import Mathlib.Tactic.Abel

/-! Ordinary orthogonal-polynomial solutions for the concrete half-line Jacobi
operator, expressed as real continuous symbols to use the checked functional
calculus directly. These are genuine spectral-measure moment identities. -/

public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal BoundedContinuousFunction
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
namespace ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

@[expose] def realCoordinate (A : H →L[ℂ] H) : C(spectrum ℂ A, ℝ) :=
  ⟨fun w => (w : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩

@[expose] def realSymbol (A : H →L[ℂ] H) (f : C(ℝ, ℝ)) : C(spectrum ℂ A, ℂ) :=
  TauCeti.BorelCalculus.ofRealLM (f.comp (realCoordinate A))

@[expose] def realCalculus (hA : IsSelfAdjoint A) (f : C(ℝ, ℝ)) : H →L[ℂ] H :=
  cfcHom hA.isStarNormal (realSymbol A f)

theorem realSymbol_sub (f g : C(ℝ, ℝ)) :
    realSymbol A (f-g) = realSymbol A f - realSymbol A g := by
  ext w
  simp [realSymbol, TauCeti.BorelCalculus.ofRealLM_apply]

theorem realSymbol_mul (f g : C(ℝ, ℝ)) :
    realSymbol A (f*g) = realSymbol A f * realSymbol A g := by
  ext w
  simp [realSymbol, TauCeti.BorelCalculus.ofRealLM_apply]

theorem realCalculus_sub (hA : IsSelfAdjoint A) (f g : C(ℝ, ℝ)) :
    realCalculus hA (f-g) = realCalculus hA f - realCalculus hA g := by
  simp only [realCalculus, realSymbol_sub, map_sub]

theorem realCalculus_mul (hA : IsSelfAdjoint A) (f g : C(ℝ, ℝ)) :
    realCalculus hA (f*g) = realCalculus hA f * realCalculus hA g := by
  simp only [realCalculus, realSymbol_mul, map_mul]

theorem realCalculus_one (hA : IsSelfAdjoint A) : realCalculus hA 1 = 1 := by
  have h : realSymbol A (1 : C(ℝ, ℝ)) = 1 := by ext w; simp [realSymbol]
  simp only [realCalculus, h, map_one]

theorem realCalculus_id (hA : IsSelfAdjoint A) :
    realCalculus hA (ContinuousMap.id ℝ) = A := by
  have h : realSymbol A (ContinuousMap.id ℝ) =
      (ContinuousMap.id ℂ).restrict (spectrum ℂ A) := by
    ext w
    exact (hA.mem_spectrum_eq_re w.property).symm
  simp only [realCalculus, h, cfcHom_id]

theorem realCalculus_const (hA : IsSelfAdjoint A) (r : ℝ) :
    realCalculus hA (ContinuousMap.const ℝ r) = (r : ℂ) • (1 : H →L[ℂ] H) := by
  have h : realSymbol A (ContinuousMap.const ℝ r) =
      (r : ℂ) • (1 : C(spectrum ℂ A, ℂ)) := by ext w; simp [realSymbol]
  simp only [realCalculus, h, map_smul, map_one]

theorem vectorMeasure_integral_real (hA : IsSelfAdjoint A) (u : H) (f : C(ℝ, ℝ)) :
    ∫ t : ℝ, f t ∂vectorMeasure hA u = (inner ℂ u (realCalculus hA f u)).re := by
  rw [vectorMeasure_eq_map]
  rw [MeasureTheory.integral_map TauCeti.BorelCalculus.measurable_reCoord.aemeasurable
    f.continuous.aestronglyMeasurable]
  exact TauCeti.BorelCalculus.integral_diagMeasure_ofReal hA.isStarNormal u
    (f.comp (realCoordinate A))

theorem vectorMeasure_integrable_real (hA : IsSelfAdjoint A) (u : H) (f : C(ℝ, ℝ)) :
    Integrable f (vectorMeasure hA u) := by
  rw [vectorMeasure_eq_map]
  apply (integrable_map_measure f.continuous.aestronglyMeasurable
    TauCeti.BorelCalculus.measurable_reCoord.aemeasurable).mpr
  exact TauCeti.BorelCalculus.integrable_of_continuous hA.isStarNormal u
    (f.comp (realCoordinate A))

theorem vectorMeasure_integral_square (hA : IsSelfAdjoint A) (u : H) (f : C(ℝ, ℝ)) :
    ∫ t : ℝ, (f t)^2 ∂vectorMeasure hA u = ‖realCalculus hA f u‖^2 := by
  have hs : (realCalculus hA f).adjoint = realCalculus hA f :=
    TauCeti.BorelCalculus.isSelfAdjoint_cfcHom_ofReal hA.isStarNormal
      (f.comp (realCoordinate A))
  have hi := (realCalculus hA f).adjoint_inner_right u (realCalculus hA f u)
  have hnorm : inner ℂ (realCalculus hA f u) (realCalculus hA f u) =
      ((‖realCalculus hA f u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hs, hnorm] at hi
  calc
    ∫ t : ℝ, (f t)^2 ∂vectorMeasure hA u =
        ∫ t : ℝ, (f*f) t ∂vectorMeasure hA u := by simp [pow_two]
    _ = (inner ℂ u (realCalculus hA (f*f) u)).re := vectorMeasure_integral_real hA u (f*f)
    _ = ‖realCalculus hA f u‖^2 := by
      rw [realCalculus_mul]
      simpa only [ContinuousLinearMap.mul_apply, Complex.ofReal_re]
        using congrArg Complex.re hi

/-- Dirichlet polynomial solution, with `p₀=1`, `p₁=E-v₀` and
`p_(n+2)=(E-v_(n+1))p_(n+1)-p_n`. -/
@[expose] def dirichletSymbol (v : ℕ →ᵇ ℝ) : ℕ → C(ℝ, ℝ)
  | 0 => 1
  | 1 => ContinuousMap.id ℝ - ContinuousMap.const ℝ (v 0)
  | n+2 => (ContinuousMap.id ℝ - ContinuousMap.const ℝ (v (n+1))) *
      dirichletSymbol v (n+1) - dirichletSymbol v n

/-- Applying the Dirichlet solution polynomial to the first delta vector
produces the corresponding lattice delta vector. -/
theorem dirichletSymbol_action (v : ℕ →ᵇ ℝ) (n : ℕ) :
    realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v n)
      (Discrete.delta 0) = Discrete.delta n := by
  have hzero : realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v 0)
      (Discrete.delta 0) = Discrete.delta 0 := by
    rw [dirichletSymbol, realCalculus_one]
    rfl
  have hone : realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v 1)
      (Discrete.delta 0) = Discrete.delta 1 := by
    rw [dirichletSymbol, realCalculus_sub, realCalculus_id, realCalculus_const]
    change Discrete.jacobi v (Discrete.delta 0) -
      (v 0 : ℂ) • Discrete.delta 0 = Discrete.delta 1
    rw [Discrete.jacobi_delta_zero, add_sub_cancel_right]
  have hstep (k : ℕ)
      (hk : realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v k)
        (Discrete.delta 0) = Discrete.delta k)
      (hk1 : realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v (k+1))
        (Discrete.delta 0) = Discrete.delta (k+1)) :
      realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v (k+2))
        (Discrete.delta 0) = Discrete.delta (k+2) := by
    rw [dirichletSymbol, realCalculus_sub, realCalculus_mul, realCalculus_sub,
      realCalculus_id, realCalculus_const]
    change Discrete.jacobi v
        (realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v (k+1)) (Discrete.delta 0)) -
      (v (k+1) : ℂ) •
        (realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v (k+1)) (Discrete.delta 0)) -
      realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v k) (Discrete.delta 0) =
        Discrete.delta (k+2)
    rw [hk, hk1, Discrete.jacobi_delta_succ]
    abel
  have hp (k : ℕ) :
      realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v k) (Discrete.delta 0) =
        Discrete.delta k ∧
      realCalculus (Discrete.jacobi_selfAdjoint v) (dirichletSymbol v (k+1)) (Discrete.delta 0) =
        Discrete.delta (k+1) := by
    induction k with
    | zero => exact ⟨hzero, hone⟩
    | succ k ih => exact ⟨ih.2, hstep k ih.1 ih.2⟩
  exact (hp n).1

/-- The exact unit squared moment of every Dirichlet polynomial solution,
the discrete input (2.6D) in Last–Simon. -/
theorem dirichletSymbol_squared_moment (v : ℕ →ᵇ ℝ) (n : ℕ) :
    ∫ E : ℝ, (dirichletSymbol v n E)^2 ∂discreteMeasure v = 1 := by
  rw [discreteMeasure, vectorMeasure_integral_square, dirichletSymbol_action]
  simp [Discrete.delta, lp.norm_single]

theorem dirichletSymbol_square_integrable (v : ℕ →ᵇ ℝ) (n : ℕ) :
    Integrable (fun E : ℝ => (dirichletSymbol v n E)^2) (discreteMeasure v) := by
  exact vectorMeasure_integrable_real (Discrete.jacobi_selfAdjoint v) (Discrete.delta 0)
    ((dirichletSymbol v n)^2)

end ACInstability.Spectral
