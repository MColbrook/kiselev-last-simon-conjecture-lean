module
public import ACInstability.Spectral.ACBoundary
public import ACInstability.Spectral.PolynomialSolutions
public import ACInstability.Transfers.Recurrence
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! A common absolutely continuous measure dominated by both genuine
Dirichlet spectral measures. This uses their AC parts, rather than the infimum
of their full measures, so singular spectral mutual singularity is unnecessary. -/

public noncomputable section
open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction Matrix Matrix.Norms.L2Operator
namespace ACInstability.Spectral

@[expose] def commonACDensity (v : ℕ →ᵇ ℝ) (E : ℝ) : ℝ≥0∞ :=
  min ((discreteMeasure v).rnDeriv volume E)
    ((discreteMeasure (tailPotential v)).rnDeriv volume E)

theorem commonACDensity_measurable (v : ℕ →ᵇ ℝ) : Measurable (commonACDensity v) :=
  (Measure.measurable_rnDeriv _ _).min (Measure.measurable_rnDeriv _ _)

/-- The Last–Simon moment measure, constructed from actual spectral densities. -/
@[expose] def commonACMeasure (v : ℕ →ᵇ ℝ) : Measure ℝ :=
  volume.withDensity (commonACDensity v)

theorem commonACMeasure_le (v : ℕ →ᵇ ℝ) : commonACMeasure v ≤ discreteMeasure v := by
  exact (withDensity_mono (Filter.Eventually.of_forall fun E => min_le_left _ _)).trans
    (Measure.withDensity_rnDeriv_le _ _)

theorem commonACMeasure_le_tail (v : ℕ →ᵇ ℝ) :
    commonACMeasure v ≤ discreteMeasure (tailPotential v) := by
  exact (withDensity_mono (Filter.Eventually.of_forall fun E => min_le_right _ _)).trans
    (Measure.withDensity_rnDeriv_le _ _)

instance commonACMeasure_finite (v : ℕ →ᵇ ℝ) : IsFiniteMeasure (commonACMeasure v) :=
  isFiniteMeasure_of_le (discreteMeasure v) (commonACMeasure_le v)

theorem commonACMeasure_absolutelyContinuous (v : ℕ →ᵇ ℝ) :
    commonACMeasure v ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _

theorem commonACDensity_support (v : ℕ →ᵇ ℝ) :
    {E | commonACDensity v E ≠ 0} =ᵐ[volume] discreteACSupport v := by
  filter_upwards [ae_discreteACSupport_tail v] with E he
  apply propext
  change (commonACDensity v E ≠ 0 ↔ E ∈ discreteACSupport v)
  change (0 < (discreteMeasure v).rnDeriv volume E ↔
    0 < (discreteMeasure (tailPotential v)).rnDeriv volume E) at he
  constructor
  · intro h
    exact (lt_min_iff.mp (pos_iff_ne_zero.mpr h)).1
  · intro h
    exact ne_of_gt (lt_min h (he.mp h))

/-- Precisely the support equivalence needed in the endpoint proof. It holds
for every set, including sets without a measurability premise. -/
theorem commonACMeasure_null_iff (v : ℕ →ᵇ ℝ) (S : Set ℝ) :
    commonACMeasure v S = 0 ↔ volume (S ∩ discreteACSupport v) = 0 := by
  rw [commonACMeasure, withDensity_apply_eq_zero (commonACDensity_measurable v)]
  have heq : {E | commonACDensity v E ≠ 0} ∩ S =ᵐ[volume] S ∩ discreteACSupport v := by
    filter_upwards [commonACDensity_support v] with E he
    apply propext
    change ((commonACDensity v E ≠ 0) ∧ E ∈ S ↔ E ∈ S ∧ E ∈ discreteACSupport v)
    rw [he]
    exact and_comm
  rw [measure_congr heq]

theorem commonACMeasure_mass_le_one (v : ℕ →ᵇ ℝ) :
    (commonACMeasure v).real univ ≤ 1 := by
  change ((commonACMeasure v) univ).toReal ≤ 1
  have h := Measure.le_iff'.mp (commonACMeasure_le v) univ
  simpa only [measure_univ, ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) h

theorem commonACMeasure_dirichlet_integrable (v : ℕ →ᵇ ℝ) (n : ℕ) :
    Integrable (fun E : ℝ => (dirichletSymbol v n E)^2) (commonACMeasure v) :=
  (dirichletSymbol_square_integrable v n).mono_measure (commonACMeasure_le v)

theorem commonACMeasure_tail_integrable (v : ℕ →ᵇ ℝ) (n : ℕ) :
    Integrable (fun E : ℝ => (dirichletSymbol (tailPotential v) n E)^2) (commonACMeasure v) :=
  (dirichletSymbol_square_integrable (tailPotential v) n).mono_measure (commonACMeasure_le_tail v)

theorem commonACMeasure_dirichlet_moment (v : ℕ →ᵇ ℝ) (n : ℕ) :
    ∫ E : ℝ, (dirichletSymbol v n E)^2 ∂commonACMeasure v ≤ 1 := by
  rw [← dirichletSymbol_squared_moment v n]
  exact integral_mono_measure (commonACMeasure_le v)
    (Filter.Eventually.of_forall fun E => sq_nonneg _) (dirichletSymbol_square_integrable v n)

theorem commonACMeasure_tail_moment (v : ℕ →ᵇ ℝ) (n : ℕ) :
    ∫ E : ℝ, (dirichletSymbol (tailPotential v) n E)^2 ∂commonACMeasure v ≤ 1 := by
  rw [← dirichletSymbol_squared_moment (tailPotential v) n]
  exact integral_mono_measure (commonACMeasure_le_tail v)
    (Filter.Eventually.of_forall fun E => sq_nonneg _)
    (dirichletSymbol_square_integrable (tailPotential v) n)

end ACInstability.Spectral
