module
public import ACInstability.SubmissionDefinitions
public import ACInstability
public import ACInstability.Submission.Results
public import ACInstability.Submission.ContinuumForms
public import ACInstability.Submission.EssentialResults
public import ACInstability.Submission.GeneralCriteria
public import ACInstability.Submission.DiscreteCriteria
public import ACInstability.Submission.DiscreteFloquet
public import ACInstability.Submission.ContinuumFloquet
public import ACInstability.Submission.RemainingFormulas
public import ACInstability.Submission.GapGeometry

/-! Proofs of the full main theorem and fixed-background small-norm
refinement, together with the selected supporting statements. The independent
Challenge contains their explicit ordinary operator and spectral interfaces.
This module does not import Challenge. -/

public noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace ACInstability.Verified

/-- The integer identity used to compare the last step of a block with the next. -/
theorem period_succ (j : ℕ) : period (j + 1) = 2 * stepCount j * period j := by
  exact ACInstability.period_succ j

/-- Equation `eq:amplitude`; cancellation is justified by positive lengths. -/
theorem stepCount_mul_stepDrop (j : ℕ) :
    (stepCount j : ℝ) * stepDrop j = height j := by
  exact ACInstability.stepCount_mul_stepDrop j

/-- An exact expression for the final value on a block. -/
theorem stepDrop_eq_next_period (j : ℕ) :
    stepDrop j = 2 * (j : ℝ) / (period (j + 1) : ℝ) := by
  exact ACInstability.stepDrop_eq_next_period j

/-- The cross-block monotonicity inequality; it already holds for `j ≥ 1`. -/
theorem next_height_le_stepDrop (j : ℕ) (hj : 1 ≤ j) :
    height (j + 1) ≤ stepDrop j := by
  exact ACInstability.next_height_le_stepDrop j hj

/-- For physical step indices `0 ≤ s < m_j` the step lies between zero and
`h_j`. The natural subtraction extends this statement by zero for `s ≥ m_j`. -/
theorem step_value_bounds (j s : ℕ) :
    0 ≤ ((stepCount j - s : ℕ) : ℝ) * stepDrop j ∧
      ((stepCount j - s : ℕ) : ℝ) * stepDrop j ≤ height j := by
  exact ACInstability.step_value_bounds j s

/-- One step length times its decrement is precisely the block index. -/
theorem stepLength_mul_stepDrop (j : ℕ) :
    (stepLength j : ℝ) * stepDrop j = j := by
  exact ACInstability.stepLength_mul_stepDrop j

/-- The exact parameter product giving hyperbolic growth in the paper. -/
theorem stepCount_mul_barrierHeight (j : ℕ) :
    (stepCount j : ℝ) * barrierHeight j = (2 : ℝ) ^ j := by
  exact ACInstability.stepCount_mul_barrierHeight j

/-- The parameter identity `m_j² λ_j² = 4^j` corresponding to the paper's
background squared cost. The identity alone does not calculate an integral. -/
theorem background_squared_block_cost (j : ℕ) :
    (stepCount j : ℝ) ^ 2 * barrierHeight j ^ 2 = (4 : ℝ) ^ j := by
  exact ACInstability.background_squared_block_cost j

/-- The finite weighted sum corresponding to all constant perturbation steps
in one block, enumerated from the smallest to the largest height. The actual
identification with a potential's integral or lattice sum is separate. -/
theorem perturbation_block_mass (j : ℕ) :
    (stepLength j : ℝ) *
        (∑ s ∈ Finset.range (stepCount j), ((s : ℝ) + 1) * stepDrop j) =
      (j : ℝ) * stepCount j * (stepCount j + 1) / 2 := by
  exact ACInstability.perturbation_block_mass j

/-- The first-block perturbation height is the exact rational `3/512`. -/
theorem height_three : height 3 = 3 / 512 := by
  exact ACInstability.height_three

/-- Supporting statement; source context is recorded in CLAIMS.md. -/
theorem lpCost_nonneg (p : ℝ) (j : ℕ) : 0 ≤ lpCost p j := by
  exact ACInstability.lpCost_nonneg p j

/-- The algebraic equality of the two right-hand expressions in `eq:lp-cost`.
It is valid for every real exponent, independently of series convergence. -/
theorem blockBudget_eq_lpCost (p : ℝ) (j : ℕ) : blockBudget p j = lpCost p j := by
  exact ACInstability.blockBudget_eq_lpCost p j

/-- A finite block's weighted real-power sum is bounded by `eq:lp-cost`.
This is the sum over physical step heights `(m_j-s)d_j`; identifying it with
an actual continuum integral or lattice potential requires a separate proof. -/
theorem finite_step_cost_le_budget (p : ℝ) (hp : 0 ≤ p) (j : ℕ) :
    (stepLength j : ℝ) *
        (∑ s ∈ Finset.range (stepCount j),
          (((stepCount j - s : ℕ) : ℝ) * stepDrop j) ^ p) ≤ lpCost p j := by
  exact ACInstability.finite_step_cost_le_budget p hp j

/-- The exact Gaussian upper-budget series in the paper converges for every
real `p > 1`. This parameter-budget series bounds the actual potential
integrals through the PotentialsLp lemmas. Its tail is compared with
Mathlib's checked exponential series `Real.summable_exp_neg_nat`. -/
theorem lpCost_summable (p : ℝ) (hp : 1 < p) : Summable (lpCost p) := by
  exact ACInstability.lpCost_summable p hp

/-- The finite real-power step costs themselves are summable for every real
`p > 1`, by the exact parameter budget and a nonnegative comparison. -/
theorem finite_step_cost_summable (p : ℝ) (hp : 1 < p) :
    Summable (fun j : ℕ => (stepLength j : ℝ) *
      (∑ s ∈ Finset.range (stepCount j),
        (((stepCount j - s : ℕ) : ℝ) * stepDrop j) ^ p)) := by
  exact ACInstability.finite_step_cost_summable p hp

/-- The barrier heights tend to zero. -/
theorem barrierHeight_tendsto_zero :
    Filter.Tendsto barrierHeight Filter.atTop (nhds 0) := by
  exact ACInstability.barrierHeight_tendsto_zero

/-- The maximal perturbation block heights `j/2^(j²)` tend to zero. -/
theorem height_tendsto_zero :
    Filter.Tendsto height Filter.atTop (nhds 0) := by
  exact ACInstability.height_tendsto_zero

/-- The phase step, divided by the barrier height, tends to zero:
`(j/4^j)/λ_j = j/2^j → 0`. -/
theorem phase_step_relative_tendsto_zero :
    Filter.Tendsto (fun j : ℕ => ((j : ℝ) / (stepCount j : ℝ)) / barrierHeight j)
      Filter.atTop (nhds 0) := by
  exact ACInstability.phase_step_relative_tendsto_zero

/-- Mathlib's Pythagorean identity proves the rotation determinant exactly. -/
theorem rotation_det (t : ℝ) : (rotation t).det = 1 := by
  exact ACInstability.rotation_det t

/-- Supporting statement; source context is recorded in CLAIMS.md. -/
theorem discreteFree_det (E : ℝ) : (discreteFree E).det = 1 := by
  exact ACInstability.discreteFree_det E

/-- Supporting statement; source context is recorded in CLAIMS.md. -/
theorem discreteBasis_det (k : ℝ) : (discreteBasis k).det = Real.sin k := by
  exact ACInstability.discreteBasis_det k

/-- Free discrete conjugacy, without hiding an inverse/nonzero determinant. -/
theorem discrete_free_conjugacy (k : ℝ) :
    discreteFree (2 * Real.cos k) * discreteBasis k =
      discreteBasis k * rotation k := by
  exact ACInstability.discrete_free_conjugacy k

/-- The barrier shear identity underlying the discrete normalisation formula. -/
theorem discrete_barrier_conjugacy (k l : ℝ) (hk : Real.sin k ≠ 0) :
    discreteFree (2 * Real.cos k - l) * discreteBasis k =
      discreteBasis k * shear (l / Real.sin k) * rotation k := by
  exact ACInstability.discrete_barrier_conjugacy k l hk

/-- Exact half-trace of the normalised discrete period. -/
theorem shear_rotation_half_trace (a t : ℝ) :
    (Matrix.trace (shear a * rotation t)) / 2 =
      Real.cos t - (a/2) * Real.sin t := by
  exact ACInstability.shear_rotation_half_trace a t

/-- The determinant of the explicit continuum solution matrix. -/
theorem continuumFree_det (k t : ℝ) (hk : k ≠ 0) : (continuumFree k t).det = 1 := by
  exact ACInstability.continuumFree_det k t hk

/-- Free continuum conjugacy with the paper's negative second basis vector. -/
theorem continuum_free_conjugacy (k t : ℝ) (hk : k ≠ 0) :
    continuumFree k t * continuumBasis k = continuumBasis k * rotation (k*t) := by
  exact ACInstability.continuum_free_conjugacy k t hk

/-- Half-trace in Section 3.2 for nonzero free and barrier wavenumbers. -/
theorem continuum_period_half_trace (k h t : ℝ) (hk : k ≠ 0) (hh : h ≠ 0) :
    Matrix.trace (continuumFree h 1 * continuumFree k t) / 2 =
      Real.cos (k*t) * Real.cos h -
        ((k/h + h/k)/2) * Real.sin (k*t) * Real.sin h := by
  exact ACInstability.continuum_period_half_trace k h t hk hh

/-- Algebraic covariance of the invariant quadratic form for any real 2×2 matrix. -/
theorem invariantForm_covariant (a b c d : ℝ) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        invariantForm a b c d * !![a,b;c,d] =
      (a*d-b*c) • invariantForm a b c d := by
  exact ACInstability.invariantForm_covariant a b c d

/-- Exact invariant-form identity; with determinant one the form is preserved. -/
theorem invariantForm_preserved (a b c d : ℝ) (hdet : a*d-b*c=1) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        invariantForm a b c d * !![a,b;c,d] = invariantForm a b c d := by
  exact ACInstability.invariantForm_preserved a b c d hdet

/-- The metric formula gives `sin θ I` on a rotation, before division. -/
theorem invariantForm_rotation (t : ℝ) :
    invariantForm (Real.cos t) (-Real.sin t) (Real.sin t) (Real.cos t) =
      Real.sin t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ACInstability.invariantForm_rotation t

/-- Rational algebra plus Pythagoras yields the continuum amplitude identity.
`h²=k²-l` corresponds to `h=κ`, `k²=E`, `l=λ` in the paper. -/
theorem continuum_amplitude_identity (k h l : ℝ) (hk : k ≠ 0) (hh : h ≠ 0)
    (henergy : h^2 = k^2-l) :
    (Real.cos h)^2 + (((k/h+h/k)/2)^2) * (Real.sin h)^2 =
      1 + l^2 * (Real.sin h)^2 / (4*k^2*h^2) := by
  exact ACInstability.continuum_amplitude_identity k h l hk hh henergy

/-- Exact conjugacy across any number of free discrete sites. -/
theorem discrete_free_power_conjugacy (k : ℝ) (n : ℕ) :
    discreteFree (2*Real.cos k)^n * discreteBasis k =
      discreteBasis k * rotation ((n:ℝ)*k) := by
  exact ACInstability.discrete_free_power_conjugacy k n

/-- Full discrete period normalisation, with `q=n+1` sites and the barrier last.
The nonsingular change of coordinates is written without an inverse so its
nonzero-sine hypothesis and multiplication order are visible. -/
theorem discrete_period_conjugacy (k l : ℝ) (n : ℕ) (hk : Real.sin k ≠ 0) :
    (discreteFree (2*Real.cos k-l) * discreteFree (2*Real.cos k)^n) * discreteBasis k =
      (discreteBasis k * shear (l/Real.sin k)) * rotation (((n:ℝ)+1)*k) := by
  exact ACInstability.discrete_period_conjugacy k l n hk

/-- Every discrete period has determinant one, including a nonzero barrier. -/
theorem discrete_period_det (E l : ℝ) (n : ℕ) :
    (discreteFree (E-l) * discreteFree E^n).det = 1 := by
  exact ACInstability.discrete_period_det E l n

/-- The lower bound on `cos² δ` used in the gap argument. -/
theorem cos_sq_lower (d : ℝ) : 1-d^2 ≤ (Real.cos d)^2 := by
  exact ACInstability.cos_sq_lower d

/-- An explicit choice of the small-gap constants: if `x=A λ²≤1` and
`δ²≤x/4`, the squared discriminant exceeds `1+x/2`. -/
theorem gap_margin (x d D : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ 1)
    (hd : d^2 ≤ x/4) (hD : (1+x)*(1-d^2) ≤ D^2) :
    1+x/2 ≤ D^2 := by
  exact ACInstability.gap_margin x d D hx hsmall hd hD

/-- The elementary comparison converting the metric bound to `1+O(η)`.
The range is explicit rather than an unspecified smallness assumption. -/
theorem sqrt_metric_ratio_bound (e : ℝ) (he : 0 ≤ e) (hsmall : e ≤ 1/2) :
    Real.sqrt ((1+e)/(1-e)) ≤ 1+2*e := by
  exact ACInstability.sqrt_metric_ratio_bound e he hsmall

/-- A large relative transfer on an adjacent pair forces a large endpoint sum.
Here `a l` represents the Euclidean norm of a transfer at endpoint `l`.
This purely arithmetic statement does not assert spectral consequences. -/
theorem endpoint_sum_bound (m : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (growth : ∃ s, s < m ∧ M ≤ a s * a (s + 1)) :
    2 * M ≤ ∑ l ∈ Finset.range (m + 1), (a l) ^ 2 := by
  exact ACInstability.endpoint_sum_bound m a M growth

/-- The integrated endpoint estimate, with the uniform moment bound explicit.
This is the measure-theoretic core of Proposition 2.3, conditional on a
spectral-measure input that must be independently established. -/
theorem integrated_endpoint_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℕ) (f : ℕ → α → ℝ) (M C : ℝ)
    (hint : ∀ l ∈ Finset.range (m + 1), Integrable (fun e => (f l e) ^ 2) μ)
    (moment : ∀ l ∈ Finset.range (m + 1), ∫ e, (f l e) ^ 2 ∂μ ≤ C)
    (growth : ∀ e, ∃ s, s < m ∧ M ≤ f s e * f (s + 1) e) :
    2 * M * μ.real Set.univ ≤ (m + 1 : ℝ) * C := by
  exact ACInstability.integrated_endpoint_bound μ m f M C hint moment growth

/-- The final limiting step of the endpoint argument. -/
theorem zero_of_endpoint_estimates (mass C : ℝ) (hmass : 0 ≤ mass)
    (m : ℕ → ℕ) (M : ℕ → ℝ)
    (estimate : ∀ j, 2 * M j * mass ≤ ((m j : ℝ) + 1) * C)
    (growth : Tendsto (fun j => M j / ((m j : ℝ) + 1)) atTop atTop) :
    mass = 0 := by
  exact ACInstability.zero_of_endpoint_estimates mass C hmass m M estimate growth

/-- A finite measure with uniformly bounded squared endpoint moments vanishes
when, at each energy and stage, one adjacent endpoint product is at least
`M j`, and `M j / (m j + 1)` tends to infinity. This is the complete abstract
measure argument used in Proposition 2.3. It does not construct a spectral
measure, identify an absolutely continuous support, or prove the transfer
matrix inverse-norm identity needed to apply its product hypothesis. -/
theorem measure_zero_of_endpoint_growth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℕ → ℕ)
    (f : ℕ → ℕ → α → ℝ) (M : ℕ → ℝ) (C : ℝ)
    (hint : ∀ j l, l ∈ Finset.range (m j + 1) →
      Integrable (fun e => (f j l e) ^ 2) μ)
    (moment : ∀ j l, l ∈ Finset.range (m j + 1) →
      ∫ e, (f j l e) ^ 2 ∂μ ≤ C)
    (relative_growth : ∀ j e, ∃ s, s < m j ∧
      M j ≤ f j s e * f j (s + 1) e)
    (growth : Tendsto (fun j => M j / ((m j : ℝ) + 1)) atTop atTop) :
    μ = 0 := by
  exact ACInstability.measure_zero_of_endpoint_growth μ m f M C hint moment relative_growth growth

/-- Theorem 1.1 and Remark 4.1 for one common pair of actual potentials in
both models, including all fixed boundaries and all capped perturbations. -/
theorem paper_main_and_small_norm_refinement :
    ∃ (v w : ℕ → ℝ) (V W : ℝ → ℝ),
      Palomar.AnalyticWitness v w V W ∧
      Palomar.SpectralWitness v w V W ∧
      Palomar.FormComparison V W ∧
      Palomar.CappedWitness w W := by
  refine ⟨backgroundSite,perturbationSite,continuumBackground,continuumPerturbation,
    Palomar.analytic_actual,Submission.spectral_actual,?_,Palomar.capped_actual⟩
  exact Submission.formComparison boundedContinuumBackground boundedContinuumPerturbation
    (fun x _ => continuumBackground_nonneg x) (fun x _ => continuumPerturbation_nonneg x)

/-- The same full counterexample and caps, together with the actual essential
spectra and isolated finite-multiplicity interpretation outside their bands. -/
theorem paper_main_refinement_and_essential_spectra :
    ∃ (v w : ℕ → ℝ) (V W : ℝ → ℝ),
      Palomar.AnalyticWitness v w V W ∧
      Palomar.SpectralWitness v w V W ∧
      Palomar.FormComparison V W ∧
      Palomar.CappedWitness w W ∧
      Palomar.EssentialWitness v w V W ∧
      Palomar.DiscreteSpectrumWitness v w V W := by
  refine ⟨backgroundSite,perturbationSite,continuumBackground,continuumPerturbation,
    Palomar.analytic_actual,Submission.spectral_actual,?_,Palomar.capped_actual,
    Submission.essential_sets_actual,Submission.discrete_spectrum_actual⟩
  exact Submission.formComparison boundedContinuumBackground boundedContinuumPerturbation
    (fun x _ => continuumBackground_nonneg x) (fun x _ => continuumPerturbation_nonneg x)

theorem general_continuum_spectral_criteria :
    ∀ V : ℝ → ℝ, Palomar.BoundedHalfLinePotential V →
      Palomar.GeneralContinuumCriteria V := by
  intro V hV
  exact Submission.general_continuum_criteria_of_bounded V hV

theorem general_discrete_spectral_criteria :
    ∀ v : ℕ → ℝ, Palomar.BoundedLatticePotential v →
      Palomar.GeneralDiscreteCriteria v := by
  intro v hv
  exact Submission.general_discrete_criteria_of_bounded v hv

theorem periodic_discrete_floquet : ∀ (l : ℝ) (q : ℕ), 0<l → 2≤q →
    Palomar.FloquetSpectrum (Palomar.wholeJacobiGraph (Palomar.periodicWholeSite l q))
      (fun E => Palomar.halfTrace (Palomar.discreteMonodromy l q E)) := by
  exact Submission.periodic_discrete_floquet_actual

theorem periodic_continuum_floquet : ∀ (l : ℝ) (q : ℕ), 0<l → 2≤q →
    Palomar.FloquetSpectrum (Palomar.wholeSchrodingerGraph (Palomar.periodicWholePotential l q))
      (fun E => Palomar.halfTrace (Palomar.continuumMonodromy l q E)) := by
  intro l q _hl hq
  exact Submission.periodic_continuum_floquet_certificate l q hq

theorem periodic_cell_complex_phase_regularities : Palomar.PhaseSourceFacts := by
  exact Palomar.phase_source_facts

theorem arcsine_full_period_and_counting : Palomar.ExactArcsineSourceFacts := by
  exact Palomar.arcsine_source_facts

theorem sl2_hyperbolic_spectral_formula : Palomar.HyperbolicSourceFacts := by
  exact Palomar.hyperbolic_source_facts

theorem source_product_and_spatial_means : Palomar.ElementarySourceFacts := by
  exact Palomar.elementary_source_facts

theorem uniform_periodic_gap_geometry :
    Palomar.UniformGapGeometry Palomar.discreteMonodromy Palomar.discreteGeometryPhase
      (Set.Ioo (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    Palomar.UniformGapGeometry Palomar.continuumMonodromy Palomar.continuumGeometryPhase
      {E : ℝ | 0<E ∧ Real.sin (Real.sqrt E)≠0} := by
  exact Submission.uniform_periodic_gap_geometry_certificate

end ACInstability.Verified
