module
public import ACInstability.Spectral.IntervalMomentMeasure
public import ACInstability.Spectral.GeneralEndpointMeasure
public import ACInstability.Spectral.MeasurableTransferMoment
public import ACInstability.Continuum.GeneralTransferRegularity

/-! Full continuum Lemma2.2 and Proposition2.3 for every bounded measurable
real potential and every compact energy interval. The actual fundamental
integral matrix is `GeneralTransfer.transfer`; no unit-cell, periodic,
continuity or assumed spectral-moment hypothesis occurs in the conclusions.
The interval is allowed to be empty, including `a>b`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
namespace ACInstability.Spectral
open ACInstability.Continuum

theorem general_interval_transfer_integrable (V : BoundedRealPotential)
    (a b x : ℝ) (hx : 0≤x) :
    Integrable (fun E => ‖GeneralTransfer.transfer V E x‖^2)
      (intervalCommonMeasure V a b) :=
  (interval_moment_restriction (commonWeylMeasure V) a b
    (continuumMomentBound V (intervalRadius a b))
    (fun E => ‖GeneralTransfer.transfer V E x‖^2)
    (general_commonWeylMeasure_transfer_integrable V (intervalRadius a b) x hx)
    (fun E => sq_nonneg _)
    (general_commonWeylMeasure_transfer_moment V (intervalRadius a b)
      (intervalRadius_nonneg a b) x hx)).1

theorem general_interval_transfer_moment (V : BoundedRealPotential)
    (a b x : ℝ) (hx : 0≤x) :
    (∫ E,‖GeneralTransfer.transfer V E x‖^2 ∂intervalCommonMeasure V a b)≤
      continuumMomentBound V (intervalRadius a b) :=
  (interval_moment_restriction (commonWeylMeasure V) a b
    (continuumMomentBound V (intervalRadius a b))
    (fun E => ‖GeneralTransfer.transfer V E x‖^2)
    (general_commonWeylMeasure_transfer_integrable V (intervalRadius a b) x hx)
    (fun E => sq_nonneg _)
    (general_commonWeylMeasure_transfer_moment V (intervalRadius a b)
      (intervalRadius_nonneg a b) x hx)).2

/-- Full Lemma2.2, with a genuine finite measure, globally integrable real
nonnegative density, exact a.e. support for every fixed boundary, and one
finite uniform constant for all nonnegative real spatial endpoints. -/
theorem lemma_2_2_continuum (V : BoundedRealPotential) (a b : ℝ) :
    ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
      IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧ (∀ E,0≤h E) ∧
      ν=volume.withDensity (fun E => ENNReal.ofReal (h E)) ∧
      (∀ E,E∉Icc a b → h E=0) ∧
      (∀ boundary : LeftBoundary,∀ᵐ E : ℝ ∂volume,
        0<h E ↔ E∈Icc a b ∧ E∈schrodingerACSupport boundary V) ∧
      0<C ∧ ∀ x : ℝ,0≤x →
        Integrable (fun E => ‖GeneralTransfer.transfer V E x‖^2) ν ∧
          (∫ E,‖GeneralTransfer.transfer V E x‖^2 ∂ν)≤C := by
  refine ⟨intervalCommonMeasure V a b,intervalRealDensity V a b,
    continuumMomentBound V (intervalRadius a b),inferInstance,
    intervalRealDensity_measurable V a b,intervalRealDensity_integrable V a b,
    intervalRealDensity_nonneg V a b,intervalCommonMeasure_eq_realDensity V a b,
    (fun E hE => intervalRealDensity_eq_zero_of_not_mem V a b E hE),
    intervalRealDensity_pos_iff_acSupport V a b,
    continuumMomentBound_pos V (intervalRadius a b),?_⟩
  intro x hx
  exact ⟨general_interval_transfer_integrable V a b x hx,
    general_interval_transfer_moment V a b x hx⟩

theorem general_continuum_ACSupport_null_of_eventual_endpoint_growth
    (V : BoundedRealPotential) (a b : ℝ)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (nonnegative : ∀ j l : ℕ,l≤m j → 0≤x j l)
    (relativeGrowth : ∀ᶠ j in atTop,∀ E∈Icc a b,∃ s,s<m j ∧
      M j≤‖GeneralTransfer.transfer V E (x j (s+1))*
        (GeneralTransfer.transfer V E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j : ℝ)+1)) atTop atTop)
    (boundary : LeftBoundary) : volume (Icc a b∩schrodingerACSupport boundary V)=0 := by
  have hi (x : ℝ) (hx : 0≤x) :
      IntegrableOn (fun E => ‖GeneralTransfer.transfer V E x‖^2)
        (Icc a b) (commonWeylMeasure V) := general_interval_transfer_integrable V a b x hx
  have hm (x : ℝ) (hx : 0≤x) :
      (∫ E in Icc a b,‖GeneralTransfer.transfer V E x‖^2 ∂commonWeylMeasure V)≤
        continuumMomentBound V (intervalRadius a b) := general_interval_transfer_moment V a b x hx
  have hinv (E x : ℝ) (hx : 0≤x) :
      ‖(GeneralTransfer.transfer V E x)⁻¹‖=‖GeneralTransfer.transfer V E x‖ :=
    Transfer.norm_inverse_of_det_one _ (GeneralTransfer.transfer_det V E x hx)
  have hzero := measure_null_of_eventual_real_endpoint_growth
    (fun E x => GeneralTransfer.transfer V E x) (commonWeylMeasure V) (Icc a b)
    measurableSet_Icc (continuumMomentBound V (intervalRadius a b)) hi hm hinv
    m M x nonnegative relativeGrowth growth
  have hmass : intervalCommonMeasure V a b univ=0 := by
    simpa only [intervalCommonMeasure,Measure.restrict_apply_univ] using hzero
  exact (intervalCommonMeasure_univ_null_iff V a b boundary).mp hmass

/-- The source Proposition2.3 hypotheses exactly, with real nonnegative
ordered endpoints and positive M. The stronger criterion above only needs
nonnegativity and eventual relative growth, so order and positivity impose
no extra restriction on that proof. -/
theorem proposition_2_3_continuum
    (V : BoundedRealPotential) (a b : ℝ)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (nonnegative : ∀ j l : ℕ,l≤m j → 0≤x j l)
    (_ordered : ∀ j,StrictMonoOn (x j) (Iic (m j))) (_positive : ∀ j,0<M j)
    (relativeGrowth : ∀ j,∀ E∈Icc a b,∃ s,s<m j ∧
      M j≤‖GeneralTransfer.transfer V E (x j (s+1))*
        (GeneralTransfer.transfer V E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j : ℝ)+1)) atTop atTop)
    (boundary : LeftBoundary) : volume (Icc a b∩schrodingerACSupport boundary V)=0 :=
  general_continuum_ACSupport_null_of_eventual_endpoint_growth V a b m M x nonnegative
    (Eventually.of_forall relativeGrowth) growth boundary

end ACInstability.Spectral
