module
public import ACInstability.Spectral.TransferMEstimate
public import ACInstability.Spectral.PoissonBoundary
public import ACInstability.Potentials.Bounded

/-! The bounded-transfer implication for the genuine Jacobi AC support.
The operator/Ward estimate and the RN differentiation theorem are both proved
in the imported modules; no transfer definition of AC support is used. -/

public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace ACInstability.Spectral

theorem ae_bounded_transfer_mem_discreteACSupport (v : ℕ →ᵇ ℝ) :
    ∀ᵐ E : ℝ ∂volume,
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        Transfer.euclideanOpNorm (Transfer.discreteTransfer v E n) ≤ C) →
      E ∈ discreteACSupport v := by
  filter_upwards [ae_lorentzTransform_zero_of_rnDeriv_zero (discreteMeasure v)]
    with E hzero hbound
  change 0 < (discreteMeasure v).rnDeriv volume E
  by_contra h
  have hrn : (discreteMeasure v).rnDeriv volume E=0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt h)
  have hlim := hzero hrn
  obtain ⟨C, hC, hbound⟩ := hbound
  obtain ⟨c, hc, hlow⟩ := bounded_real_transfer_im_lower v E C hC hbound
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), c ≤ lorentzTransform (discreteMeasure v) E ε := by
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1/2 :=
      (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsmallε
    have hh := hlow ε hε hsmallε.le
    have heq : (⟨E, ε⟩ : ℂ)=(E : ℂ)+(ε : ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    rw [firstSiteM_eq_cauchyTransform v (⟨E, ε⟩ : ℂ) hε, heq,
      cauchyTransform_im_eq_lorentz (discreteMeasure v) E hε] at hh
    exact hh
  obtain ⟨ε, hlowε, hsmallε⟩ :=
    (hevent.and (hlim.eventually (gt_mem_nhds hc))).exists
  linarith

theorem ae_background_mem_discreteACSupport :
    ∀ᵐ E : ℝ ∂volume, E ∈ Ioo (-2 : ℝ) 2 → E ∈ discreteACSupport ACInstability.boundedBackground := by
  filter_upwards [ae_bounded_transfer_mem_discreteACSupport ACInstability.boundedBackground,
    ACInstability.ae_boundedBackground_transfer_bound] with E hac hb hE
  exact hac (hb hE)

end ACInstability.Spectral
