module

public import ACInstability.Spectral.ContinuumBackgroundM
public import ACInstability.Spectral.ContinuumBoundaryDensity
public import ACInstability.Spectral.PoissonBoundary

/-! Uniform positivity of the actual Weyl imaginary part implies positive
actual spectral RN density. Applied to the constructed background, this
gives its positive-energy AC-support inclusion for every fixed left boundary.
All support predicates are defined from the genuine operator PVM. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology ENNReal
open ACInstability.Continuum

namespace ACInstability.Spectral

theorem ae_weyl_density_pos_of_im_lower (V : BoundedRealPotential) :
    ∀ᵐ E : ℝ ∂volume,
      (∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1/2 → c≤(weylM V (⟨E,ε⟩:ℂ)).im) →
      0<(weylVectorMeasure V).rnDeriv volume E := by
  filter_upwards [ae_lorentzTransform_zero_of_rnDeriv_zero (weylVectorMeasure V)]
    with E hzero hbound
  by_contra h
  have hrn : (weylVectorMeasure V).rnDeriv volume E=0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt h)
  have hlim := hzero hrn
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) := continuousWithinAt_id
  have hupperLim : Tendsto (fun ε : ℝ => 2*ε*(weylVectorMeasure V).real univ+
      (1+2*E^2)*lorentzTransform (weylVectorMeasure V) E ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht := ((hid.const_mul 2).mul_const ((weylVectorMeasure V).real univ)).add
      (hlim.const_mul (1+2*E^2))
    simpa only [mul_zero,zero_mul,add_zero] using ht
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      0≤(weylM V ((E:ℂ)+(ε:ℂ)*Complex.I)).im := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (weylM_im_pos V _ (by simpa using hε)).le
  have hupper : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      (weylM V ((E:ℂ)+(ε:ℂ)*Complex.I)).im≤
        2*ε*(weylVectorMeasure V).real univ+(1+2*E^2)*lorentzTransform (weylVectorMeasure V) E ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [weylM_eq_renormalized V _ (by simpa using ne_of_gt hε)]
    exact renormalized_im_upper (weylVectorMeasure V) (weylM V Complex.I).re E hε
  have hmLim : Tendsto (fun ε : ℝ => (weylM V ((E:ℂ)+(ε:ℂ)*Complex.I)).im)
      (𝓝[>] (0:ℝ)) (𝓝 0) := squeeze_zero' hnonneg hupper hupperLim
  obtain ⟨c,hc,hlow⟩ := hbound
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), c≤(weylM V ((E:ℂ)+(ε:ℂ)*Complex.I)).im := by
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε<1/2 :=
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with ε hε hs
    have h := hlow ε hε hs.le
    have heq : (⟨E,ε⟩:ℂ)=(E:ℂ)+(ε:ℂ)*Complex.I := by apply Complex.ext <;> simp
    rwa [heq] at h
  obtain ⟨ε,hlowε,hsmallε⟩ := (hevent.and (hmLim.eventually (gt_mem_nhds hc))).exists
  linarith

theorem ae_background_weyl_density_pos :
    ∀ᵐ E : ℝ ∂volume, 0<E → 0<(weylVectorMeasure boundedContinuumBackground).rnDeriv volume E := by
  filter_upwards [ae_weyl_density_pos_of_im_lower boundedContinuumBackground,
    ae_background_continuum_weyl_im_lower] with E hd hm hE
  exact hd (hm hE)

theorem ae_background_mem_continuumACSupport :
    ∀ᵐ E : ℝ ∂volume, 0<E → E∈schrodingerACSupport .dirichlet boundedContinuumBackground := by
  filter_upwards [ae_background_weyl_density_pos,
    ae_weyl_density_mem_schrodingerACSupport boundedContinuumBackground] with E hd hs hE
  exact hs (hd hE)

theorem ae_background_mem_schrodingerACSupport (boundary : LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume, 0<E → E∈schrodingerACSupport boundary boundedContinuumBackground := by
  cases boundary with
  | dirichlet => exact ae_background_mem_continuumACSupport
  | robin b =>
    filter_upwards [ae_background_weyl_density_pos,
      ae_weylVectorMeasure_density_robin boundedContinuumBackground b,
      ae_robinWeyl_density_mem_schrodingerACSupport boundedContinuumBackground b]
      with E hd he hs hE
    exact hs (he.mp (hd hE))

end ACInstability.Spectral
