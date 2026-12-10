module
public import ACInstability.Essential.DiscreteBand
public import ACInstability.Essential.DiscreteCompact
public import ACInstability.Operators.DiscreteBoundary
public import ACInstability.DiscreteResults

/-! Actual essential spectra of every bounded decaying half-line Jacobi
potential, including the constructed background, its perturbation, every
cap, and every fixed real separated boundary condition. The definition is
the standard singular Weyl-sequence definition, not an AC-support proxy. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped BoundedContinuousFunction InnerProductSpace
namespace ACInstability.Discrete
open ACInstability.Essential

theorem jacobi_sub_free (v : ℕ →ᵇ ℝ) :
    jacobi v-freeJacobi=potentialOperator v := by
  rw [freeJacobi_eq,jacobi]
  abel

theorem jacobi_essSpectrum_of_tendsto_zero (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) :
    boundedEssSpectrum (jacobi_selfAdjoint v)=Icc (-2 : ℝ) 2 := by
  have hc : IsCompactOperator ((jacobi v-freeJacobi : State →L[ℂ] State) : State → State) := by
    rw [jacobi_sub_free]
    exact potentialOperator_compact_of_tendsto_zero v hv
  rw [← boundedEssSpectrum_eq_of_isCompactOperator_sub freeJacobi_selfAdjoint
    (jacobi_selfAdjoint v) hc]
  exact freeJacobi_essSpectrum

theorem firstSiteChange_tendsto_zero (c : ℝ) :
    Tendsto (firstSiteChange c : ℕ → ℝ) atTop (nhds 0) := by
  have he : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (firstSiteChange c : ℕ → ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n => simp only [Nat.succ_eq_add_one,firstSiteChange_succ]
  exact tendsto_const_nhds.congr' he

theorem boundaryPotential_tendsto_zero (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) (β : LeftBoundary) :
    Tendsto (boundaryPotential v β : ℕ → ℝ) atTop (nhds 0) := by
  cases β with
  | robin c =>
    convert hv.add (firstSiteChange_tendsto_zero c) using 1 <;> first | rfl | simp only [add_zero]
  | firstSiteZero =>
    have ht := hv.comp (tendsto_add_atTop_nat 1)
    exact ht

theorem boundaryJacobi_essSpectrum_of_tendsto_zero (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) (β : LeftBoundary) :
    boundedEssSpectrum (boundaryJacobi_selfAdjoint v β)=Icc (-2 : ℝ) 2 :=
  jacobi_essSpectrum_of_tendsto_zero (boundaryPotential v β)
    (boundaryPotential_tendsto_zero v hv β)

theorem background_essSpectrum (β : LeftBoundary) :
    boundedEssSpectrum (boundaryJacobi_selfAdjoint boundedBackground β)=Icc (-2 : ℝ) 2 :=
  boundaryJacobi_essSpectrum_of_tendsto_zero boundedBackground backgroundSite_tendsto_zero β

theorem perturbed_essSpectrum (β : LeftBoundary) :
    boundedEssSpectrum
      (boundaryJacobi_selfAdjoint (boundedBackground+boundedPerturbation) β)=Icc (-2 : ℝ) 2 := by
  apply boundaryJacobi_essSpectrum_of_tendsto_zero
  convert backgroundSite_tendsto_zero.add perturbationSite_tendsto_zero using 1 <;>
    first | rfl | simp only [add_zero]

theorem capped_essSpectrum (J : ℕ) (β : LeftBoundary) :
    boundedEssSpectrum
      (boundaryJacobi_selfAdjoint (boundedBackground+boundedCappedPerturbation J) β)=Icc (-2 : ℝ) 2 := by
  apply boundaryJacobi_essSpectrum_of_tendsto_zero
  convert backgroundSite_tendsto_zero.add
    (ACInstability.cappedPerturbationSite_tendsto_zero J) using 1 <;>
    first | rfl | simp only [add_zero]

end ACInstability.Discrete
