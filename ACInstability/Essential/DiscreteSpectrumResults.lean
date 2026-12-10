module
public import ACInstability.Essential.Isolation
public import ACInstability.Essential.Discrete
public import ACInstability.Submission.BoundedCertificates

/-! Outside the closed free band, every actual lattice spectral point is an
isolated eigenvalue of finite multiplicity. The full-domain partial map is
literally the already constructed bounded Jacobi operator. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace LinearPMap BoundedContinuousFunction
namespace ACInstability.Discrete
open ACInstability.Essential ACInstability.Continuum

def boundaryPMap (v : ℕ →ᵇ ℝ) (β : LeftBoundary) : State →ₗ.[ℂ] State :=
  ((boundaryJacobi v β : State →ₗ[ℂ] State).toPMap ⊤)

theorem boundaryPMap_selfAdjoint (v : ℕ →ᵇ ℝ) (β : LeftBoundary) :
    IsSelfAdjoint (boundaryPMap v β) :=
  Submission.bounded_toPMap_selfAdjoint (boundaryJacobi v β) (boundaryJacobi_selfAdjoint v β)

theorem boundaryPMap_essSpectrum (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) (β : LeftBoundary) :
    essSpectrum (A := boundaryPMap v β) (boundaryPMap_selfAdjoint v β)=Icc (-2 : ℝ) 2 := by
  calc
    _ = boundedEssSpectrum (boundaryJacobi_selfAdjoint v β) :=
      (boundedEssSpectrum_eq_full_domain (boundaryJacobi_selfAdjoint v β)
        (boundaryPMap_selfAdjoint v β)).symm
    _ = _ := boundaryJacobi_essSpectrum_of_tendsto_zero v hv β

theorem spectralPoint_outside_band_isolated_finite (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) (β : LeftBoundary) (E : ℝ)
    (hE : E∉Icc (-2 : ℝ) 2) (hspec : (E : ℂ)∈pmapSpectrum (boundaryPMap v β)) :
    (∃ u : (boundaryPMap v β).domain,(u : State)≠0 ∧
      boundaryPMap v β u=(E : ℂ) • (u : State)) ∧
      FiniteDimensional ℂ (Continuum.ker (subSmul (boundaryPMap v β) (E : ℂ))) ∧
      ∃ r : ℝ,0<r ∧ ∀ t : ℝ,|t-E|<r →
        (t : ℂ)∈pmapSpectrum (boundaryPMap v β) → t=E := by
  have hc : IsClosed (essSpectrum (A := boundaryPMap v β) (boundaryPMap_selfAdjoint v β)) := by
    rw [boundaryPMap_essSpectrum v hv β]
    exact isClosed_Icc
  have hne : E∉essSpectrum (A := boundaryPMap v β) (boundaryPMap_selfAdjoint v β) := by
    rw [boundaryPMap_essSpectrum v hv β]
    exact hE
  exact spectral_point_notMem_ess_isolated_finite_of_isClosed
    (A := boundaryPMap v β) (boundaryPMap_selfAdjoint v β) hc E hspec hne

end ACInstability.Discrete
