module
public import ACInstability.Floquet.DiscreteBand
public import ACInstability.Floquet.DiscreteGap
public import ACInstability.Submission.EssentialCertificates
public import Mathlib.Topology.Connected.Basic

/-! Full ordinary spectrum of the actual infinite periodic Jacobi operator.
The two spectral directions concern the genuine bounded two-sided inverse
spectrum; the final graph statement and its gap components preserve that
meaning rather than defining a spectrum by the discriminant. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction
namespace ACInstability.Floquet

def wholeGraph (v : ℤ →ᵇ ℝ) (u f : Lattice) : Prop :=
  ∀ n : ℤ,f n=u (n-1)+u (n+1)+(v n:ℂ)*u n

theorem wholeGraph_iff (v : ℤ →ᵇ ℝ) (u f : Lattice) :
    wholeGraph v u f ↔ wholeJacobi v u=f := by
  constructor
  · intro h
    apply lp.ext
    funext n
    rw [wholeJacobi_coordinate]
    exact (h n).symm
  · intro h n
    rw [← h,wholeJacobi_coordinate]

theorem wholeGraph_isSelfAdjoint (v : ℤ →ᵇ ℝ) : Palomar.IsSelfAdjointGraph (wholeGraph v) :=
  Submission.bounded_isSelfAdjointGraph (wholeJacobi v) (wholeJacobi_selfAdjoint v)
    (wholeGraph v) (wholeGraph_iff v)

theorem wholeGraph_spectralPoint_iff (v : ℤ →ᵇ ℝ) (E : ℝ) :
    Palomar.IsRealSpectralPoint (wholeGraph v) E ↔ E∈wholeRealSpectrum v := by
  apply Submission.isRealSpectralPoint_iff_pmapSpectrum (wholeJacobiPMap v) (wholeGraph v)
  intro u f
  rw [wholeGraph_iff]
  constructor
  · intro h
    exact ⟨Submodule.mem_top,h⟩
  · rintro ⟨hu,h⟩
    exact h

theorem whole_periodic_spectrum (q : ℕ) (hq : 2≤q) (l : ℝ) :
    wholeRealSpectrum (periodicBarrier q l)=
      {E | |Matrix.trace (Transfer.discreteCell E l (q-1))/2|≤1} := by
  ext E
  constructor
  · intro hE
    have h := wholeRealSpectrum_subset_monodromy_band q (by omega) l hE
    change |Matrix.trace (periodicMonodromy q l E 0)/2|≤1 at h
    change |Matrix.trace (Transfer.discreteCell E l (q-1))/2|≤1
    rwa [periodicMonodromy_source q (by omega) l E] at h
  · intro hE
    change |Matrix.trace (Transfer.discreteCell E l (q-1))/2|≤1 at hE
    apply mem_wholeRealSpectrum_of_elliptic q hq l E
    rwa [periodicMonodromy_source q (by omega) l E]

theorem whole_periodic_spectralPoint_iff (q : ℕ) (hq : 2≤q) (l E : ℝ) :
    Palomar.IsRealSpectralPoint (wholeGraph (periodicBarrier q l)) E ↔
      |Matrix.trace (Transfer.discreteCell E l (q-1))/2|≤1 := by
  rw [wholeGraph_spectralPoint_iff,whole_periodic_spectrum q hq l]
  rfl

theorem whole_periodic_gap_components (q : ℕ) (hq : 2≤q) (l E : ℝ) :
    connectedComponentIn {t | ¬ Palomar.IsRealSpectralPoint (wholeGraph (periodicBarrier q l)) t} E=
      connectedComponentIn {t | 1 < |Matrix.trace (Transfer.discreteCell t l (q-1))/2|} E := by
  have hset : {t | ¬ Palomar.IsRealSpectralPoint (wholeGraph (periodicBarrier q l)) t}=
      {t | 1 < |Matrix.trace (Transfer.discreteCell t l (q-1))/2|} := by
    ext t
    simp only [mem_setOf_eq,whole_periodic_spectralPoint_iff q hq l t,not_le]
  rw [hset]
end ACInstability.Floquet
