module
public import ACInstability.SubmissionDefinitions
public import ACInstability.Spectral.ContinuumScalar

/-! Proof-side realization of the pure submission's spectral certificates.
The PVM record is converted field by field. Its nonreal resolvent identities,
scalar Cauchy integrals and maximal scalar measure are proved from the
genuine operator spectral construction; no certificate field is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Submission
open ACInstability.Spectral ACInstability.Continuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectralPVM (P : TauCeti.ProjValMeasure H) : Palomar.SpectralPVM H where
  proj := P.proj
  diag := P.diag
  diag_finite := P.diag_finite
  inner_proj := P.inner_proj
  proj_univ := P.proj_univ
  proj_inter := P.proj_inter

theorem maximalScalarMeasure_certificate [SeparableSpace H] (P : TauCeti.ProjValMeasure H) :
    Palomar.IsMaximalScalarMeasure (spectralPVM P) (maximalMeasure P) :=
  ⟨inferInstance,maximalMeasure_null_iff_projection_zero P⟩

theorem unbounded_spectralResolution {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)
    (hA : IsSelfAdjoint A) (G : H → H → Prop)
    (hG : ∀ u f : H, G u f ↔ ∃ hu : u∈A.domain, A ⟨u,hu⟩=f) :
    Palomar.IsSpectralResolution G (spectralPVM C.realPVM) := by
  intro z hz
  refine ⟨C.resolventOperator z hz,?_,?_,?_,?_⟩
  · intro u
    apply (hG _ _).mpr
    refine ⟨C.resolventOperator_mem_domain z hz u,?_⟩
    exact sub_eq_iff_eq_add.mp (C.resolventOperator_rightInverse z hz u)
  · intro u f huf
    obtain ⟨hu,ha⟩ := (hG u f).mp huf
    have h := (C.resolventOperator_isResolvent hA z hz).leftInverse ⟨u,hu⟩
    rw [ha] at h
    exact h
  · intro u
    exact C.realPVM_resolvent_integrable z hz u
  · intro u
    exact C.integral_realPVM_resolvent z hz u

theorem unbounded_hasACSupport [SeparableSpace H]
    {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)
    (hdense : Dense (A.domain : Set H)) (hA : IsSelfAdjoint A)
    (G : H → H → Prop)
    (hG : ∀ u f : H, G u f ↔ ∃ hu : u∈A.domain, A ⟨u,hu⟩=f)
    (S : Set ℝ)
    (hS : ∀ᵐ E : ℝ ∂volume,
      0 < (maximalMeasure C.realPVM).rnDeriv volume E ↔ E∈S) :
    Palomar.HasACSupport G S := by
  refine ⟨⟨A,hdense,hA,hG⟩,spectralPVM C.realPVM,
    unbounded_spectralResolution C hA G hG,maximalMeasure C.realPVM,?_,hS⟩
  exact maximalScalarMeasure_certificate C.realPVM

end ACInstability.Submission
