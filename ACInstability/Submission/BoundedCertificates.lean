/- Nonreal extension of this project's attributed Yao Xu bounded spectral
resolvent proof, upstream AndersonAC/Spectral/SpectralProof.lean at
51e7e5f40bbbe47e6be3f05eb0baac3081b12969 (Apache-2.0).
The proof bodies are reused with nonzero-imaginary-part hypotheses. -/
module
public import ACInstability.Submission.SpectralCertificates
public import ACInstability.Spectral.Resolvent
public import ACInstability.Spectral.CauchyKernel

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal LinearPMap
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
namespace ACInstability.Submission
open ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem nonreal_operatorDifference_isUnit (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : IsUnit (A - z • (1 : H →L[ℂ] H)) := by
  have hzspec : z ∉ spectrum ℂ A := by
    intro h
    have heq := hA.mem_spectrum_eq_re h
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at him
    exact hz him
  have hu := (spectrum.notMem_iff.mp hzspec).neg
  simpa only [neg_sub, Algebra.algebraMap_eq_smul_one] using hu

/-- The left inverse identity for the genuine shifted-operator inverse. -/
theorem nonreal_operatorResolvent_left_inverse (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) :
    operatorResolvent A z * (A - z • (1 : H →L[ℂ] H)) = 1 := by
  let u := (nonreal_operatorDifference_isUnit A hA z hz).unit
  have hu : (u : H →L[ℂ] H) = A - z • (1 : H →L[ℂ] H) :=
    (nonreal_operatorDifference_isUnit A hA z hz).unit_spec
  unfold operatorResolvent
  rw [← hu, Ring.inverse_unit]
  exact u.inv_val

/-- The right inverse identity for the genuine shifted-operator inverse. -/
theorem nonreal_operatorResolvent_right_inverse (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) :
    (A - z • (1 : H →L[ℂ] H)) * operatorResolvent A z = 1 := by
  let u := (nonreal_operatorDifference_isUnit A hA z hz).unit
  have hu : (u : H →L[ℂ] H) = A - z • (1 : H →L[ℂ] H) :=
    (nonreal_operatorDifference_isUnit A hA z hz).unit_spec
  unfold operatorResolvent
  rw [← hu, Ring.inverse_unit]
  exact u.val_inv

/-- The continuous scalar symbol for the resolvent in the upper half-plane. -/
noncomputable def nonreal_resolventSymbol 
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (z : ℂ) (hz : z.im ≠ 0) : C(spectrum ℂ T, ℂ) :=
  ⟨fun w => ((w : ℂ) - z)⁻¹,
    (continuous_subtype_val.sub continuous_const).inv₀ (by
      intro w hzero
      have hwz : (w : ℂ) = z := sub_eq_zero.mp hzero
      have hzreal : z = ((w : ℂ).re : ℂ) :=
        hwz.symm.trans (hT.mem_spectrum_eq_re w.property)
      have him : z.im = 0 := by rw [hzreal]; simp
      exact hz him)⟩

/-- The continuous functional calculus of the scalar resolvent symbol is the
operator inverse used by the spectral interface. -/
theorem nonreal_cfc_resolvent_eq_inverse 
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (z : ℂ) (hz : z.im ≠ 0) :
    cfcHom hT.isStarNormal (nonreal_resolventSymbol T hT z hz) =
      operatorResolvent T z := by
  let coord : C(spectrum ℂ T, ℂ) :=
    (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
  let q : C(spectrum ℂ T, ℂ) := coord - z • (1 : C(spectrum ℂ T, ℂ))
  let f : C(spectrum ℂ T, ℂ) := nonreal_resolventSymbol T hT z hz
  have hq_ne (w : spectrum ℂ T) : q w ≠ 0 := by
    intro hzero
    have hwz : (w : ℂ) = z := sub_eq_zero.mp (by simpa [q, coord] using hzero)
    have hzreal : z = ((w : ℂ).re : ℂ) :=
      hwz.symm.trans (hT.mem_spectrum_eq_re w.property)
    have him : z.im = 0 := by rw [hzreal]; simp
    exact hz him
  have hqval (w : spectrum ℂ T) : q w = (w : ℂ) - z := by
    simp [q, coord]
  have hfval (w : spectrum ℂ T) : f w = ((w : ℂ) - z)⁻¹ := rfl
  have hqf : q * f = 1 := by
    ext w
    change q w * f w = 1
    have hne : (w : ℂ) - z ≠ 0 := by
      intro hzero
      apply hq_ne w
      rw [hqval]
      exact hzero
    rw [hqval, hfval]
    exact mul_inv_cancel₀ hne
  have hfq : f * q = 1 := by
    ext w
    change f w * q w = 1
    have hne : (w : ℂ) - z ≠ 0 := by
      intro hzero
      apply hq_ne w
      rw [hqval]
      exact hzero
    rw [hfval, hqval]
    exact inv_mul_cancel₀ hne
  have hcfc_q : cfcHom hT.isStarNormal q =
      T - z • (1 : H →L[ℂ] H) := by
    change cfcHom hT.isStarNormal
        ((ContinuousMap.id ℂ).restrict (spectrum ℂ T) -
          z • (1 : C(spectrum ℂ T, ℂ))) = _
    rw [map_sub, map_smul, map_one, cfcHom_id]
  have hqf_op : cfcHom hT.isStarNormal q * cfcHom hT.isStarNormal f = 1 := by
    calc
      cfcHom hT.isStarNormal q * cfcHom hT.isStarNormal f =
          cfcHom hT.isStarNormal (q * f) := (map_mul _ _ _).symm
      _ = cfcHom hT.isStarNormal 1 := by rw [hqf]
      _ = 1 := map_one _
  have hfq_op : cfcHom hT.isStarNormal f * cfcHom hT.isStarNormal q = 1 := by
    calc
      cfcHom hT.isStarNormal f * cfcHom hT.isStarNormal q =
          cfcHom hT.isStarNormal (f * q) := (map_mul _ _ _).symm
      _ = cfcHom hT.isStarNormal 1 := by rw [hfq]
      _ = 1 := map_one _
  let u : (H →L[ℂ] H)ˣ :=
    ⟨cfcHom hT.isStarNormal q, cfcHom hT.isStarNormal f, hqf_op, hfq_op⟩
  have hinv : Ring.inverse (cfcHom hT.isStarNormal q) =
      cfcHom hT.isStarNormal f := by
    calc
      Ring.inverse (cfcHom hT.isStarNormal q) =
          Ring.inverse (u : H →L[ℂ] H) := rfl
      _ = ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) :=
        Ring.inverse_unit u
      _ = cfcHom hT.isStarNormal f := rfl
  change cfcHom hT.isStarNormal f =
    Ring.inverse (T - z • (1 : H →L[ℂ] H))
  calc
    cfcHom hT.isStarNormal f = Ring.inverse (cfcHom hT.isStarNormal q) := hinv.symm
    _ = Ring.inverse (T - z • (1 : H →L[ℂ] H)) := by rw [hcfc_q]


/-- The Cauchy transform of the actual vector spectral measure equals the
corresponding matrix element of the genuine operator resolvent. -/
theorem nonreal_vectorMeasure_cauchyTransform (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v : H) (z : ℂ) (hz : z.im ≠ 0) :
    inner ℂ v (operatorResolvent T z v) = cauchyTransform (vectorMeasure hT v) z := by
  change inner ℂ v (operatorResolvent T z v) =
    ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂vectorMeasure hT v
  rw [vectorMeasure_eq_map hT v]
  let μ := TauCeti.BorelCalculus.diagMeasure hT.isStarNormal v
  have hdenom (t : ℝ) : (t : ℂ) - z ≠ 0 := by
    intro ht
    have hzreal : z = (t : ℂ) := (sub_eq_zero.mp ht).symm
    have him : z.im = 0 := by rw [hzreal]; simp
    exact hz him
  have hkernel : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hdenom
  have hmap_integral :
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹
        ∂Measure.map (TauCeti.BorelCalculus.reCoord (T := T)) μ =
      ∫ w, (((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) - z)⁻¹ ∂μ :=
    MeasureTheory.integral_map TauCeti.BorelCalculus.measurable_reCoord.aemeasurable
      hkernel.aestronglyMeasurable
  let f : C(spectrum ℂ T, ℂ) := nonreal_resolventSymbol T hT z hz
  have hgreen : cfcHom hT.isStarNormal f =
      operatorResolvent T z :=
    nonreal_cfc_resolvent_eq_inverse T hT z hz
  have hreal (w : spectrum ℂ T) :
      ((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) = (w : ℂ) := by
    simpa only [TauCeti.BorelCalculus.reCoord_apply] using
      (hT.mem_spectrum_eq_re w.property).symm
  have hpoint (w : spectrum ℂ T) :
      f w = (((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) - z)⁻¹ := by
    calc
      f w = ((w : ℂ) - z)⁻¹ := by rfl
      _ = (((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) - z)⁻¹ :=
        congrArg (fun x : ℂ => (x - z)⁻¹) (hreal w).symm
  have hdiag_integral :
      ∫ w, f w ∂μ =
        ∫ w, (((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) - z)⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with w
    exact hpoint w
  calc
    inner ℂ v (operatorResolvent T z v) = ∫ w, f w ∂μ := by
      rw [← hgreen]
      exact (TauCeti.BorelCalculus.integral_diagMeasure hT.isStarNormal v f).symm
    _ = ∫ w, (((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) - z)⁻¹ ∂μ :=
      hdiag_integral
    _ = ∫ t : ℝ, ((t : ℂ) - z)⁻¹
        ∂Measure.map (TauCeti.BorelCalculus.reCoord (T := T)) μ := hmap_integral.symm


theorem bounded_toPMap_selfAdjoint (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint ((A : H →ₗ[ℂ] H).toPMap ⊤) := by
  change ((A : H →ₗ[ℂ] H).toPMap ⊤).adjoint=(A : H →ₗ[ℂ] H).toPMap ⊤
  rw [A.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp),hA.adjoint_eq]

theorem bounded_isSelfAdjointGraph (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (G : H → H → Prop) (hG : ∀ u f : H, G u f ↔ A u=f) :
    Palomar.IsSelfAdjointGraph G := by
  refine ⟨(A : H →ₗ[ℂ] H).toPMap ⊤,?_,bounded_toPMap_selfAdjoint A hA,?_⟩
  · simp
  · intro u f
    constructor
    · intro h
      exact ⟨Submodule.mem_top,(hG u f).mp h⟩
    · rintro ⟨hu,h⟩
      exact (hG u f).mpr h

theorem bounded_spectralResolution (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (G : H → H → Prop) (hG : ∀ u f : H, G u f ↔ A u=f) :
    Palomar.IsSpectralResolution G (spectralPVM (TauCeti.BorelCalculus.boundedPVM hA)) := by
  intro z hz
  refine ⟨operatorResolvent A z,?_,?_,?_,?_⟩
  · intro u
    apply (hG _ _).mpr
    have h := congrArg (fun T : H →L[ℂ] H => T u)
      (nonreal_operatorResolvent_right_inverse A hA z hz)
    change A (operatorResolvent A z u)-z • operatorResolvent A z u=u at h
    exact sub_eq_iff_eq_add.mp h
  · intro u f huf
    have hf := (hG u f).mp huf
    have h := congrArg (fun T : H →L[ℂ] H => T u)
      (nonreal_operatorResolvent_left_inverse A hA z hz)
    change operatorResolvent A z (A u-z • u)=u at h
    rwa [hf] at h
  · intro u
    exact cauchy_kernel_integrable (vectorMeasure hA u) z hz
  · intro u
    exact (nonreal_vectorMeasure_cauchyTransform A hA u z hz).symm

theorem vectorMeasure_maximalScalar (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ξ : H)
    (hmax : ∀ ψ : H, vectorMeasure hA ψ ≪ vectorMeasure hA ξ) :
    Palomar.IsMaximalScalarMeasure (spectralPVM (TauCeti.BorelCalculus.boundedPVM hA))
      (vectorMeasure hA ξ) := by
  refine ⟨inferInstance,?_⟩
  intro B hB
  constructor
  · intro hnull
    apply ContinuousLinearMap.ext
    intro ψ
    change (TauCeti.BorelCalculus.boundedPVM hA).proj B hB ψ=0
    exact (vectorMeasure_null_iff_projection_zero hA ψ B hB).mp (hmax ψ hnull)
  · intro hproj
    apply (vectorMeasure_null_iff_projection_zero hA ξ B hB).mpr
    change (spectralPVM (TauCeti.BorelCalculus.boundedPVM hA)).proj B hB ξ=0
    rw [hproj,zero_apply]

theorem bounded_hasACSupport_of_vector (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ξ : H)
    (hmax : ∀ ψ : H, vectorMeasure hA ψ ≪ vectorMeasure hA ξ)
    (G : H → H → Prop) (hG : ∀ u f : H, G u f ↔ A u=f)
    (S : Set ℝ) (hS : ∀ᵐ E : ℝ ∂volume,
      0 < (vectorMeasure hA ξ).rnDeriv volume E ↔ E∈S) :
    Palomar.HasACSupport G S := by
  exact ⟨bounded_isSelfAdjointGraph A hA G hG,
    spectralPVM (TauCeti.BorelCalculus.boundedPVM hA),bounded_spectralResolution A hA G hG,
    vectorMeasure hA ξ,vectorMeasure_maximalScalar A hA ξ hmax,hS⟩

end ACInstability.Submission
