/- Adapted from Yao Xu's AndersonAC/Spectral/SpectralProof.lean, exact commit
51e7e5f40bbbe47e6be3f05eb0baac3081b12969, Apache-2.0. The port generalizes
from the Anderson state space to arbitrary complex Hilbert spaces and replaces
the OAI wrapper by the ordinary bounded-operator inverse and actual integral. -/
module
public import ACInstability.Spectral.ScalarMeasure

public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
namespace ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ordinary operator inverse of A-zI, used in the upper half-plane. -/
@[expose] def operatorResolvent (A : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  Ring.inverse (A-z • (1 : H →L[ℂ] H))

/-- The Cauchy transform of a finite measure, with the t-z sign convention. -/
@[expose] def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, ((t : ℂ)-z)⁻¹ ∂μ

/-- A self-adjoint operator has an invertible shifted operator at every point
of the open upper half-plane. -/
theorem operatorDifference_isUnit (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : 0 < z.im) : IsUnit (A - z • (1 : H →L[ℂ] H)) := by
  have hzspec : z ∉ spectrum ℂ A := by
    intro h
    have heq := hA.mem_spectrum_eq_re h
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at him
    exact (ne_of_gt hz) him
  have hu := (spectrum.notMem_iff.mp hzspec).neg
  simpa only [neg_sub, Algebra.algebraMap_eq_smul_one] using hu

/-- The left inverse identity for the genuine shifted-operator inverse. -/
theorem operatorResolvent_left_inverse (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : 0 < z.im) :
    operatorResolvent A z * (A - z • (1 : H →L[ℂ] H)) = 1 := by
  let u := (operatorDifference_isUnit A hA z hz).unit
  have hu : (u : H →L[ℂ] H) = A - z • (1 : H →L[ℂ] H) :=
    (operatorDifference_isUnit A hA z hz).unit_spec
  unfold operatorResolvent
  rw [← hu, Ring.inverse_unit]
  exact u.inv_val

/-- The right inverse identity for the genuine shifted-operator inverse. -/
theorem operatorResolvent_right_inverse (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : 0 < z.im) :
    (A - z • (1 : H →L[ℂ] H)) * operatorResolvent A z = 1 := by
  let u := (operatorDifference_isUnit A hA z hz).unit
  have hu : (u : H →L[ℂ] H) = A - z • (1 : H →L[ℂ] H) :=
    (operatorDifference_isUnit A hA z hz).unit_spec
  unfold operatorResolvent
  rw [← hu, Ring.inverse_unit]
  exact u.val_inv

/-- The continuous scalar symbol for the resolvent in the upper half-plane. -/
noncomputable def resolventSymbol 
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (z : ℂ) (hz : 0 < z.im) : C(spectrum ℂ T, ℂ) :=
  ⟨fun w => ((w : ℂ) - z)⁻¹,
    (continuous_subtype_val.sub continuous_const).inv₀ (by
      intro w hzero
      have hwz : (w : ℂ) = z := sub_eq_zero.mp hzero
      have hzreal : z = ((w : ℂ).re : ℂ) :=
        hwz.symm.trans (hT.mem_spectrum_eq_re w.property)
      have him : z.im = 0 := by rw [hzreal]; simp
      exact (ne_of_gt hz) him)⟩

/-- The continuous functional calculus of the scalar resolvent symbol is the
operator inverse used by the spectral interface. -/
theorem cfc_resolvent_eq_inverse 
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (z : ℂ) (hz : 0 < z.im) :
    cfcHom hT.isStarNormal (resolventSymbol T hT z hz) =
      operatorResolvent T z := by
  let coord : C(spectrum ℂ T, ℂ) :=
    (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
  let q : C(spectrum ℂ T, ℂ) := coord - z • (1 : C(spectrum ℂ T, ℂ))
  let f : C(spectrum ℂ T, ℂ) := resolventSymbol T hT z hz
  have hq_ne (w : spectrum ℂ T) : q w ≠ 0 := by
    intro hzero
    have hwz : (w : ℂ) = z := sub_eq_zero.mp (by simpa [q, coord] using hzero)
    have hzreal : z = ((w : ℂ).re : ℂ) :=
      hwz.symm.trans (hT.mem_spectrum_eq_re w.property)
    have him : z.im = 0 := by rw [hzreal]; simp
    exact (ne_of_gt hz) him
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
theorem vectorMeasure_cauchyTransform (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v : H) (z : ℂ) (hz : 0 < z.im) :
    inner ℂ v (operatorResolvent T z v) = cauchyTransform (vectorMeasure hT v) z := by
  change inner ℂ v (operatorResolvent T z v) =
    ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂vectorMeasure hT v
  rw [vectorMeasure_eq_map hT v]
  let μ := TauCeti.BorelCalculus.diagMeasure hT.isStarNormal v
  have hdenom (t : ℝ) : (t : ℂ) - z ≠ 0 := by
    intro ht
    have hzreal : z = (t : ℂ) := (sub_eq_zero.mp ht).symm
    have him : z.im = 0 := by rw [hzreal]; simp
    exact (ne_of_gt hz) him
  have hkernel : Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hdenom
  have hmap_integral :
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹
        ∂Measure.map (TauCeti.BorelCalculus.reCoord (T := T)) μ =
      ∫ w, (((TauCeti.BorelCalculus.reCoord (T := T) w : ℝ) : ℂ) - z)⁻¹ ∂μ :=
    MeasureTheory.integral_map TauCeti.BorelCalculus.measurable_reCoord.aemeasurable
      hkernel.aestronglyMeasurable
  let f : C(spectrum ℂ T, ℂ) := resolventSymbol T hT z hz
  have hgreen : cfcHom hT.isStarNormal f =
      operatorResolvent T z :=
    cfc_resolvent_eq_inverse T hT z hz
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


end ACInstability.Spectral

