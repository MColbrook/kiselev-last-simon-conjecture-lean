module
public import ACInstability.Spectral.ContinuumWeyl

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped InnerProductSpace LinearPMap Topology
namespace ACInstability.Continuum
open ACInstability.Spectral

theorem weylM_im_ne_zero (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    (weylM V z).im ≠ 0 := by
  rw [weyl_ward V z hz]
  exact mul_ne_zero hz (pow_ne_zero 2 (norm_ne_zero_iff.mpr (weylSolution_ne_zero V z hz)))

theorem robinWeyl_den_ne_zero (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    (b : ℂ)-weylM V z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hi
  exact weylM_im_ne_zero V z hz hi

/-- Actual Robin boundary value, with derivative-minus-b-value normalized to
minus one. Its Möbius relation is explicit for every real Robin parameter. -/
@[expose] def robinWeylM (V : BoundedRealPotential) (b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ)-weylM V z)⁻¹

@[expose] def robinWeylSolution (V : BoundedRealPotential) (b : ℝ) (z : ℂ) : HalfLineL2 :=
  robinWeylM V b z • weylSolution V z

@[expose] def robinWeylH2 (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) : sobolevH2 :=
  robinWeylM V b z • weylH2 V z hz

theorem robinWeylH2_trace (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    traceH2 (robinWeylH2 V b z hz)=robinWeylM V b z := by
  rw [robinWeylH2, map_smul, weylH2_trace]
  exact mul_one _

theorem robinWeylH2_derivativeTrace (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    derivativeTrace (robinWeylH2 V b z hz)=(b : ℂ)*robinWeylM V b z-1 := by
  rw [robinWeylH2, map_smul, ← weylM_apply V z hz]
  change robinWeylM V b z*weylM V z=(b : ℂ)*robinWeylM V b z-1
  have h := inv_mul_cancel₀ (robinWeyl_den_ne_zero V b z hz)
  change robinWeylM V b z*((b : ℂ)-weylM V z)=1 at h
  linear_combination -h

theorem robinWeylH2_homogeneous (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    maximalExpression V (robinWeylH2 V b z hz)=z • robinWeylSolution V b z := by
  rw [robinWeylH2, map_smul, weylH2_homogeneous]
  change robinWeylM V b z • (z • weylSolution V z)=z • (robinWeylM V b z • weylSolution V z)
  module

theorem robinWeylSolution_ne_zero (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    robinWeylSolution V b z ≠ 0 := by
  unfold robinWeylSolution
  exact smul_ne_zero (inv_ne_zero (robinWeyl_den_ne_zero V b z hz)) (weylSolution_ne_zero V z hz)

@[expose] def robinWeylCayley (V : BoundedRealPotential) (b : ℝ) :
    CayleyRealization (robinSchrodinger b V) := cayleyRealization (robinSchrodinger_isSelfAdjoint b V)

theorem robinWeylSolution_resolvent_identity (V : BoundedRealPotential) (b : ℝ) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    robinWeylSolution V b z=robinWeylSolution V b w+(z-w) •
      (robinWeylCayley V b).totalResolvent z (robinWeylSolution V b w) := by
  let d : sobolevH2 := robinWeylH2 V b z hz-robinWeylH2 V b w hw
  have hbc : derivativeTrace d=(b : ℂ)*traceH2 d := by
    dsimp only [d]
    rw [map_sub, map_sub, robinWeylH2_derivativeTrace, robinWeylH2_derivativeTrace,
      robinWeylH2_trace, robinWeylH2_trace]
    ring
  have hdom := (mem_robinSchrodinger_iff_trace b V d).mpr hbc
  have ha := schrodinger_eq_maximalExpression (.robin b) V ⟨d,hdom⟩
  change robinSchrodinger b V ⟨d,hdom⟩=maximalExpression V d at ha
  have heq : robinSchrodinger b V ⟨d,hdom⟩-z • (d : HalfLineL2)=
      (z-w) • robinWeylSolution V b w := by
    rw [ha]
    dsimp only [d]
    rw [map_sub, robinWeylH2_homogeneous, robinWeylH2_homogeneous]
    change z • robinWeylSolution V b z-w • robinWeylSolution V b w-
      z • (robinWeylSolution V b z-robinWeylSolution V b w)=_
    module
  have h := ((robinWeylCayley V b).resolventOperator_isResolvent
    (robinSchrodinger_isSelfAdjoint b V) z hz).leftInverse ⟨d,hdom⟩
  rw [heq, map_smul, ← (robinWeylCayley V b).totalResolvent_eq z hz] at h
  change (z-w) • (robinWeylCayley V b).totalResolvent z (robinWeylSolution V b w)=
    robinWeylSolution V b z-robinWeylSolution V b w at h
  linear_combination (norm := module) -h

theorem robinWeyl_green_identity (V : BoundedRealPotential) (b : ℝ) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    robinWeylM V b z-starRingEnd ℂ (robinWeylM V b w)=
      (z-starRingEnd ℂ w)*inner ℂ (robinWeylSolution V b w) (robinWeylSolution V b z) := by
  have h := maximalExpression_green V (robinWeylH2 V b w hw) (robinWeylH2 V b z hz)
  rw [robinWeylH2_homogeneous, robinWeylH2_homogeneous, inner_smul_right, inner_smul_left,
    robinWeylH2_trace, robinWeylH2_trace, robinWeylH2_derivativeTrace, robinWeylH2_derivativeTrace] at h
  simp only [map_sub, map_mul, map_one, Complex.conj_ofReal] at h
  change z*inner ℂ (robinWeylSolution V b w) (robinWeylSolution V b z)-
    (starRingEnd ℂ w)*inner ℂ (robinWeylSolution V b w) (robinWeylSolution V b z)=
    (starRingEnd ℂ (robinWeylM V b w))*((b : ℂ)*robinWeylM V b z-1)-
      ((b : ℂ)*(starRingEnd ℂ (robinWeylM V b w))-1)*robinWeylM V b z at h
  linear_combination -h

theorem robinWeyl_ward (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    (robinWeylM V b z).im=z.im*‖robinWeylSolution V b z‖^2 := by
  have h := robinWeyl_green_identity V b z z hz hz
  have hn : inner ℂ (robinWeylSolution V b z) (robinWeylSolution V b z)=
      ((‖robinWeylSolution V b z‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hn] at h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at hi
  linarith

theorem robinWeylM_im_pos (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : 0 < z.im) :
    0 < (robinWeylM V b z).im := by
  rw [robinWeyl_ward V b z (ne_of_gt hz)]
  exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr (robinWeylSolution_ne_zero V b z (ne_of_gt hz))))

theorem robinWeylM_analyticAt (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    AnalyticAt ℂ (robinWeylM V b) z :=
  (analyticAt_const.sub (weylM_analyticAt V z hz)).inv (robinWeyl_den_ne_zero V b z hz)

@[expose] def robinWeylVectorMeasure (V : BoundedRealPotential) (b : ℝ) : Measure ℝ :=
  (robinWeylCayley V b).realPVM.diag (robinWeylSolution V b Complex.I)

instance robinWeylVectorMeasure_finite (V : BoundedRealPotential) (b : ℝ) :
    IsFiniteMeasure (robinWeylVectorMeasure V b) := by
  unfold robinWeylVectorMeasure
  infer_instance

theorem robinWeylVectorMeasure_mass (V : BoundedRealPotential) (b : ℝ) :
    (robinWeylVectorMeasure V b).real Set.univ=‖robinWeylSolution V b Complex.I‖^2 :=
  (robinWeylCayley V b).realPVM.diag_univ_toReal _

theorem robinWeylM_eq_renormalized (V : BoundedRealPotential) (b : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    robinWeylM V b z=renormalizedCauchyTransform (robinWeylVectorMeasure V b)
      (robinWeylM V b Complex.I).re z := by
  have hi : Complex.I.im ≠ 0 := by simp
  have hgreen := robinWeyl_green_identity V b z Complex.I hz hi
  have hsol := robinWeylSolution_resolvent_identity V b z Complex.I hz hi
  have hinner := congrArg (fun u : HalfLineL2 => inner ℂ (robinWeylSolution V b Complex.I) u) hsol
  rw [inner_add_right, inner_smul_right] at hinner
  have hn : inner ℂ (robinWeylSolution V b Complex.I) (robinWeylSolution V b Complex.I)=
      ((‖robinWeylSolution V b Complex.I‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hr : inner ℂ (robinWeylSolution V b Complex.I)
      ((robinWeylCayley V b).totalResolvent z (robinWeylSolution V b Complex.I))=
      cauchyTransform (robinWeylVectorMeasure V b) z := by
    rw [(robinWeylCayley V b).totalResolvent_eq z hz]
    exact ((robinWeylCayley V b).integral_realPVM_resolvent z hz _).symm
  rw [hn, hr] at hinner
  rw [hinner, Complex.conj_I, sub_neg_eq_add] at hgreen
  have hm : robinWeylM V b z=starRingEnd ℂ (robinWeylM V b Complex.I)+(z+Complex.I)*
      (((‖robinWeylSolution V b Complex.I‖^2 : ℝ) : ℂ)+(z-Complex.I)*
        cauchyTransform (robinWeylVectorMeasure V b) z) := by
    simpa only [add_comm] using (sub_eq_iff_eq_add).mp hgreen
  have hward := robinWeyl_ward V b Complex.I hi
  simp only [Complex.I_im, one_mul] at hward
  have hc : starRingEnd ℂ (robinWeylM V b Complex.I)+
      Complex.I*((‖robinWeylSolution V b Complex.I‖^2 : ℝ) : ℂ)=((robinWeylM V b Complex.I).re : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul,
        zero_add, add_zero, sub_zero, zero_sub] <;> linarith [hward]
  rw [hm, renormalizedCauchyTransform, robinWeylVectorMeasure_mass]
  calc
    _ = (starRingEnd ℂ (robinWeylM V b Complex.I)+Complex.I*((‖robinWeylSolution V b Complex.I‖^2 : ℝ) : ℂ))+
        z*((‖robinWeylSolution V b Complex.I‖^2 : ℝ) : ℂ)+
        (1+z^2)*cauchyTransform (robinWeylVectorMeasure V b) z := by
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = _ := by rw [hc]

end ACInstability.Continuum
