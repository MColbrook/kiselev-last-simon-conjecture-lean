module
public import ACInstability.Spectral.ContinuumWeylSolution
public import ACInstability.Continuum.BoundaryLiftTrace

/-! The genuine Dirichlet Weyl function: derivative trace of the unique
square-integrable homogeneous solution with value trace one. Green's identity
proves its Ward identity and its representation by a finite actual PVM vector
measure. No boundary delta is treated as an L² vector. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped InnerProductSpace LinearPMap Topology
namespace ACInstability.Continuum
open ACInstability.Spectral

@[expose] def weylH2 (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) : sobolevH2 :=
  ⟨weylSolution V z, weylSolution_mem_H2 V z hz⟩

@[expose] def weylM (V : BoundedRealPotential) (z : ℂ) : ℂ :=
  if hz : z.im ≠ 0 then derivativeTrace (weylH2 V z hz) else 0

theorem weylM_apply (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylM V z=derivativeTrace (weylH2 V z hz) := dif_pos hz

theorem weylH2_trace (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    traceH2 (weylH2 V z hz)=1 := weylSolution_trace V z hz

theorem weylCorrection_expression (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    maximalExpression V ⟨weylCorrection V z,weylCorrection_mem_H2 V z hz⟩-
      z • weylCorrection V z=weylForcing V z := by
  let C := weylCayley V
  have heq : C.resolventOperator z hz (weylForcing V z)=weylCorrection V z := by
    rw [weylCorrection, C.totalResolvent_eq z hz]
  have hs : (⟨C.resolventOperator z hz (weylForcing V z),
      C.resolventOperator_mem_domain z hz _⟩ : (dirichletSchrodinger V).domain)=
      ⟨weylCorrection V z,weylCorrection_mem_domain V z hz⟩ := Subtype.ext heq
  have h := C.resolventOperator_rightInverse z hz (weylForcing V z)
  rw [congrArg (fun u : (dirichletSchrodinger V).domain => dirichletSchrodinger V u) hs, heq] at h
  have ha := schrodinger_eq_maximalExpression .dirichlet V
    ⟨weylCorrection V z,weylCorrection_mem_domain V z hz⟩
  change dirichletSchrodinger V ⟨weylCorrection V z,weylCorrection_mem_domain V z hz⟩=
    maximalExpression V ⟨weylCorrection V z,weylCorrection_mem_H2 V z hz⟩ at ha
  rw [ha] at h
  exact h

/-- The actual L² solution satisfies the ordinary homogeneous differential
expression, with both weak derivatives in L². -/
theorem weylH2_homogeneous (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    maximalExpression V (weylH2 V z hz)=z • weylSolution V z := by
  have heq : weylH2 V z hz=boundaryLiftH2-
      ⟨weylCorrection V z,weylCorrection_mem_H2 V z hz⟩ := Subtype.ext rfl
  rw [heq, map_sub, maximalExpression_boundaryLift]
  have h := weylCorrection_expression V z hz
  dsimp [weylForcing, weylSolution] at h ⊢
  linear_combination (norm := module) -h

theorem weyl_green_identity (V : BoundedRealPotential) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    weylM V z-starRingEnd ℂ (weylM V w)=
      (z-starRingEnd ℂ w)*inner ℂ (weylSolution V w) (weylSolution V z) := by
  have h := maximalExpression_green V (weylH2 V w hw) (weylH2 V z hz)
  rw [weylH2_homogeneous, weylH2_homogeneous, inner_smul_right, inner_smul_left,
    weylH2_trace, weylH2_trace, map_one, one_mul, mul_one,
    ← weylM_apply V z hz, ← weylM_apply V w hw] at h
  calc
    _ = z*inner ℂ (weylSolution V w) (weylSolution V z)-
        (starRingEnd ℂ w)*inner ℂ (weylSolution V w) (weylSolution V z) := h.symm
    _ = _ := by ring

/-- Ward's identity for the genuine boundary-normalized homogeneous solution. -/
theorem weyl_ward (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    (weylM V z).im=z.im*‖weylSolution V z‖^2 := by
  have h := weyl_green_identity V z z hz hz
  have hn : inner ℂ (weylSolution V z) (weylSolution V z)=
      ((‖weylSolution V z‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hn] at h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at hi
  linarith

theorem weylM_im_pos (V : BoundedRealPotential) (z : ℂ) (hz : 0 < z.im) :
    0 < (weylM V z).im := by
  rw [weyl_ward V z (ne_of_gt hz)]
  exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr (weylSolution_ne_zero V z (ne_of_gt hz))))

theorem weylM_ne_zero (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylM V z ≠ 0 := by
  intro hm
  have h := weyl_ward V z hz
  rw [hm, Complex.zero_im] at h
  exact (mul_ne_zero hz (pow_ne_zero 2
    (norm_ne_zero_iff.mpr (weylSolution_ne_zero V z hz)))) h.symm

theorem homogeneous_zero_of_trace_zero (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0)
    (u : sobolevH2) (htrace : traceH2 u=0)
    (hu : maximalExpression V u=z • (u : HalfLineL2)) : (u : HalfLineL2)=0 := by
  have hdom := (mem_dirichletSchrodinger_iff_trace V u).mpr htrace
  have ha := schrodinger_eq_maximalExpression .dirichlet V ⟨u,hdom⟩
  change dirichletSchrodinger V ⟨u,hdom⟩=maximalExpression V u at ha
  have h := ((weylCayley V).resolventOperator_isResolvent
    (dirichletSchrodinger_isSelfAdjoint V) z hz).leftInverse ⟨u,hdom⟩
  rw [ha, hu, sub_self, map_zero] at h
  exact h.symm

/-- Every genuine square-integrable homogeneous H² solution is a scalar
multiple of the boundary-normalized Weyl solution. -/
theorem homogeneous_eq_trace_smul_weyl (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0)
    (u : sobolevH2) (hu : maximalExpression V u=z • (u : HalfLineL2)) :
    (u : HalfLineL2)=traceH2 u • weylSolution V z := by
  let d : sobolevH2 := u-traceH2 u • weylH2 V z hz
  have htr : traceH2 d=0 := by
    dsimp only [d]
    rw [map_sub, map_smul, weylH2_trace, smul_eq_mul, mul_one, sub_self]
  have hd : maximalExpression V d=z • (d : HalfLineL2) := by
    dsimp only [d]
    rw [map_sub, map_smul, hu, weylH2_homogeneous]
    change z • (u : HalfLineL2)-traceH2 u • (z • weylSolution V z)=
      z • ((u : HalfLineL2)-traceH2 u • weylSolution V z)
    module
  have hz0 := homogeneous_zero_of_trace_zero V z hz d htr hd
  change (u : HalfLineL2)-traceH2 u • weylSolution V z=0 at hz0
  exact sub_eq_zero.mp hz0

theorem weylSolution_unique (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0)
    (u : sobolevH2) (htrace : traceH2 u=1)
    (hu : maximalExpression V u=z • (u : HalfLineL2)) :
    (u : HalfLineL2)=weylSolution V z := by
  simpa only [htrace, one_smul] using homogeneous_eq_trace_smul_weyl V z hz u hu

@[expose] def weylVectorMeasure (V : BoundedRealPotential) : Measure ℝ :=
  (weylCayley V).realPVM.diag (weylSolution V Complex.I)

instance weylVectorMeasure_finite (V : BoundedRealPotential) : IsFiniteMeasure (weylVectorMeasure V) := by
  unfold weylVectorMeasure
  infer_instance

theorem weylVectorMeasure_mass (V : BoundedRealPotential) :
    (weylVectorMeasure V).real Set.univ=‖weylSolution V Complex.I‖^2 :=
  (weylCayley V).realPVM.diag_univ_toReal _

/-- The true Weyl function has the finite-vector renormalized representation.
The associated unweighted boundary measure may have infinite total mass. -/
theorem weylM_eq_renormalized (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylM V z=renormalizedCauchyTransform (weylVectorMeasure V) (weylM V Complex.I).re z := by
  have hi : Complex.I.im ≠ 0 := by simp
  have hgreen := weyl_green_identity V z Complex.I hz hi
  have hsol := weylSolution_resolvent_identity V z Complex.I hz hi
  have hinner := congrArg (fun u : HalfLineL2 => inner ℂ (weylSolution V Complex.I) u) hsol
  rw [inner_add_right, inner_smul_right] at hinner
  have hn : inner ℂ (weylSolution V Complex.I) (weylSolution V Complex.I)=
      ((‖weylSolution V Complex.I‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hr : inner ℂ (weylSolution V Complex.I)
      ((weylCayley V).totalResolvent z (weylSolution V Complex.I))=
      cauchyTransform (weylVectorMeasure V) z := by
    rw [(weylCayley V).totalResolvent_eq z hz]
    exact ((weylCayley V).integral_realPVM_resolvent z hz _).symm
  rw [hn, hr] at hinner
  rw [hinner, Complex.conj_I, sub_neg_eq_add] at hgreen
  have hm : weylM V z=starRingEnd ℂ (weylM V Complex.I)+(z+Complex.I)*
      (((‖weylSolution V Complex.I‖^2 : ℝ) : ℂ)+(z-Complex.I)*
        cauchyTransform (weylVectorMeasure V) z) := by
    simpa only [add_comm] using (sub_eq_iff_eq_add).mp hgreen
  have hward := weyl_ward V Complex.I hi
  simp only [Complex.I_im, one_mul] at hward
  have hc : starRingEnd ℂ (weylM V Complex.I)+
      Complex.I*((‖weylSolution V Complex.I‖^2 : ℝ) : ℂ)=((weylM V Complex.I).re : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, mul_one,
        zero_add, add_zero, sub_zero, zero_sub] <;> linarith [hward]
  rw [hm, renormalizedCauchyTransform, weylVectorMeasure_mass]
  calc
    _ = (starRingEnd ℂ (weylM V Complex.I)+Complex.I*((‖weylSolution V Complex.I‖^2 : ℝ) : ℂ))+
        z*((‖weylSolution V Complex.I‖^2 : ℝ) : ℂ)+
        (1+z^2)*cauchyTransform (weylVectorMeasure V) z := by
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = _ := by rw [hc]

theorem weylM_analyticAt (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    AnalyticAt ℂ (weylM V) z := by
  have hc := (weylCayley V).vectorCauchyTransform_analyticAt (weylSolution V Complex.I) z hz
  have hf : AnalyticAt ℂ (renormalizedCauchyTransform (weylVectorMeasure V) (weylM V Complex.I).re) z :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).add
      ((analyticAt_const.add (analyticAt_id.pow 2)).mul hc)
  apply hf.congr
  have hne : ∀ᶠ w : ℂ in 𝓝 z, w.im ≠ 0 :=
    (isOpen_ne.preimage Complex.continuous_im).mem_nhds hz
  filter_upwards [hne] with w hw
  exact (weylM_eq_renormalized V w hw).symm

end ACInstability.Continuum
