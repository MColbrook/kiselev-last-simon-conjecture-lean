module
public import ACInstability.Spectral.Vendor.ProjValMeasure.Basic
public import ACInstability.Spectral.DensitySupport
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Bases

/-! A finite maximal scalar measure for an actual PVM on a separable complex
Hilbert space. A weighted dense family is used; no unproved cyclicity or
boundary-vector completeness premise is added to the definition of AC support. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace
namespace ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pvm_diag_null_iff_projection_zero (P : TauCeti.ProjValMeasure H)
    (u : H) (B : Set ℝ) (hB : MeasurableSet B) :
    P.diag u B=0 ↔ P.proj B hB u=0 := by
  constructor
  · intro h
    have hn := P.norm_sq_proj_apply B hB u
    rw [h, ENNReal.toReal_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  · intro h
    have hn := P.norm_sq_proj_apply B hB u
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
    exact ((ENNReal.toReal_eq_zero_iff _).mp hn.symm).resolve_right (measure_ne_top _ _)

variable [SeparableSpace H]

@[expose] def maximalVector (n : ℕ) : H :=
  (((1+‖denseSeq H n‖)⁻¹ : ℝ) : ℂ) • denseSeq H n

theorem maximalVector_norm_le (n : ℕ) : ‖maximalVector (H := H) n‖ ≤ 1 := by
  have hd : 0 < 1+‖denseSeq H n‖ := by positivity
  rw [maximalVector, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd)]
  simpa only [inv_mul_eq_div] using (div_le_one hd).mpr (by linarith : ‖denseSeq H n‖ ≤ 1+‖denseSeq H n‖)

@[expose] def maximalMeasure (P : TauCeti.ProjValMeasure H) : Measure ℝ :=
  Measure.sum (fun n : ℕ => ((2 : ℝ≥0∞)⁻¹)^n • P.diag (maximalVector n))

instance maximalMeasure_finite (P : TauCeti.ProjValMeasure H) : IsFiniteMeasure (maximalMeasure P) := by
  constructor
  have hmass (n : ℕ) : P.diag (maximalVector (H := H) n) univ ≤ 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), P.diag_univ_toReal]
    apply (ENNReal.ofReal_le_one).mpr
    nlinarith [maximalVector_norm_le (H := H) n, norm_nonneg (maximalVector (H := H) n)]
  have hbound : maximalMeasure P univ ≤ 2 := by
    rw [maximalMeasure, Measure.sum_apply _ MeasurableSet.univ]
    calc
      _ ≤ ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹)^n := by
        apply ENNReal.tsum_le_tsum
        intro n
        simpa only [Measure.smul_apply, smul_eq_mul, mul_one] using
          mul_le_mul le_rfl (hmass n) zero_le zero_le
      _ = 2 := ENNReal.tsum_geometric_two
  exact hbound.trans_lt (by norm_num)

theorem maximalMeasure_projection_zero (P : TauCeti.ProjValMeasure H)
    (B : Set ℝ) (hB : MeasurableSet B) (hnull : maximalMeasure P B=0) :
    P.proj B hB=0 := by
  have hall := Measure.sum_apply_eq_zero.mp hnull
  have hkill (n : ℕ) : P.proj B hB (denseSeq H n)=0 := by
    have hp : ((2 : ℝ≥0∞)⁻¹)^n ≠ 0 :=
      pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num))
    have hn := hall n
    simp only [Measure.smul_apply, smul_eq_mul] at hn
    have hdiag : P.diag (maximalVector (H := H) n) B=0 := (mul_eq_zero.mp hn).resolve_left hp
    have hvec := (pvm_diag_null_iff_projection_zero P _ B hB).mp hdiag
    rw [maximalVector, map_smul] at hvec
    have hc : ((((1+‖denseSeq H n‖)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (inv_pos.mpr (by positivity)))
    exact (smul_eq_zero.mp hvec).resolve_left hc
  have heq : (fun u : H => P.proj B hB u)=(fun _ : H => (0 : H)) :=
    (denseRange_denseSeq H).equalizer (P.proj B hB).continuous continuous_const (funext hkill)
  ext u
  exact congrFun heq u

theorem maximalMeasure_null_iff_projection_zero (P : TauCeti.ProjValMeasure H)
    (B : Set ℝ) (hB : MeasurableSet B) : maximalMeasure P B=0 ↔ P.proj B hB=0 := by
  refine ⟨maximalMeasure_projection_zero P B hB, ?_⟩
  intro hP
  rw [maximalMeasure, Measure.sum_apply_eq_zero]
  intro n
  have hd : P.diag (maximalVector (H := H) n) B=0 :=
    (pvm_diag_null_iff_projection_zero P _ B hB).mpr (by rw [hP, zero_apply])
  simp only [Measure.smul_apply, smul_eq_mul, hd, mul_zero]

/-- A scalar measure has maximal spectral type when it has exactly the null
sets of the actual projection-valued spectral measure. -/
@[expose] def HasMaximalSpectralType (P : TauCeti.ProjValMeasure H) (μ : Measure ℝ) : Prop :=
  ∀ (B : Set ℝ) (hB : MeasurableSet B), μ B=0 ↔ P.proj B hB=0

theorem maximalMeasure_hasMaximalSpectralType (P : TauCeti.ProjValMeasure H) :
    HasMaximalSpectralType P (maximalMeasure P) := maximalMeasure_null_iff_projection_zero P

theorem HasMaximalSpectralType.mutual_ac {P : TauCeti.ProjValMeasure H} {μ ν : Measure ℝ}
    (hμ : HasMaximalSpectralType P μ) (hν : HasMaximalSpectralType P ν) : μ ≪ ν ∧ ν ≪ μ := by
  constructor
  · apply Measure.AbsolutelyContinuous.mk
    intro B hB hzero
    exact (hμ B hB).mpr ((hν B hB).mp hzero)
  · apply Measure.AbsolutelyContinuous.mk
    intro B hB hzero
    exact (hν B hB).mpr ((hμ B hB).mp hzero)

theorem HasMaximalSpectralType.ae_density_support_eq {P : TauCeti.ProjValMeasure H}
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : HasMaximalSpectralType P μ) (hν : HasMaximalSpectralType P ν) :
    ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E ↔ 0 < ν.rnDeriv volume E := by
  have h := hμ.mutual_ac hν
  exact ae_rnDeriv_pos_iff_of_mutual_ac μ ν h.1 h.2

/-- Every actual vector spectral measure is dominated by the constructed
finite scalar measure. -/
theorem vectorMeasure_absolutelyContinuous_maximal (P : TauCeti.ProjValMeasure H) (u : H) :
    P.diag u ≪ maximalMeasure P := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hnull
  apply (pvm_diag_null_iff_projection_zero P u B hB).mpr
  rw [maximalMeasure_projection_zero P B hB hnull, zero_apply]

/-- The least measure class dominating every vector spectral measure. -/
theorem maximalMeasure_absolutelyContinuous (P : TauCeti.ProjValMeasure H)
    (ν : Measure ℝ) (hν : ∀ u : H, P.diag u ≪ ν) : maximalMeasure P ≪ ν := by
  intro B hB
  rw [maximalMeasure, Measure.sum_apply_eq_zero]
  intro n
  simp only [Measure.smul_apply, smul_eq_mul, hν (maximalVector n) hB, mul_zero]

@[expose] def maximalACSupport (P : TauCeti.ProjValMeasure H) : Set ℝ :=
  {E | 0 < (maximalMeasure P).rnDeriv volume E}

theorem maximalACSupport_measurable (P : TauCeti.ProjValMeasure H) :
    MeasurableSet (maximalACSupport P) :=
  measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)

end ACInstability.Spectral
