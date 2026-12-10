module
public import ACInstability.Continuum.GeneralTransferIntegral
public import ACInstability.Continuum.IntegralGronwall
public import ACInstability.Spectral.TransferMoment

/-! The exact Euclidean Gronwall estimate for the actual measurable
Schrödinger fundamental. This module reconstructs the Bochner integral in
the Euclidean matrix norm from the already proved scalar entry identities.
The auxiliary row norm of the existence construction is not used as the
paper's Euclidean bound. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator
namespace ACInstability.GeneralTransfer
open ACInstability.Transfer

local instance matrixCompleteEuclidean : CompleteSpace Mat2 := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => ℝ)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ℝ))

theorem generator_euclidean_norm_le (v E : ℝ) :
    ‖generator v E‖≤1+|v|+|E| := by
  have hsq := Spectral.matrix_opNorm_sq_le_entries (generator v E)
  have hv : |v-E|≤|v|+|E| := abs_sub v E
  have hdiff : (v-E)^2≤(|v|+|E|)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (v-E)) (add_nonneg (abs_nonneg v) (abs_nonneg E))).mpr hv
  have hb : 0≤1+|v|+|E| := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  simp [generator] at hsq
  change ‖!![0,1;v-E,0]‖^2≤(1+|v|+|E|)^2
  nlinarith [abs_nonneg v,abs_nonneg E]

def euclideanEntry (i j : Fin 2) : Mat2 →L[ℝ] ℝ where
  toFun T := T i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem transfer_euclidean_continuousOn (V : Continuum.BoundedRealPotential) (E : ℝ) :
    ContinuousOn (transfer V E) (Ici (0:ℝ)) :=
  algebraTransfer_continuousOn V E

theorem transfer_euclidean_integrand_intervalIntegrable
    (V : Continuum.BoundedRealPotential) (E x : ℝ) (hx : 0≤x) :
    IntervalIntegrable (fun s => generator (V s) E*transfer V E s) volume 0 x := by
  let A : ℝ → Mat2 →L[ℝ] Mat2 :=
    fun s => ContinuousLinearMap.mul ℝ Mat2 (generator (V s) E)
  let M := 1+(V.bound:ℝ)+|V 0|+|E|
  have hM : 0≤M := by dsimp [M]; positivity
  have hA : AEStronglyMeasurable A (volume.restrict (Icc (0:ℝ) x)) := by
    exact ((ContinuousLinearMap.mul ℝ Mat2).continuous.comp_aestronglyMeasurable
      ((continuous_generator E).comp_aestronglyMeasurable V.measurable.aestronglyMeasurable)).restrict
  have hb : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0:ℝ) x),‖A s‖≤M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hv : |V s|≤(V.bound:ℝ)+|V 0| := by
      by_cases hz : s=0
      · subst s
        exact le_add_of_nonneg_left (show 0≤(V.bound:ℝ) from V.bound.property)
      · exact (V.abs_le s (lt_of_le_of_ne hs.1 (Ne.symm hz))).trans
          (le_add_of_nonneg_right (abs_nonneg _))
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ Mat2 _).trans
      ((generator_euclidean_norm_le (V s) E).trans (by dsimp [M]; linarith))
  let f : C(Icc (0:ℝ) x,Mat2) :=
    ⟨fun s => transfer V E s.1,(transfer_euclidean_continuousOn V E).comp_continuous
      continuous_subtype_val (fun s => s.property.1)⟩
  have hi := IntegralODE.coefficient_curve_integrableOn hx hM A hA hb f
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change A s (IntegralODE.extendCurve hx f s)=A s (transfer V E s)
  rw [IntegralODE.extendCurve_of_mem hx f hs]
  rfl

theorem transfer_euclidean_integral_eq (V : Continuum.BoundedRealPotential)
    (E x : ℝ) (hx : 0≤x) :
    transfer V E x=1+∫ s in 0..x,generator (V s) E*transfer V E s := by
  have hi := transfer_euclidean_integrand_intervalIntegrable V E x hx
  ext i j
  have hc := (euclideanEntry i j).intervalIntegral_comp_comm hi
  change transfer V E x i j=(1:Mat2) i j+_
  rw [show (∫ s in 0..x,generator (V s) E*transfer V E s) i j=
      ∫ s in 0..x,(generator (V s) E*transfer V E s) i j from hc.symm]
  exact algebraTransfer_entry_integral_eq V E x hx i j

theorem transfer_relative_integral_eq (V : Continuum.BoundedRealPotential)
    (E a t : ℝ) (ha : 0≤a) (hat : a≤t) :
    transfer V E t*(transfer V E a)⁻¹=1+
      ∫ s in a..t,generator (V s) E*(transfer V E s*(transfer V E a)⁻¹) := by
  have hi0a := transfer_euclidean_integrand_intervalIntegrable V E a ha
  have hi0t := transfer_euclidean_integrand_intervalIntegrable V E t (ha.trans hat)
  have hiat := hi0a.symm.trans hi0t
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi0a hiat
  have hsub : transfer V E t-transfer V E a=
      ∫ s in a..t,generator (V s) E*transfer V E s := by
    rw [transfer_euclidean_integral_eq V E t (ha.trans hat),transfer_euclidean_integral_eq V E a ha,
      ← hadd]
    abel
  let L : Mat2 →L[ℝ] Mat2 := (ContinuousLinearMap.mul ℝ Mat2).flip ((transfer V E a)⁻¹)
  have h := congrArg L hsub
  rw [map_sub,← L.intervalIntegral_comp_comm hiat] at h
  change transfer V E t*(transfer V E a)⁻¹-transfer V E a*(transfer V E a)⁻¹=
      (∫ s in a..t,(generator (V s) E*transfer V E s)*(transfer V E a)⁻¹) at h
  rw [Matrix.mul_nonsing_inv _ (by rw [transfer_det V E a ha]; exact isUnit_one)] at h
  have hassoc : (fun s => (generator (V s) E*transfer V E s)*(transfer V E a)⁻¹)=
      (fun s => generator (V s) E*(transfer V E s*(transfer V E a)⁻¹)) := by
    funext s
    exact mul_assoc _ _ _
  rw [hassoc] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

/-- Source Gronwall with its literal Euclidean coefficient constant. The
potential bound is almost everywhere on the open half-line, so changing
`V(0)` or any null set does not alter this constant. -/
theorem relative_euclidean_norm_le_exp
    (V : Continuum.BoundedRealPotential) (E M R a b : ℝ)
    (hM : 0≤M) (hR : 0≤R)
    (hV : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0:ℝ)),|V s|≤M)
    (hE : |E|≤R) (ha : 0≤a) (hab : a≤b) :
    ‖transfer V E b*(transfer V E a)⁻¹‖≤Real.exp ((1+M+R)*(b-a)) := by
  let F : ℝ → Mat2 := fun t => transfer V E t*(transfer V E a)⁻¹
  let D := 1+M+R
  have hD : 0≤D := by dsimp [D]; linarith
  have hcont : ContinuousOn F (Ici (0:ℝ)) :=
    (transfer_euclidean_continuousOn V E).mul continuousOn_const
  have hV' : ∀ᵐ s : ℝ ∂volume,0<s → |V s|≤M :=
    (ae_restrict_iff' measurableSet_Ioi).mp hV
  have hineq (t : ℝ) (ht : t∈Icc a b) : ‖F t‖≤1+D*(∫ s in a..t,‖F s‖) := by
    have hct := hcont.norm.mono (show Icc a t⊆Ici (0:ℝ) from fun s hs => ha.trans hs.1)
    have hi : IntervalIntegrable (fun s => D*‖F s‖) volume a t :=
      (continuousOn_const.mul hct).intervalIntegrable_of_Icc ht.1
    have hb : ∀ᵐ s : ℝ ∂volume,s∈Ioc a t →
        ‖generator (V s) E*F s‖≤D*‖F s‖ := by
      filter_upwards [hV'] with s hvs hs
      have hgen : ‖generator (V s) E‖≤D :=
        (generator_euclidean_norm_le (V s) E).trans
          (by dsimp [D]; linarith [hvs (ha.trans_lt hs.1)])
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hgen (norm_nonneg _))
    have hn := intervalIntegral.norm_integral_le_of_norm_le ht.1 hb hi
    rw [intervalIntegral.integral_const_mul] at hn
    have heq := transfer_relative_integral_eq V E a t ha ht.1
    change F t=1+∫ s in a..t,generator (V s) E*F s at heq
    rw [heq]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hh := Continuum.norm_le_exp_of_integral_ineq_on_Icc F a b 1 D hab
    (hcont.mono (fun _ hs => ha.trans hs.1)) (by norm_num) hD hineq b ⟨hab,le_rfl⟩
  simpa only [one_mul,F,D] using hh

theorem relative_euclidean_norm_le_exp_abs
    (V : Continuum.BoundedRealPotential) (E M R x y : ℝ)
    (hM : 0≤M) (hR : 0≤R)
    (hV : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0:ℝ)),|V s|≤M)
    (hE : |E|≤R) (hx : 0≤x) (hy : 0≤y) :
    ‖transfer V E x*(transfer V E y)⁻¹‖≤Real.exp ((1+M+R)*|x-y|) := by
  by_cases hyx : y≤x
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact relative_euclidean_norm_le_exp V E M R y x hM hR hV hE hy hyx
  · have hxy := le_of_not_ge hyx
    have hdet : (transfer V E y*(transfer V E x)⁻¹).det=1 := by
      rw [Matrix.det_mul,Matrix.det_nonsing_inv,transfer_det V E y hy,transfer_det V E x hx]
      simp
    have hinv : (transfer V E y*(transfer V E x)⁻¹)⁻¹=
        transfer V E x*(transfer V E y)⁻¹ := by
      rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _
        (by rw [transfer_det V E x hx]; exact isUnit_one)]
    rw [← hinv,Transfer.norm_inverse_of_det_one _ hdet,abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h := relative_euclidean_norm_le_exp V E M R x y hM hR hV hE hx hxy
    simpa only [neg_sub] using h

/-- The pointwise spatial comparison on a unit interval, with the exact
displayed factor `exp (2D)` and `D = 1 + M + R`. -/
theorem transfer_sq_le_exp_mul_on_unit_interval
    (V : Continuum.BoundedRealPotential) (E M R x y : ℝ)
    (hM : 0≤M) (hR : 0≤R)
    (hV : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0:ℝ)),|V s|≤M)
    (hE : |E|≤R) (hx : 0≤x) (hy : y∈Icc x (x+1)) :
    ‖transfer V E x‖^2≤Real.exp (2*(1+M+R))*‖transfer V E y‖^2 := by
  have hD : 0≤1+M+R := by linarith
  have hd : |x-y|≤1 := by rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]; linarith [hy.2]
  have hg := relative_euclidean_norm_le_exp_abs V E M R x y hM hR hV hE hx (hx.trans hy.1)
  have hbound : ‖transfer V E x*(transfer V E y)⁻¹‖≤Real.exp (1+M+R) :=
    hg.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hid : (transfer V E x*(transfer V E y)⁻¹)*transfer V E y=transfer V E x := by
    rw [mul_assoc,Matrix.nonsing_inv_mul _
      (by rw [transfer_det V E y (hx.trans hy.1)]; exact isUnit_one),mul_one]
  have hn : ‖transfer V E x‖≤Real.exp (1+M+R)*‖transfer V E y‖ := by
    rw [← hid]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr hn
  rw [mul_pow] at hs
  have hexp : Real.exp (1+M+R)^2=Real.exp (2*(1+M+R)) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  rwa [hexp] at hs

/-- The continuum comparison displayed in the proof of source Lemma2.2. -/
theorem transfer_sq_le_exp_mul_unit_integral
    (V : Continuum.BoundedRealPotential) (E M R x : ℝ)
    (hM : 0≤M) (hR : 0≤R)
    (hV : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0:ℝ)),|V s|≤M)
    (hE : |E|≤R) (hx : 0≤x) :
    ‖transfer V E x‖^2≤Real.exp (2*(1+M+R))*(∫ y in x..x+1,‖transfer V E y‖^2) := by
  have hle : x≤x+1 := by linarith
  have hc : ContinuousOn (fun y => ‖transfer V E y‖^2) (Icc x (x+1)) :=
    ((transfer_euclidean_continuousOn V E).norm.pow 2).mono (fun _ hs => hx.trans hs.1)
  have hi : IntervalIntegrable (fun y => Real.exp (2*(1+M+R))*‖transfer V E y‖^2)
      volume x (x+1) := (continuousOn_const.mul hc).intervalIntegrable_of_Icc hle
  have hconst : IntervalIntegrable (fun _ : ℝ => ‖transfer V E x‖^2) volume x (x+1) :=
    intervalIntegrable_const
  have hh := intervalIntegral.integral_mono_on hle hconst hi
    (fun y hy => transfer_sq_le_exp_mul_on_unit_interval V E M R x y hM hR hV hE hx hy)
  simpa only [intervalIntegral.integral_const,add_sub_cancel_left,one_smul,
    intervalIntegral.integral_const_mul] using hh

/-- The literal spatial essential supremum `‖V‖∞` on the open half-line. -/
def potentialEssentialNorm (V : Continuum.BoundedRealPotential) : ℝ :=
  (eLpNormEssSup (fun s => V s) Continuum.halfLineMeasure).toReal

theorem potentialEssentialNorm_ae_bound (V : Continuum.BoundedRealPotential) :
    ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0:ℝ)),|V s|≤potentialEssentialNorm V := by
  have hfin : eLpNormEssSup (fun s => V s) Continuum.halfLineMeasure<∞ :=
    eLpNormEssSup_lt_top_of_ae_bound
      (V.ae_abs_le.mono (fun s hs => by simpa only [Real.norm_eq_abs] using hs))
  change ∀ᵐ s : ℝ ∂Continuum.halfLineMeasure,|V s|≤potentialEssentialNorm V
  filter_upwards [ae_le_eLpNormEssSup (f:=fun s => V s) (μ:=Continuum.halfLineMeasure)] with s hs
  have h := ENNReal.toReal_mono hfin.ne hs
  simpa only [toReal_enorm,Real.norm_eq_abs,potentialEssentialNorm] using h

theorem source_relative_gronwall (V : Continuum.BoundedRealPotential)
    (E R x y : ℝ) (hR : 0≤R) (hE : |E|≤R) (hx : 0≤x) (hy : 0≤y) :
    ‖transfer V E x*(transfer V E y)⁻¹‖≤
      Real.exp ((1+potentialEssentialNorm V+R)*|x-y|) :=
  relative_euclidean_norm_le_exp_abs V E (potentialEssentialNorm V) R x y
    ENNReal.toReal_nonneg hR (potentialEssentialNorm_ae_bound V) hE hx hy

theorem source_unit_interval_comparison (V : Continuum.BoundedRealPotential)
    (E R x : ℝ) (hR : 0≤R) (hE : |E|≤R) (hx : 0≤x) :
    ‖transfer V E x‖^2≤Real.exp (2*(1+potentialEssentialNorm V+R))*
      (∫ y in x..x+1,‖transfer V E y‖^2) :=
  transfer_sq_le_exp_mul_unit_integral V E (potentialEssentialNorm V) R x
    ENNReal.toReal_nonneg hR (potentialEssentialNorm_ae_bound V) hE hx

end ACInstability.GeneralTransfer
