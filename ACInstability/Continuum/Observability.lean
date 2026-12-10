module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Uniform unit-cell observability for a genuine Banach-valued second-order
ODE. The estimate will be applied to spectral-band evaluation vectors. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Topology
namespace ACInstability.Continuum

theorem unit_interval_integral_sq_le_integral_sq (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ t in (0:ℝ)..1, g t)^2≤∫ t in (0:ℝ)..1, (g t)^2 := by
  let I := ∫ t in (0:ℝ)..1, g t
  have hi := hg.intervalIntegrable_of_Icc (μ:=volume) (by norm_num : (0:ℝ)≤1)
  have hi2 : IntervalIntegrable (fun t => (g t)^2) volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc (μ:=volume) (by norm_num : (0:ℝ)≤1)
  have hp (t : ℝ) : (g t-I)^2=(g t)^2-(2*I)*g t+I^2 := by ring
  have hn := intervalIntegral.integral_nonneg (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (fun t ht => sq_nonneg (g t-I))
  have heq : (∫ t in (0:ℝ)..1, (g t-I)^2)=(∫ t in (0:ℝ)..1, (g t)^2)-I^2 := by
    simp_rw [hp]
    rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul (2*I))) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.const_mul (2*I)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    change (∫ t in (0:ℝ)..1, (g t)^2)-2*I*I+(1-0)*I^2 = _
    ring
  rw [heq] at hn
  dsimp [I] at hn ⊢
  linarith

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem affine_unit_moments (a b : H) :
    (∫ t in (0:ℝ)..1, a+t • b)=a+(1/2:ℝ) • b ∧
      (∫ t in (0:ℝ)..1, t • (a+t • b))=(1/2:ℝ) • a+(1/3:ℝ) • b := by
  have hca : Continuous (fun t : ℝ => t • a) := continuous_id.smul continuous_const
  have hcb : Continuous (fun t : ℝ => t • b) := continuous_id.smul continuous_const
  have hc2b : Continuous (fun t : ℝ => (t^2) • b) :=
    (continuous_id.pow 2).smul continuous_const
  constructor
  · rw [intervalIntegral.integral_add intervalIntegrable_const
      (hcb.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_smul_const,
      integral_id]
    norm_num
  · have heq : (fun t : ℝ => t • (a+t • b))=(fun t : ℝ => t • a+(t^2) • b) := by
      funext t
      module
    rw [heq,intervalIntegral.integral_add
      (hca.intervalIntegrable _ _) (hc2b.intervalIntegrable _ _),
      intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,
      integral_id,integral_pow]
    norm_num

theorem initial_state_bound_of_affine_moments (a b : H) (L : ℝ) (hL : 0≤L)
    (h0 : ‖∫ t in (0:ℝ)..1, a+t • b‖≤L)
    (h1 : ‖∫ t in (0:ℝ)..1, t • (a+t • b)‖≤L) :
    ‖a‖^2+‖b‖^2≤424*L^2 := by
  let m0 := ∫ t in (0:ℝ)..1, a+t • b
  let m1 := ∫ t in (0:ℝ)..1, t • (a+t • b)
  have hm := affine_unit_moments a b
  have ha : a=(4:ℝ) • m0-(6:ℝ) • m1 := by
    dsimp [m0,m1]
    rw [hm.1,hm.2]
    module
  have hb : b=(-6:ℝ) • m0+(12:ℝ) • m1 := by
    dsimp [m0,m1]
    rw [hm.1,hm.2]
    module
  have ha' : ‖a‖≤10*L := by
    rw [ha]
    have hh := norm_sub_le ((4:ℝ) • m0) ((6:ℝ) • m1)
    norm_num [norm_smul,Real.norm_eq_abs] at hh
    dsimp [m0,m1] at hh
    linarith
  have hb' : ‖b‖≤18*L := by
    rw [hb]
    have hh := norm_add_le ((-6:ℝ) • m0) ((12:ℝ) • m1)
    rw [norm_smul,norm_smul] at hh
    norm_num only [Real.norm_eq_abs] at hh
    dsimp [m0,m1] at ⊢
    dsimp [m0,m1] at hh
    linarith
  have hsa := pow_le_pow_left₀ (norm_nonneg a) ha' 2
  have hsb := pow_le_pow_left₀ (norm_nonneg b) hb' 2
  nlinarith

theorem second_order_volterra (A : H →L[ℝ] H) (F G : ℝ → H)
    (hF : ∀ s∈Icc (0:ℝ) 1, HasDerivAt F (G s) s)
    (hG : ∀ s∈Icc (0:ℝ) 1, HasDerivAt G (A (F s)) s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    F t-F 0-t • G 0=∫ s in (0:ℝ)..t, (t-s) • A (F s) := by
  let J : ℝ → H := fun s => (t-s) • G s+F s
  have hsub : uIcc (0:ℝ) t⊆Icc (0:ℝ) 1 := by
    rw [uIcc_of_le ht.1]
    intro s hs
    exact ⟨hs.1,hs.2.trans ht.2⟩
  have hJ (s : ℝ) (hs : s∈uIcc (0:ℝ) t) :
      HasDerivAt J ((t-s) • A (F s)) s := by
    have hh := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).smul
      (hG s (hsub hs))).add (hF s (hsub hs))
    have heq : (((fun _ : ℝ => t)-(id : ℝ → ℝ)) s) • A (F s)+(0-1:ℝ) • G s+G s=(t-s) • A (F s) := by
      simp only [Pi.sub_apply,id_eq]
      module
    have hh' := hh.congr_deriv heq
    apply hh'.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun u => rfl)
  have hc : ContinuousOn F (Icc (0:ℝ) 1) :=
    fun s hs => (hF s hs).continuousAt.continuousWithinAt
  have hkernel : ContinuousOn (fun s => (t-s) • A (F s)) (uIcc (0:ℝ) t) :=
    ((continuous_const.sub continuous_id).continuousOn.smul
      (A.continuous.comp_continuousOn hc)).mono hsub
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hJ hkernel.intervalIntegrable
  dsimp [J] at hh
  simp only [sub_self,zero_smul,zero_add,sub_zero] at hh
  rw [hh]
  module

theorem second_order_remainder_bound (A : H →L[ℝ] H) (F G : ℝ → H)
    (hF : ∀ s∈Icc (0:ℝ) 1, HasDerivAt F (G s) s)
    (hG : ∀ s∈Icc (0:ℝ) 1, HasDerivAt G (A (F s)) s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ‖F t-F 0-t • G 0‖≤‖A‖*(∫ s in (0:ℝ)..1, ‖F s‖) := by
  rw [second_order_volterra A F G hF hG t ht]
  have hc : ContinuousOn F (Icc (0:ℝ) 1) :=
    fun s hs => (hF s hs).continuousAt.continuousWithinAt
  have hnorm : IntervalIntegrable (fun s => ‖F s‖) volume 0 1 :=
    hc.norm.intervalIntegrable_of_Icc (by norm_num)
  have hpart : IntervalIntegrable (fun s => ‖A‖*‖F s‖) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    apply ContinuousOn.mono (continuousOn_const.mul hc.norm)
    intro s hs
    exact ⟨hs.1,hs.2.trans ht.2⟩
  have hpt (s : ℝ) (hs : s∈Ioc (0:ℝ) t) : ‖(t-s) • A (F s)‖≤‖A‖*‖F s‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    calc
      (t-s)*‖A (F s)‖≤1*‖A (F s)‖ :=
        mul_le_mul_of_nonneg_right (by linarith [ht.2,hs.1]) (norm_nonneg _)
      _ ≤ ‖A‖*‖F s‖ := by simpa only [one_mul] using A.le_opNorm (F s)
  have hh := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Filter.Eventually.of_forall hpt) hpart
  rw [intervalIntegral.integral_const_mul] at hh
  have hmono := intervalIntegral.integral_mono_interval (c:=0) (d:=1) le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun s => norm_nonneg (F s)) hnorm
  exact hh.trans (mul_le_mul_of_nonneg_left hmono (norm_nonneg A))

theorem unit_cell_observability_of_remainder (a b : H) (F : ℝ → H) (D : ℝ) (hD : 0≤D)
    (hc : ContinuousOn F (Icc (0:ℝ) 1))
    (hr : ∀ s∈Icc (0:ℝ) 1, ‖F s-a-s • b‖≤D*(∫ t in (0:ℝ)..1, ‖F t‖)) :
    ‖a‖^2+‖b‖^2≤512*(1+D)^2*(∫ s in (0:ℝ)..1, ‖F s‖^2) := by
  let I := ∫ s in (0:ℝ)..1, ‖F s‖
  let L := (1+D)*I
  have hi : IntervalIntegrable (fun s => ‖F s‖) volume 0 1 :=
    hc.norm.intervalIntegrable_of_Icc (by norm_num)
  have hI : 0≤I := intervalIntegral.integral_nonneg (by norm_num) (fun s hs => norm_nonneg _)
  have hL : 0≤L := by dsimp [L]; positivity
  have hlin (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      ‖a+s • b‖≤‖F s‖+D*I := by
    have heq : a+s • b=F s-(F s-a-s • b) := by module
    rw [heq]
    have hh := norm_sub_le (F s) (F s-a-s • b)
    have hr' := hr s hs
    dsimp [I]
    linarith
  have hmean (W : ℝ → H)
      (hW : ∀ s∈Icc (0:ℝ) 1, ‖W s‖≤‖F s‖+D*I) :
      ‖∫ s in (0:ℝ)..1, W s‖≤L := by
    have hbound : IntervalIntegrable (fun s => ‖F s‖+D*I) volume 0 1 :=
      hi.add intervalIntegrable_const
    have hh := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ)≤1)
      (Filter.Eventually.of_forall (fun s hs => hW s ⟨hs.1.le,hs.2⟩)) hbound
    have heq : (∫ s in (0:ℝ)..1, ‖F s‖+D*I)=L := by
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const]
      change I+(1-0)*(D*I)=(1+D)*I
      ring
    exact hh.trans_eq heq
  have h0 := hmean (fun s => a+s • b) hlin
  have h1 := hmean (fun s => s • (a+s • b)) (fun s hs => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using hlin s hs))
  have hstate := initial_state_bound_of_affine_moments a b L hL h0 h1
  have hvar := unit_interval_integral_sq_le_integral_sq (fun s => ‖F s‖) hc.norm
  have he : 0≤∫ s in (0:ℝ)..1, ‖F s‖^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun s hs => sq_nonneg _)
  calc
    ‖a‖^2+‖b‖^2≤424*L^2 := hstate
    _ = 424*(1+D)^2*I^2 := by dsimp [L]; ring
    _ ≤ 424*(1+D)^2*(∫ s in (0:ℝ)..1, ‖F s‖^2) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (1+D)) he]

/-- A quantitative, genuine Banach-valued unit-cell observation estimate.
It applies in particular to Hilbert-valued spectral-band evaluation vectors.
Only the actual second-order ODE is assumed, and the constant is explicit. -/
theorem unit_cell_observability (A : H →L[ℝ] H) (F G : ℝ → H)
    (hF : ∀ s∈Icc (0:ℝ) 1, HasDerivAt F (G s) s)
    (hG : ∀ s∈Icc (0:ℝ) 1, HasDerivAt G (A (F s)) s) :
    ‖F 0‖^2+‖G 0‖^2≤512*(1+‖A‖)^2*(∫ s in (0:ℝ)..1, ‖F s‖^2) := by
  exact unit_cell_observability_of_remainder (F 0) (G 0) F ‖A‖ (norm_nonneg A)
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => second_order_remainder_bound A F G hF hG s hs)
end ACInstability.Continuum
