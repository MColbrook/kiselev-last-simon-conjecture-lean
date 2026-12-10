module
public import ACInstability.Spectral.FunctionalTransfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Uniqueness for a genuine Banach-space linear equation on a closed cell.
Only continuity is required at the endpoints; the differential equation is
required in the open cell, as appropriate for step potentials. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set NormedSpace
namespace ACInstability.Continuum

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem eq_exp_of_ode_on_Icc (A : H →L[ℝ] H) (F : ℝ → H) (a b : ℝ)
    (hFc : ContinuousOn F (Icc a b))
    (hF : ∀ s∈Ioo a b, HasDerivAt F (A (F s)) s)
    (x : ℝ) (hx : x∈Icc a b) :
    F x=exp ((x-a) • A) (F a) := by
  letI : NormedAlgebra ℚ (H→L[ℝ]H) := .restrictScalars ℚ ℝ (H→L[ℝ]H)
  let G : ℝ → H := fun s => exp ((a-s) • A) (F s)
  have hGc : ContinuousOn G (Icc a x) := by
    apply ContinuousOn.clm_apply _ (hFc.mono (by intro s hs; exact ⟨hs.1,hs.2.trans hx.2⟩))
    exact ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn)
  have hG (s : ℝ) (hs : s∈Ioo a x) : HasDerivAt G 0 s := by
    have hd := (hasDerivAt_exp_smul_const A (a-s)).scomp s
      ((hasDerivAt_id s).const_sub a)
    have hh := hd.clm_apply (hF s ⟨hs.1,hs.2.trans_le hx.2⟩)
    simpa [G,ContinuousLinearMap.mul_apply] using hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hGc hG
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:H))
      MeasureTheory.volume a x)
  have hval : G x=F a := by
    apply sub_eq_zero.mp
    simpa [G] using hh.symm
  have hmul := congrArg (fun u : H => exp ((x-a) • A) u) hval
  have hneg : (a-x) • A=-((x-a) • A) := by module
  have hexp : exp ((x-a) • A)*exp ((a-x) • A)=1 := by
    rw [hneg,← exp_add_of_commute (Commute.refl ((x-a) • A)).neg_right]
    simp
  change exp ((x-a) • A) (exp ((a-x) • A) (F x))=_ at hmul
  rw [← mul_apply_eq_comp,hexp] at hmul
  simpa only [one_apply_eq_self] using hmul
end ACInstability.Continuum
