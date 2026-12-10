module
public import ACInstability.Floquet.ForcedState

/-! Quantitative difference between an actual H² state and a homogeneous
state with the same initial data. The homogeneous IVP premises in this
supporting lemma are discharged by the canonical measurable transfer in
the periodic operator application. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace ACInstability.Floquet.WholeLine

theorem state_compare_endpoint_sq_le (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (a L : ℝ) (hL : 0<L) (H J : ℝ → ℂ × ℂ)
    (hH : ContinuousOn H (Icc 0 L))
    (hJi : ∀ t∈Icc (0:ℝ) L,IntervalIntegrable J volume 0 t)
    (hH0 : H 0=canonicalState u a)
    (hHivp : ∀ t∈Icc (0:ℝ) L,H t=H 0+∫ s in (0:ℝ)..t,J s)
    (hJ : ∀ t∈Icc (0:ℝ) L,J t=( (H t).2,((V (a+t):ℂ)-(E:ℂ))*(H t).1 )) :
    ‖canonicalState u (a+L)-H L‖^2≤
      L*Real.exp (2*stateCoefficientBound V E*L)*
        (∫ t in a..a+L,‖residual V E u t‖^2) := by
  let W := fun s => canonicalState u (a+s)-H s
  let K := fun s => stateDerivative u (a+s)-J s
  let R := fun s => ‖residual V E u (a+s)‖
  have hRi : IntervalIntegrable R volume 0 L := by
    simpa only [R,sub_self,add_sub_cancel_left] using
      (wholeLineL2_norm_intervalIntegrable (residual V E u) a (a+L)).comp_add_left a
  have hRi2 : IntervalIntegrable (fun s => R s^2) volume 0 L := by
    simpa only [R,sub_self,add_sub_cancel_left] using
      (wholeLineL2_norm_sq_intervalIntegrable (residual V E u) a (a+L)).comp_add_left a
  have hW : ContinuousOn W (Icc 0 L) :=
    ((canonicalState_continuous u).comp (continuous_const.add continuous_id)).continuousOn.sub hH
  have hW0 : W 0=0 := by simp only [W,add_zero,hH0,sub_self]
  have heq (t : ℝ) (ht : t∈Icc (0:ℝ) L) : W t=W 0+∫ s in (0:ℝ)..t,K s := by
    have hki : IntervalIntegrable (fun s => stateDerivative u (a+s)) volume 0 t := by
      simpa only [sub_self,add_sub_cancel_left] using
        (stateDerivative_intervalIntegrable u a (a+t)).comp_add_left a
    have hi := intervalIntegral.integral_sub hki (hJi t ht)
    dsimp only [W,K]
    rw [hi,shifted_state_integral u a t ht.1,hHivp t ht,add_zero]
    abel
  have hshift := (measurePreserving_add_left volume a).quasiMeasurePreserving.ae
    (secondDerivative_residual_ae V E u)
  have hK : ∀ᵐ s : ℝ,s∈Ioc (0:ℝ) L →
      ‖K s‖≤stateCoefficientBound V E*‖W s‖+R s := by
    filter_upwards [hshift] with s hs hsl
    have hJ' := hJ s ⟨hsl.1.le,hsl.2⟩
    have hc : ‖(V (a+s):ℂ)-(E:ℂ)‖≤(V.bound:ℝ)+|E| := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (V.abs_le _) le_rfl)
    have hF : ‖(W s).1‖≤‖W s‖ := norm_fst_le _
    have hG : ‖(W s).2‖≤‖W s‖ := norm_snd_le _
    have hfst : (K s).1=(W s).2 := by
      simp only [K,W,stateDerivative,canonicalState,hJ',Prod.fst_sub,Prod.snd_sub]
    have hsnd : (K s).2=((V (a+s):ℂ)-(E:ℂ))*(W s).1-residual V E u (a+s) := by
      change h2SecondDerivative u (a+s)-(J s).2=_
      rw [hJ',hs]
      change ((V (a+s):ℂ)-(E:ℂ))*value (h2ToH1 u) (a+s)-residual V E u (a+s)-
        ((V (a+s):ℂ)-(E:ℂ))*(H s).1=_
      change _=((V (a+s):ℂ)-(E:ℂ))*(value (h2ToH1 u) (a+s)-(H s).1)-residual V E u (a+s)
      ring
    rw [Prod.norm_def,hfst,hsnd]
    apply max_le
    · have hM : 1≤stateCoefficientBound V E := by
        unfold stateCoefficientBound
        exact (le_add_of_nonneg_right (show (0:ℝ)≤(V.bound:ℝ) from V.bound.property)).trans
          (le_add_of_nonneg_right (abs_nonneg E))
      nlinarith [norm_nonneg (W s),norm_nonneg (residual V E u (a+s))]
    · calc
        _≤‖((V (a+s):ℂ)-(E:ℂ))*(W s).1‖+‖residual V E u (a+s)‖ := norm_sub_le _ _
        _≤((V.bound:ℝ)+|E|)*‖W s‖+‖residual V E u (a+s)‖ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hc hF (norm_nonneg _) (by positivity)) le_rfl
        _≤_ := by dsimp only [R]; unfold stateCoefficientBound; nlinarith [norm_nonneg (W s)]
  have hh := Floquet.forced_zero_endpoint_sq_le W K R (stateCoefficientBound V E) L
    (stateCoefficientBound_pos V E).le hL (fun s => norm_nonneg _) hRi hRi2 hW hW0 heq hK
  dsimp only [W,R] at hh
  rw [intervalIntegral.integral_comp_add_left (f:=fun t => ‖residual V E u t‖^2) a,add_zero] at hh
  exact hh

end ACInstability.Floquet.WholeLine
