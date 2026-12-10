module
public import ACInstability.Floquet.L2Cells
public import ACInstability.Floquet.ForcedGronwall

/-! The canonical value/derivative state of an actual global H² vector
satisfies a Banach-valued forced integral equation. Its source is precisely
the L² residual of the self-adjoint differential operator. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace ACInstability.Floquet.WholeLine

theorem secondDerivative_residual_ae (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) :
    (fun t => (h2SecondDerivative u) t)=ᵐ[volume]
      (fun t => ((V t:ℂ)-(E:ℂ))*value (h2ToH1 u) t-residual V E u t) := by
  have hs := Lp.coeFn_sub (V.operator u-(E:ℂ) • (u:WholeLineL2)) (residual V E u)
  filter_upwards [hs,Lp.coeFn_sub (V.operator u) ((E:ℂ) • (u:WholeLineL2)),
    Lp.coeFn_smul (E:ℂ) (u:WholeLineL2),V.coeFn_operator u,value_ae (h2ToH1 u)]
    with t hs ht hm hv hu
  rw [secondDerivative_eq_residual V E u,hs]
  change (V.operator u-(E:ℂ) • (u:WholeLineL2)) t-residual V E u t=_
  rw [ht]
  change V.operator u t-((E:ℂ) • (u:WholeLineL2)) t-residual V E u t=_
  rw [hm,hv]
  change (V t:ℂ)*(u:WholeLineL2) t-(E:ℂ)*(u:WholeLineL2) t-residual V E u t=_
  change value (h2ToH1 u) t=(u:WholeLineL2) t at hu
  rw [← hu]
  ring

def canonicalState (u : sobolevH2) (t : ℝ) : ℂ × ℂ :=
  (value (h2ToH1 u) t,derivativeValue u t)

def stateDerivative (u : sobolevH2) (t : ℝ) : ℂ × ℂ :=
  (derivativeValue u t,h2SecondDerivative u t)

theorem canonicalState_continuous (u : sobolevH2) : Continuous (canonicalState u) :=
  (value_continuous (h2ToH1 u)).prodMk (value_continuous (h2FirstDerivative u))

theorem stateDerivative_intervalIntegrable (u : sobolevH2) (x y : ℝ) :
    IntervalIntegrable (stateDerivative u) volume x y := by
  have hG : IntervalIntegrable (derivativeValue u) volume x y :=
    (value_continuous (h2FirstDerivative u)).intervalIntegrable x y
  have hD := wholeLineL2_intervalIntegrable (h2SecondDerivative u) x y
  exact ⟨hG.1.prodMk hD.1,hG.2.prodMk hD.2⟩

theorem canonicalState_integral (u : sobolevH2) (x y : ℝ) (hxy : x≤y) :
    canonicalState u y=canonicalState u x+∫ t in x..y,stateDerivative u t := by
  have hi := stateDerivative_intervalIntegrable u x y
  have hF := value_h2_integral u x y hxy
  have hG := value_ftc (h2FirstDerivative u) x y hxy
  apply Prod.ext
  · have hh := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi
    change (∫ t in x..y,derivativeValue u t)=(∫ t in x..y,stateDerivative u t).1 at hh
    change value (h2ToH1 u) y=value (h2ToH1 u) x+(∫ t in x..y,stateDerivative u t).1
    rw [← hh]
    exact (sub_eq_iff_eq_add.mp hF).trans (add_comm _ _)
  · have hh := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
    change (∫ t in x..y,h2SecondDerivative u t)=(∫ t in x..y,stateDerivative u t).2 at hh
    change derivativeValue u y=derivativeValue u x+(∫ t in x..y,stateDerivative u t).2
    rw [← hh]
    exact (sub_eq_iff_eq_add.mp hG).trans (add_comm _ _)

def stateCoefficientBound (V : BoundedRealPotential) (E : ℝ) : ℝ :=
  1+(V.bound:ℝ)+|E|

theorem stateCoefficientBound_pos (V : BoundedRealPotential) (E : ℝ) :
    0<stateCoefficientBound V E := by
  unfold stateCoefficientBound
  positivity

theorem stateDerivative_norm_bound_ae (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) :
    ∀ᵐ t : ℝ,‖stateDerivative u t‖≤
      stateCoefficientBound V E*‖canonicalState u t‖+‖residual V E u t‖ := by
  filter_upwards [secondDerivative_residual_ae V E u] with t ht
  have hc : ‖(V t:ℂ)-(E:ℂ)‖≤(V.bound:ℝ)+|E| := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (V.abs_le t) le_rfl)
  have hF : ‖value (h2ToH1 u) t‖≤‖canonicalState u t‖ := norm_fst_le (canonicalState u t)
  have hG : ‖derivativeValue u t‖≤‖canonicalState u t‖ := norm_snd_le (canonicalState u t)
  change max ‖derivativeValue u t‖ ‖h2SecondDerivative u t‖≤_
  apply max_le
  · have hM : 1≤stateCoefficientBound V E := by
      unfold stateCoefficientBound
      exact (le_add_of_nonneg_right (show (0:ℝ)≤(V.bound:ℝ) from V.bound.property)).trans
        (le_add_of_nonneg_right (abs_nonneg E))
    nlinarith [norm_nonneg (canonicalState u t),norm_nonneg (residual V E u t)]
  · rw [ht]
    calc
      _≤‖((V t:ℂ)-(E:ℂ))*value (h2ToH1 u) t‖+‖residual V E u t‖ := norm_sub_le _ _
      _≤((V.bound:ℝ)+|E|)*‖canonicalState u t‖+‖residual V E u t‖ := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul hc hF (norm_nonneg _) (by positivity)) le_rfl
      _≤_ := by unfold stateCoefficientBound; nlinarith [norm_nonneg (canonicalState u t)]

theorem shifted_state_integral (u : sobolevH2) (a t : ℝ) (ht : 0≤t) :
    canonicalState u (a+t)=canonicalState u a+∫ s in (0:ℝ)..t,stateDerivative u (a+s) := by
  have hh := canonicalState_integral u a (a+t) (by linarith)
  rw [intervalIntegral.integral_comp_add_left (f:=stateDerivative u) a,add_zero]
  exact hh

theorem state_cell_reconstruction (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (a L : ℝ) (hL : 0<L) :
    (∫ t in a..a+L,‖canonicalState u t‖^2)≤
      2*L*Real.exp (2*stateCoefficientBound V E*L)*
        (‖canonicalState u a‖^2+L*(∫ t in a..a+L,‖residual V E u t‖^2)) := by
  let W := fun s => canonicalState u (a+s)
  let K := fun s => stateDerivative u (a+s)
  let R := fun s => ‖residual V E u (a+s)‖
  have hRi : IntervalIntegrable R volume 0 L := by
    simpa only [R,sub_self,add_sub_cancel_left] using
      (wholeLineL2_norm_intervalIntegrable (residual V E u) a (a+L)).comp_add_left a
  have hRi2 : IntervalIntegrable (fun s => R s^2) volume 0 L := by
    simpa only [R,sub_self,add_sub_cancel_left] using
      (wholeLineL2_norm_sq_intervalIntegrable (residual V E u) a (a+L)).comp_add_left a
  have hW : ContinuousOn W (Icc 0 L) :=
    ((canonicalState_continuous u).comp (continuous_const.add continuous_id)).continuousOn
  have heq (t : ℝ) (ht : t∈Icc (0:ℝ) L) : W t=W 0+∫ s in (0:ℝ)..t,K s := by
    simpa only [W,K,add_zero] using shifted_state_integral u a t ht.1
  have hae : ∀ᵐ s : ℝ,‖K s‖≤stateCoefficientBound V E*‖W s‖+R s := by
    exact (measurePreserving_add_left volume a).quasiMeasurePreserving.ae
      (stateDerivative_norm_bound_ae V E u)
  have hh := Floquet.forced_cell_squared_integral_le W K R (stateCoefficientBound V E) L
    (stateCoefficientBound_pos V E).le hL (fun s => norm_nonneg _) hRi hRi2 hW heq
    (hae.mono (fun s hs _ => hs))
  dsimp only [W,R] at hh
  rw [intervalIntegral.integral_comp_add_left (f:=fun t => ‖canonicalState u t‖^2) a,
    intervalIntegral.integral_comp_add_left (f:=fun t => ‖residual V E u t‖^2) a,add_zero] at hh
  exact hh

end ACInstability.Floquet.WholeLine
