module
public import ACInstability.Continuum.Observability

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Topology
namespace ACInstability.Continuum

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem second_order_volterra_on_cell (A : H →L[ℝ] H) (F G : ℝ → H)
    (hFc : ContinuousOn F (Icc (0:ℝ) 1)) (hGc : ContinuousOn G (Icc (0:ℝ) 1))
    (hF : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt F (G s) s)
    (hG : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt G (A (F s)) s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    F t-F 0-t • G 0=∫ s in (0:ℝ)..t, (t-s) • A (F s) := by
  let J : ℝ → H := fun s => (t-s) • G s+F s
  have hsub : Icc (0:ℝ) t⊆Icc (0:ℝ) 1 := by
    intro s hs
    exact ⟨hs.1,hs.2.trans ht.2⟩
  have hJ (s : ℝ) (hs : s∈Ioo (0:ℝ) t) :
      HasDerivAt J ((t-s) • A (F s)) s := by
    have hs' : s∈Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hh := (((hasDerivAt_const s t).sub (hasDerivAt_id s)).smul
      (hG s hs')).add (hF s hs')
    have heq : (((fun _ : ℝ => t)-(id : ℝ → ℝ)) s) • A (F s)+
        (0-1:ℝ) • G s+G s=(t-s) • A (F s) := by
      simp only [Pi.sub_apply,id_eq]
      module
    exact (hh.congr_deriv heq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun u => rfl))
  have hcJ : ContinuousOn J (Icc (0:ℝ) t) :=
    ((continuous_const.sub continuous_id).continuousOn.smul (hGc.mono hsub)).add (hFc.mono hsub)
  have hkernel : ContinuousOn (fun s => (t-s) • A (F s)) (Icc (0:ℝ) t) :=
    ((continuous_const.sub continuous_id).continuousOn.smul
      (A.continuous.comp_continuousOn hFc)).mono hsub
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcJ hJ
    (hkernel.intervalIntegrable_of_Icc ht.1)
  dsimp [J] at hh
  simp only [sub_self,zero_smul,zero_add,sub_zero] at hh
  rw [hh]
  module

theorem second_order_remainder_bound_on_cell (A : H →L[ℝ] H) (F G : ℝ → H)
    (hFc : ContinuousOn F (Icc (0:ℝ) 1)) (hGc : ContinuousOn G (Icc (0:ℝ) 1))
    (hF : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt F (G s) s)
    (hG : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt G (A (F s)) s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ‖F t-F 0-t • G 0‖≤‖A‖*(∫ s in (0:ℝ)..1, ‖F s‖) := by
  rw [second_order_volterra_on_cell A F G hFc hGc hF hG t ht]
  have hnorm : IntervalIntegrable (fun s => ‖F s‖) volume 0 1 :=
    hFc.norm.intervalIntegrable_of_Icc (by norm_num)
  have hpart : IntervalIntegrable (fun s => ‖A‖*‖F s‖) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    apply ContinuousOn.mono (continuousOn_const.mul hFc.norm)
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

/-- Observation at a cell endpoint needs the ODE only in the open cell.
It therefore applies to the actual right-continuous step potentials. -/
theorem unit_cell_observability_on_cell (A : H →L[ℝ] H) (F G : ℝ → H)
    (hFc : ContinuousOn F (Icc (0:ℝ) 1)) (hGc : ContinuousOn G (Icc (0:ℝ) 1))
    (hF : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt F (G s) s)
    (hG : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt G (A (F s)) s) :
    ‖F 0‖^2+‖G 0‖^2≤512*(1+‖A‖)^2*(∫ s in (0:ℝ)..1, ‖F s‖^2) :=
  unit_cell_observability_of_remainder (F 0) (G 0) F ‖A‖ (norm_nonneg A) hFc
    (fun s hs => second_order_remainder_bound_on_cell A F G hFc hGc hF hG s hs)
end ACInstability.Continuum
