module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Passing from pointwise derivatives to the operator-norm derivative of
evaluation functionals. Continuity of the candidate derivative is in the
actual operator norm; pointwise differentiation alone is not used as a
substitute for this hypothesis. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace ACInstability.Continuum

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
variable [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y]

/-- FTC upgrades pointwise derivatives to a genuine derivative in operator
norm on the interior of a closed interval. -/
theorem hasDerivAt_operator_of_apply
    (E G : ℝ → X →L[𝕜] Y) (a b t : ℝ)
    (hG : ContinuousOn G (Icc a b))
    (hE : ∀ s∈Icc a b, ∀ u : X, HasDerivAt (fun r => E r u) (G s u) s)
    (ht : t∈Ioo a b) : HasDerivAt E (G t) t := by
  let H : ℝ → X →L[𝕜] Y := fun x => E a+∫ s in a..x, G s
  have hsub (x : ℝ) (hx : x∈Icc a b) : uIcc a x⊆Icc a b := by
    rw [uIcc_of_le hx.1]
    intro s hs
    exact ⟨hs.1,hs.2.trans hx.2⟩
  have hint (x : ℝ) (hx : x∈Icc a b) : IntervalIntegrable G volume a x :=
    (hG.mono (hsub x hx)).intervalIntegrable
  have hEq (x : ℝ) (hx : x∈Icc a b) : E x=H x := by
    ext u
    have hcont : ContinuousOn (fun s => G s u) (uIcc a x) :=
      ((ContinuousLinearMap.apply 𝕜 Y u).continuous.comp_continuousOn hG).mono (hsub x hx)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hE s (hsub x hx hs) u) hcont.intervalIntegrable
    change E x u=E a u+(∫ s in a..x, G s) u
    rw [ContinuousLinearMap.intervalIntegral_apply (hint x hx),hh]
    abel
  have hmeas : StronglyMeasurableAtFilter G (nhds t) (volume : Measure ℝ) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hG.mono Ioo_subset_Icc_self) t ht
  have hc : ContinuousAt G t := hG.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hi := intervalIntegral.integral_hasDerivAt_right (hint t ⟨ht.1.le,ht.2.le⟩) hmeas hc
  have hh := (hasDerivAt_const t (E a)).add hi
  have hh' := hh.congr_deriv (zero_add (G t))
  have hH : HasDerivAt H (G t) t := hh'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun x => rfl))
  apply hH.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
  exact hEq x hx
end ACInstability.Continuum
