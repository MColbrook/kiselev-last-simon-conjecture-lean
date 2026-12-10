/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.RepresentativeIntegral
public import Mathlib.Analysis.Normed.Operator.Prod

/-! The genuine bounded measurable first-order companion system on a
product Banach space, with explicit coefficient bounds. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory

namespace ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def secondOrderCoefficient (v : ℝ) (B : H→L[ℝ]H) : (H×H)→L[ℝ](H×H) :=
  (ContinuousLinearMap.snd ℝ H H).prod
    (v • ContinuousLinearMap.fst ℝ H H-B.comp (ContinuousLinearMap.fst ℝ H H))

@[simp] theorem secondOrderCoefficient_apply (v : ℝ) (B : H→L[ℝ]H) (u : H×H) :
    secondOrderCoefficient v B u=(u.2,v • u.1-B u.1) := rfl

theorem secondOrderCoefficient_continuous (B : H→L[ℝ]H) :
    Continuous (fun v : ℝ => secondOrderCoefficient v B) := by
  unfold secondOrderCoefficient
  have hc : Continuous (fun v : ℝ =>
      (ContinuousLinearMap.snd ℝ H H,
        v • ContinuousLinearMap.fst ℝ H H-B.comp (ContinuousLinearMap.fst ℝ H H))) := by
    fun_prop
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp hc

theorem secondOrderCoefficient_norm_le (v : ℝ) (B : H→L[ℝ]H) :
    ‖secondOrderCoefficient v B‖≤1+|v|+‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [secondOrderCoefficient_apply,Prod.norm_def]
  apply max_le
  · exact (norm_snd_le u).trans
      ((le_mul_of_one_le_left (norm_nonneg u)
        (by linarith [abs_nonneg v,norm_nonneg B] : 1≤1+|v|+‖B‖)))
  · calc
      _≤‖v • u.1‖+‖B u.1‖ := norm_sub_le _ _
      _≤|v| * ‖u.1‖+‖B‖*‖u.1‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add le_rfl (B.le_opNorm _)
      _=(|v|+‖B‖)*‖u.1‖ := by ring
      _≤(|v|+‖B‖)*‖u‖ := mul_le_mul_of_nonneg_left (norm_fst_le u) (by positivity)
      _≤(1+|v|+‖B‖)*‖u‖ := by nlinarith [norm_nonneg u]

theorem secondOrderCoefficient_aestronglyMeasurable (V : BoundedRealPotential)
    (B : H→L[ℝ]H) :
    AEStronglyMeasurable (fun t : ℝ => secondOrderCoefficient (V t) B)
      (volume.restrict (Ici (0:ℝ))) :=
  ((secondOrderCoefficient_continuous B).comp_aestronglyMeasurable
    V.measurable.aestronglyMeasurable).restrict

theorem secondOrderCoefficient_ae_bound (V : BoundedRealPotential) (B : H→L[ℝ]H) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ici (0:ℝ)),
      ‖secondOrderCoefficient (V t) B‖≤1+(V.bound:ℝ)+|V 0|+‖B‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  apply (secondOrderCoefficient_norm_le (V t) B).trans
  have hb : |V t|≤(V.bound:ℝ)+|V 0| := by
    rcases eq_or_lt_of_le ht with h | h
    · subst t
      exact le_add_of_nonneg_left V.bound.property
    · exact (V.abs_le t h).trans (le_add_of_nonneg_right (abs_nonneg _))
  linarith
end ACInstability.Continuum
