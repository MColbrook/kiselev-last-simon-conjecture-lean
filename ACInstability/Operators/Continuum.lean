/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The continuum half-line Hilbert space and bounded real potentials

`HalfLineL2` is the actual complex space `L²((0,∞))`, represented as the
Lebesgue `Lp` quotient for the restricted measure on `ℝ`. A bounded measurable
real potential acts by pointwise multiplication on this quotient. Its action,
norm bound, self-adjointness and nonnegative quadratic form are proved below.
The unbounded Dirichlet differential part is constructed in the continuum
Sobolev modules; it is not supplied as an abstract operator assumption here.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ACInstability.Continuum

/-- Lebesgue measure on the open spatial half-line. The endpoint has measure zero. -/
def halfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))

instance : IsFiniteMeasureOnCompacts halfLineMeasure := by
  unfold halfLineMeasure
  infer_instance

instance : IsLocallyFiniteMeasure halfLineMeasure := by
  unfold halfLineMeasure
  infer_instance

/-- The complex Hilbert space `L²((0,∞))`, using equality almost everywhere. -/
abbrev HalfLineL2 := Lp ℂ 2 halfLineMeasure

/-- A real measurable potential with a finite pointwise bound on the half-line.
Values on the nonpositive half-line are irrelevant to its `L²` multiplier. -/
structure BoundedRealPotential where
  toFun : ℝ → ℝ
  measurable : Measurable toFun
  bound : ℝ≥0
  abs_le : ∀ x, 0 < x → |toFun x| ≤ bound

namespace BoundedRealPotential

instance : CoeFun BoundedRealPotential (fun _ => ℝ → ℝ) := ⟨toFun⟩

theorem ae_abs_le (V : BoundedRealPotential) :
    ∀ᵐ x ∂halfLineMeasure, |V x| ≤ (V.bound : ℝ) := by
  change ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact V.abs_le x hx

/-- Multiplication by a bounded potential preserves square integrability. -/
theorem mul_memLp (V : BoundedRealPotential) (u : HalfLineL2) :
    MemLp (fun x => (V x : ℂ) * u x) 2 halfLineMeasure := by
  apply MemLp.of_le_mul (Lp.memLp u)
  · exact ((Complex.continuous_ofReal.measurable.comp V.measurable).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)
  · filter_upwards [V.ae_abs_le] with x hx
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hx (norm_nonneg (u x))

/-- The actual quotient-valued pointwise multiplication map. -/
def mulL2 (V : BoundedRealPotential) (u : HalfLineL2) : HalfLineL2 :=
  (V.mul_memLp u).toLp (fun x => (V x : ℂ) * u x)

theorem coeFn_mulL2 (V : BoundedRealPotential) (u : HalfLineL2) :
    V.mulL2 u =ᵐ[halfLineMeasure] fun x => (V x : ℂ) * u x :=
  (V.mul_memLp u).coeFn_toLp

/-- Multiplication by the potential, as a complex-linear map on the true `L²` space. -/
def mulLinear (V : BoundedRealPotential) : HalfLineL2 →ₗ[ℂ] HalfLineL2 where
  toFun := V.mulL2
  map_add' u v := by
    apply Lp.ext
    filter_upwards [V.coeFn_mulL2 (u+v), V.coeFn_mulL2 u,
      V.coeFn_mulL2 v, Lp.coeFn_add u v, Lp.coeFn_add (V.mulL2 u) (V.mulL2 v)]
      with x hsum hu hv huv hout
    simp only [hsum, hu, hv, huv, hout, Pi.add_apply, mul_add]
  map_smul' c u := by
    change V.mulL2 (c • u) = c • V.mulL2 u
    apply Lp.ext
    filter_upwards [V.coeFn_mulL2 (c • u), V.coeFn_mulL2 u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (V.mulL2 u)] with x hcu hu hcin hcout
    simp only [hcu, hu, hcin, hcout, Pi.smul_apply, smul_eq_mul]
    ring

theorem norm_mulL2_le (V : BoundedRealPotential) (u : HalfLineL2) :
    ‖V.mulL2 u‖ ≤ (V.bound : ℝ) * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [V.coeFn_mulL2 u, V.ae_abs_le] with x hxu hx
  rw [hxu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The bounded potential operator on `L²((0,∞))`, with its actual pointwise action. -/
def operator (V : BoundedRealPotential) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  V.mulLinear.mkContinuous V.bound V.norm_mulL2_le

theorem coeFn_operator (V : BoundedRealPotential) (u : HalfLineL2) :
    V.operator u =ᵐ[halfLineMeasure] fun x => (V x : ℂ) * u x :=
  V.coeFn_mulL2 u

theorem norm_operator_le (V : BoundedRealPotential) : ‖V.operator‖ ≤ (V.bound : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound V.operator V.bound.coe_nonneg
  exact V.norm_mulL2_le

/-- A real bounded potential is self-adjoint as a multiplication operator. -/
theorem operator_isSelfAdjoint (V : BoundedRealPotential) : IsSelfAdjoint V.operator := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪V.operator u, v⟫_ℂ = ⟪u, V.operator v⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [V.coeFn_operator u, V.coeFn_operator v] with x hu hv
  rw [hu, hv]
  simp [RCLike.inner_apply, mul_assoc, mul_comm]

/-- The potential energy is the actual integral of `V |u|²`. -/
theorem inner_operator_eq_integral (V : BoundedRealPotential) (u : HalfLineL2) :
    ⟪u, V.operator u⟫_ℂ = ∫ x, (V x : ℂ) * (‖u x‖ ^ 2 : ℝ) ∂halfLineMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [V.coeFn_operator u] with x hu
  rw [hu]
  calc
    ⟪u x, (V x : ℂ) * u x⟫_ℂ =
        (V x : ℂ) * ⟪u x, u x⟫_ℂ := by
      simpa only [smul_eq_mul] using inner_smul_right (u x) (u x) (V x : ℂ)
    _ = _ := by
      simp only [RCLike.inner_apply]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Nonnegative pointwise potentials have nonnegative energy on every `L²` vector. -/
theorem inner_operator_re_nonneg (V : BoundedRealPotential)
    (hV : ∀ x, 0 < x → 0 ≤ V x) (u : HalfLineL2) :
    0 ≤ (⟪u, V.operator u⟫_ℂ).re := by
  rw [MeasureTheory.L2.inner_def]
  change 0 ≤ RCLike.re (∫ x, ⟪u x, (V.operator u) x⟫_ℂ ∂halfLineMeasure)
  rw [← integral_re (MeasureTheory.L2.integrable_inner u (V.operator u))]
  apply integral_nonneg_of_ae
  filter_upwards [V.coeFn_operator u, ae_restrict_mem measurableSet_Ioi] with x hu hx
  rw [hu]
  have he : ⟪u x, (V x : ℂ) * u x⟫_ℂ = (V x : ℂ) * (‖u x‖^2 : ℝ) := by
    calc
      _ = (V x : ℂ) * ⟪u x, u x⟫_ℂ := by
        simpa only [smul_eq_mul] using inner_smul_right (u x) (u x) (V x : ℂ)
      _ = _ := by
        simp only [RCLike.inner_apply]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he]
  change 0 ≤ ((V x : ℂ) * ((‖u x‖^2 : ℝ) : ℂ)).re
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
    mul_nonneg (hV x hx) (sq_nonneg ‖u x‖)

end BoundedRealPotential
end ACInstability.Continuum
