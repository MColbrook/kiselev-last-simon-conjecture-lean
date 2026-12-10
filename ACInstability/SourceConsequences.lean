module

public import ACInstability.Background.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Literal product convergence and squared-transfer spatial-mean bounds
mentioned in Sections 2 and 4. The convergent-product criterion and scalar
integral inequalities reuse the pinned Mathlib proofs.
-/

public noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ACInstability.Source

theorem background_product_multipliable (C : ℝ) (hC : 0 ≤ C) :
    Multipliable (fun j : ℕ => 1 + C * Real.sqrt (1 / (2 : ℝ) ^ (j + 3))) := by
  have hb : Summable (fun j : ℕ => Real.sqrt (barrierHeight (j + 3))) :=
    Background.sqrt_barrierHeight_summable.comp_injective
      (by intro i j h; exact Nat.add_right_cancel h)
  have hs := hb.mul_left C
  apply multipliable_one_add_of_summable
  convert hs using 1
  ext j
  rw [Real.norm_of_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))]
  rfl

theorem discrete_squared_mean_bound (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n : ℕ, |f n| ≤ C) (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.range N, (f (n + 1)) ^ 2) / (N : ℝ) ≤ C ^ 2 := by
  have hs : (∑ n ∈ Finset.range N, (f (n + 1)) ^ 2) ≤ (N : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, C ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f (n + 1))) (hf (n + 1)) 2
      _ = _ := by simp
  apply (div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)).mpr
  simpa only [mul_comm] using hs

theorem continuum_squared_mean_bound (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Ici 0)) (hb : ∀ x : ℝ, 0 ≤ x → |f x| ≤ C)
    (L : ℝ) (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, (f x) ^ 2) / L ≤ C ^ 2 := by
  have hc : ContinuousOn (fun x : ℝ => (f x) ^ 2) (Icc 0 L) :=
    (hf.pow 2).mono (fun x hx => hx.1)
  have hi : IntervalIntegrable (fun x : ℝ => (f x) ^ 2) volume 0 L :=
    hc.intervalIntegrable_of_Icc hL.le
  have hs : (∫ x in (0 : ℝ)..L, (f x) ^ 2) ≤ ∫ _x in (0 : ℝ)..L, C ^ 2 := by
    apply intervalIntegral.integral_mono_on hL.le hi intervalIntegrable_const
    intro x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (hb x hx.1) 2
  rw [intervalIntegral.integral_const] at hs
  simp only [sub_zero, smul_eq_mul] at hs
  apply (div_le_iff₀ hL).mpr
  simpa only [mul_comm] using hs
end ACInstability.Source
