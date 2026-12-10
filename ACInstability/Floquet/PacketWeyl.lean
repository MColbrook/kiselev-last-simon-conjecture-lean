/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Essential.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Normalizing genuine operator-domain packets of linearly growing squared
mass and uniformly bounded residual gives an ordinary Weyl sequence. The
normalization follows the attributed Spectra/Mathlib proof already retained
in Essential/Spectrum and the project's checked discrete Floquet packets. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology InnerProductSpace LinearPMap
namespace ACInstability.Floquet
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_pmapSpectrum_of_growing_packets {A : H→ₗ.[ℂ]H} (hA : IsSelfAdjoint A)
    (E : ℝ) (P : ℕ→A.domain) (mu B : ℝ) (hmu : 0<mu)
    (hmass : ∀ N : ℕ,((N:ℝ)+1)*mu≤‖(P N:H)‖^2)
    (herror : ∀ N : ℕ,‖A (P N)-(E:ℂ) • (P N:H)‖≤B) :
    (E:ℂ)∈Continuum.pmapSpectrum A := by
  have hPpos (N : ℕ) : 0<‖(P N:H)‖ := by
    by_contra hn
    have hzero : ‖(P N:H)‖=0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    have hmassN := hmass N
    rw [hzero] at hmassN
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  have hsqrt (N : ℕ) : Real.sqrt (((N:ℝ)+1)*mu)≤‖(P N:H)‖ := by
    rw [Real.sqrt_le_iff]
    exact ⟨(hPpos N).le,hmass N⟩
  have hs : Tendsto (fun N : ℕ => Real.sqrt (1/((N:ℝ)+1))) atTop (nhds 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hrootinv : Tendsto (fun N : ℕ => (Real.sqrt (((N:ℝ)+1)*mu))⁻¹) atTop (nhds 0) := by
    have heq : (fun N : ℕ => (Real.sqrt (((N:ℝ)+1)*mu))⁻¹)=
        (fun N : ℕ => (Real.sqrt mu)⁻¹*Real.sqrt (1/((N:ℝ)+1))) := by
      funext N
      rw [Real.sqrt_mul (by positivity),mul_inv_rev,one_div,Real.sqrt_inv]
    rw [heq]
    simpa only [mul_zero] using hs.const_mul ((Real.sqrt mu)⁻¹)
  have hinv : Tendsto (fun N : ℕ => ‖(P N:H)‖⁻¹) atTop (nhds 0) := by
    apply squeeze_zero (fun N => inv_nonneg.mpr (norm_nonneg _)) (fun N => ?_) hrootinv
    simpa only [one_div] using one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr (mul_pos (by positivity) hmu)) (hsqrt N)
  let Ψ : ℕ→A.domain := fun N => (‖(P N:H)‖:ℂ)⁻¹ • P N
  have hΨnorm (N : ℕ) : ‖(Ψ N:H)‖=1 := by
    change ‖(‖(P N:H)‖:ℂ)⁻¹ • (P N:H)‖=1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (hPpos N).ne']
  have hΨerror : Tendsto (fun N => ‖A (Ψ N)-(E:ℂ) • (Ψ N:H)‖) atTop (nhds 0) := by
    have hb (N : ℕ) : ‖A (Ψ N)-(E:ℂ) • (Ψ N:H)‖≤‖(P N:H)‖⁻¹*B := by
      have ha : A (Ψ N)=(‖(P N:H)‖:ℂ)⁻¹ • A (P N) := A.map_smul _ _
      change ‖A (Ψ N)-(E:ℂ) • ((‖(P N:H)‖:ℂ)⁻¹ • (P N:H))‖≤_
      rw [ha,smul_comm (E:ℂ) _,← smul_sub,norm_smul,norm_inv,
        Complex.norm_real,Real.norm_eq_abs,abs_norm]
      exact mul_le_mul_of_nonneg_left (herror N) (inv_nonneg.mpr (norm_nonneg _))
    apply squeeze_zero (fun N => norm_nonneg _) hb
    simpa only [zero_mul] using hinv.mul_const B
  apply (Essential.mem_pmapSpectrum_iff_exists_weylSequence hA E).mpr
  refine ⟨Ψ,?_,hΨerror⟩
  simpa only [hΨnorm] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1))
end ACInstability.Floquet
