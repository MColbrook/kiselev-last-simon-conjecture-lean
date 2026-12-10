/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.MeasurableTransferStability
public import ACInstability.Spectral.MeasurableWeylState
public import ACInstability.Spectral.ContinuumTransferMEstimate

/-! Bounded genuine real transfers force a uniform positive imaginary Weyl
part for every bounded measurable real potential. This discharges the
continuum bounded-transfer implication beyond constant unit-cell potentials.
The proof combines genuine complex stability, the actual Sobolev Weyl state,
the 512 observation estimate, and Ward's identity. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Matrix Matrix.Norms.Operator BigOperators
namespace ACInstability.Spectral
open ACInstability.Transfer ACInstability.Continuum

theorem general_weyl_prefix_mass_estimate (V : BoundedRealPotential)
    (z : ℂ) (hz : z.im≠0) (D : ℝ) (hD : 0≤D) (N : ℕ)
    (hinv : ∀ n : ℕ, n<N → ‖(GeneralTransfer.algebraTransfer V z n)⁻¹‖≤D) :
    (N:ℝ)*(1+‖weylM V z‖^2)≤
      2*D^2*(512*(1+(V.bound:ℝ)+‖z‖)^2)*‖weylSolution V z‖^2 := by
  calc
    _ = ∑ n∈Finset.range N, (1+‖weylM V z‖^2) := by simp;ring
    _ ≤ ∑ n∈Finset.range N, 2*D^2*(‖continuumWeylValue V z hz n‖^2+
        ‖continuumWeylDerivative V z hz n‖^2) := by
      apply Finset.sum_le_sum
      intro n hn
      exact continuum_weyl_pair_mass_lower (GeneralTransfer.algebraTransfer V z n) _ _ _ D
        (GeneralTransfer.algebraTransfer_det V z n (Nat.cast_nonneg n))
        (general_continuumWeyl_transfer_state V z hz n (Nat.cast_nonneg n))
        hD (hinv n (Finset.mem_range.mp hn))
    _ = 2*D^2*(∑ n∈Finset.range N, (‖continuumWeylValue V z hz n‖^2+
        ‖continuumWeylDerivative V z hz n‖^2)) := by rw [Finset.mul_sum]
    _ ≤ 2*D^2*((512*(1+(V.bound:ℝ)+‖z‖)^2)*‖weylSolution V z‖^2) :=
      mul_le_mul_of_nonneg_left (general_continuumWeyl_prefix_state_bound V z hz N) (by positivity)
    _ = _ := by ring

theorem general_bounded_transfer_weyl_im_lower_strong
    (V : BoundedRealPotential) (E C : ℝ) (hC : 0<C)
    (hbound : ∀ x : ℝ, 0≤x → euclideanOpNorm (GeneralTransfer.transfer V E x)≤C) :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1/2 →
      c*(1+‖weylM V (⟨E,ε⟩:ℂ)‖^2)≤(weylM V (⟨E,ε⟩:ℂ)).im := by
  obtain ⟨D,hD,hDbound⟩ := measurable_complex_inverse_uniform_bound V E C hC hbound
  have hM : 0≤(V.bound:ℝ) := V.bound.property
  let K : ℝ := 512*(2+(V.bound:ℝ)+|E|)^2
  have hK : 0<K := by dsimp [K];positivity
  have hden : 0<4*D^2*K := by positivity
  refine ⟨(4*D^2*K)⁻¹,inv_pos.mpr hden,?_⟩
  intro ε hε hεsmall
  let z : ℂ := ⟨E,ε⟩
  have hz : z.im≠0 := hε.ne'
  have hvertical : z=(E:ℂ)+(ε:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z]
  have hεabs : |ε|≤1 := by rw [abs_of_pos hε];linarith
  let N := Nat.floor (1/ε)
  have hfloor : (N:ℝ)≤1/ε := Nat.floor_le (by positivity)
  have hscale : ε*(N:ℝ)≤1 := by
    have h := (le_div_iff₀ hε).mp hfloor
    nlinarith
  have hfloor' : 1/ε<(N:ℝ)+1 := Nat.lt_floor_add_one (1/ε)
  have hlower : (1/2:ℝ)≤ε*(N:ℝ) := by
    have h := (div_lt_iff₀ hε).mp hfloor'
    nlinarith
  have hinv (n : ℕ) (hn : n<N) : ‖(GeneralTransfer.algebraTransfer V z n)⁻¹‖≤D := by
    rw [hvertical]
    apply hDbound ε n (Nat.cast_nonneg n)
    rw [abs_of_pos hε]
    have hnat : (n:ℝ)≤N := by exact_mod_cast hn.le
    exact (mul_le_mul_of_nonneg_left hnat hε.le).trans hscale
  have hmass := general_weyl_prefix_mass_estimate V z hz D hD.le N hinv
  have hznorm : ‖z‖≤|E|+1 := by
    rw [hvertical]
    calc
      _ ≤ ‖(E:ℂ)‖+‖(ε:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = |E|+|ε| := by simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one]
      _ ≤ _ := by linarith
  have hKbound : 512*(1+(V.bound:ℝ)+‖z‖)^2≤K := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1+(V.bound:ℝ)+‖z‖)
      (by linarith : 1+(V.bound:ℝ)+‖z‖≤2+(V.bound:ℝ)+|E|) 2
    dsimp [K]
    linarith
  have hmass' : (N:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*K*‖weylSolution V z‖^2 :=
    hmass.trans (by
      have h := mul_le_mul_of_nonneg_right hKbound (by positivity : 0≤2*D^2*‖weylSolution V z‖^2)
      nlinarith)
  have hward : ε*‖weylSolution V z‖^2=(weylM V z).im :=
    (weyl_ward V z hz).symm
  have hscaled : ε*(N:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*K*(weylM V z).im := by
    calc
      _ = ε*((N:ℝ)*(1+‖weylM V z‖^2)) := by ring
      _ ≤ ε*(2*D^2*K*‖weylSolution V z‖^2) := mul_le_mul_of_nonneg_left hmass' hε.le
      _ = 2*D^2*K*(ε*‖weylSolution V z‖^2) := by ring
      _ = _ := by rw [hward]
  have hhalf : (1/2:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*K*(weylM V z).im :=
    (mul_le_mul_of_nonneg_right hlower (by positivity)).trans hscaled
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem general_bounded_transfer_weyl_im_lower
    (V : BoundedRealPotential) (E C : ℝ) (hC : 0<C)
    (hbound : ∀ x : ℝ, 0≤x → euclideanOpNorm (GeneralTransfer.transfer V E x)≤C) :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1/2 →
      c≤(weylM V (⟨E,ε⟩:ℂ)).im := by
  obtain ⟨c,hc,h⟩ := general_bounded_transfer_weyl_im_lower_strong V E C hC hbound
  refine ⟨c,hc,?_⟩
  intro ε hε hs
  have hprod : 0≤c*‖weylM V (⟨E,ε⟩:ℂ)‖^2 := mul_nonneg hc.le (sq_nonneg _)
  exact (by nlinarith : c≤c*(1+‖weylM V (⟨E,ε⟩:ℂ)‖^2)).trans (h ε hε hs)
end ACInstability.Spectral
