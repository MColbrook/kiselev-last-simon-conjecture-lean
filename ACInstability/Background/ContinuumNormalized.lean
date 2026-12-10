module

public import ACInstability.Background.ContinuumBlocks
public import ACInstability.Background.Energies
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Uniform power estimates for genuine continuum periods. The error
constant depends only on a compact positive-energy interval, never on q. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix Matrix.Norms.L2Operator
open Set Filter MeasureTheory
open ACInstability.Transfer ACInstability.ContinuumTransfer

namespace ACInstability.Background

theorem background_continuum_endpoint_normalized_norm (E : ℝ) (hE : 0<E)
    (t len : ℕ) (hlen : len ≤ blockLength t) :
    ‖continuumConjugate E (continuumEndpointFrom backgroundSite E (blockStart t) len)‖ =
      ‖continuumConjugate E (continuumPeriod E (barrierHeight (t+3)) (period (t+3))) ^
        (len/period (t+3))‖ := by
  rw [background_continuum_endpoint_prefix E t len hlen,
    continuumConjugate_mul E hE, continuumFree_conjugacy E _ hE,
    continuumConjugate_pow E hE, norm_rotation_mul]

theorem continuumPeriod_power_bound (E l C : ℝ) (q : ℕ) (hE : 0<E)
    (hlE : l<E) (hC : 0≤C) (hl : 0<l)
    (herr : ‖continuumConjugate E (continuumPeriod E l q)-rotation (Real.sqrt E*(q:ℝ))‖ ≤ C*l)
    (hphase : Real.sqrt l ≤ |Real.sin (Real.sqrt E*(q:ℝ))|)
    (hsmall : 4*C*Real.sqrt l ≤ 1) (r : ℤ) :
    ‖continuumConjugate E (continuumPeriod E l q)^r‖ ≤ 1+4*C*Real.sqrt l :=
  small_rotation_power_bound _ _ C l (continuumPeriod_normalized_det E l q hE hlE)
    hC hl herr hphase hsmall r

theorem eventually_background_continuum_endpoint_bound (E : ℝ) (hE : 0<E)
    (hgood : EventuallyGoodWave (Real.sqrt E)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t : ℕ in atTop, ∀ len : ℕ, len ≤ blockLength t →
      ‖continuumConjugate E (continuumEndpointFrom backgroundSite E (blockStart t) len)‖ ≤
        1+C*Real.sqrt (barrierHeight (t+3)) := by
  obtain ⟨C, hC, herr⟩ := continuumPeriod_uniform_rotation_error E E hE
  have hl : ∀ᶠ j : ℕ in atTop, barrierHeight j < E/2 :=
    barrierHeight_tendsto_zero.eventually (gt_mem_nhds (half_pos hE))
  have hsqrt : Tendsto (fun j : ℕ => Real.sqrt (barrierHeight j)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp barrierHeight_tendsto_zero
  have hsmall' : Tendsto (fun j : ℕ => 4*C*Real.sqrt (barrierHeight j)) atTop (nhds 0) := by
    simpa only [mul_zero] using hsqrt.const_mul (4*C)
  have hsmall : ∀ᶠ j : ℕ in atTop, 4*C*Real.sqrt (barrierHeight j)<1 :=
    hsmall'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  refine ⟨4*C, by positivity, ?_⟩
  have hboth := (tendsto_add_atTop_nat 3).eventually ((hgood.and hl).and hsmall)
  filter_upwards [hboth] with t ht len hlen
  rw [background_continuum_endpoint_normalized_norm E hE t len hlen]
  have hlE : barrierHeight (t+3)<E := by linarith [ht.1.2]
  have hp := continuumPeriod_power_bound E (barrierHeight (t+3)) C (period (t+3)) hE hlE
    hC.le (barrierHeight_pos _) (herr E ⟨le_rfl, le_rfl⟩ _ ⟨(barrierHeight_pos _).le, ht.1.2.le⟩ _)
    (by simpa only [mul_comm] using ht.1.1) ht.2.le ((len/period (t+3) : ℕ):ℤ)
  simpa only [zpow_natCast] using hp

/-- Compactness bounds every physical partial unit cell, including the
finitely many cells whose barrier height exceeds the energy. This uses the
actual exponential fundamental matrix, so no square-root formula is applied
outside its positive shifted-energy domain. -/
theorem constantTransfer_uniform_partial_bound (E M : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ v ∈ Icc (0:ℝ) M, ∀ t ∈ Icc (0:ℝ) 1,
      ‖constantTransfer v E t‖ ≤ C := by
  have hc : Continuous (fun p : ℝ×ℝ => constantTransfer p.1 E p.2) := by
    let : NormedAlgebra ℚ Mat2 := .restrictScalars ℚ ℝ Mat2
    have hg : Continuous (fun p : ℝ×ℝ => p.2 • generator p.1 E) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      fin_cases i <;> fin_cases j <;> simp only [generator, Matrix.smul_apply, smul_eq_mul]
      all_goals fun_prop
    exact NormedSpace.exp_continuous.comp hg
  have hcompact : IsCompact (Icc (0:ℝ) M ×ˢ Icc (0:ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (f := fun p : ℝ×ℝ => constantTransfer p.1 E p.2) hc.continuousOn
  refine ⟨|C|+1, by positivity, ?_⟩
  intro v hv t ht
  exact (hC (v,t) ⟨hv,ht⟩).trans (by linarith [le_abs_self C])

end ACInstability.Background
