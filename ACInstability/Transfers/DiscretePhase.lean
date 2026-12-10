module
public import ACInstability.Transfers.Gap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Lipschitz

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped NNReal
namespace ACInstability.Transfer

@[expose] def discreteWave (E : ℝ) : ℝ := Real.arccos (E/2)
@[expose] def discreteBeta (p : ℝ × ℝ) : ℝ :=
  Real.arctan (p.2/(2*Real.sin (discreteWave p.1)))
@[expose] def discreteEnergyPhase (E l : ℝ) (q : ℕ) : ℝ :=
  (q:ℝ)*discreteWave E+discreteBeta (E,l)

theorem discreteWave_sin_pos {R E : ℝ} (hR : R<2) (hE : E∈Icc (-R) R) :
    0<Real.sin (discreteWave E) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact Real.arccos_pos.mpr (by linarith [hE.2])
  · exact Real.arccos_lt_pi.mpr (by linarith [hE.1])

theorem discreteWave_contDiffOn {R : ℝ} (hR : R<2) :
    ContDiffOn ℝ 1 discreteWave (Icc (-R) R) := by
  intro E hE
  have hne1 : E/2 ≠ -1 := by linarith [hE.1]
  have hne2 : E/2 ≠ 1 := by linarith [hE.2]
  have hdiv : ContDiffAt ℝ 1 (fun E : ℝ => E/2) E := contDiffAt_id.div_const 2
  exact ((Real.contDiffAt_arccos hne1 hne2).comp E hdiv).contDiffWithinAt

theorem discreteBeta_contDiffOn {R : ℝ} (hR : R<2) :
    ContDiffOn ℝ 1 discreteBeta ((Icc (-R) R) ×ˢ (Icc (0:ℝ) 1)) := by
  intro p hp
  have hw : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => discreteWave p.1) p :=
    (Real.contDiffAt_arccos (by linarith [hp.1.1]) (by linarith [hp.1.2])).comp p
      (contDiffAt_fst.div_const 2)
  have hn : 2*Real.sin (discreteWave p.1) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (discreteWave_sin_pos hR hp.1))
  exact ((contDiffAt_snd.div (contDiffAt_const.mul hw.sin) hn).arctan).contDiffWithinAt

theorem discreteWave_cos {R E : ℝ} (hR : R<2) (hE : E∈Icc (-R) R) :
    Real.cos (discreteWave E)=E/2 := by
  exact Real.cos_arccos (by linarith [hE.1]) (by linarith [hE.2])

/-- Compact smoothness supplies uniform constants for both the free wave
number and the barrier phase correction, including lambda=0. -/
theorem discrete_phase_lipschitz_constants {R : ℝ} (hR : R<2) :
    ∃ K B : ℝ≥0,
      LipschitzOnWith K discreteWave (Icc (-R) R) ∧
      LipschitzOnWith B discreteBeta ((Icc (-R) R) ×ˢ (Icc (0:ℝ) 1)) := by
  obtain ⟨K,hK⟩ := (discreteWave_contDiffOn hR).exists_lipschitzOnWith
    (by norm_num) (convex_Icc _ _) isCompact_Icc
  obtain ⟨B,hB⟩ := (discreteBeta_contDiffOn hR).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc _ _).prod (convex_Icc _ _))
      (isCompact_Icc.prod isCompact_Icc)
  exact ⟨K,B,hK,hB⟩

theorem discreteWave_difference_lower {R E F : ℝ} (hR : R<2)
    (hE : E∈Icc (-R) R) (hF : F∈Icc (-R) R) (hEF : E≤F) :
    (F-E)/2 ≤ discreteWave E-discreteWave F := by
  have hmono : discreteWave F≤discreteWave E := Real.arccos_le_arccos (by linarith)
  have hc := Real.abs_cos_sub_cos_le (discreteWave F) (discreteWave E)
  rw [discreteWave_cos hR hF, discreteWave_cos hR hE,
    abs_of_nonneg (by linarith : 0≤F/2-E/2),
    abs_of_nonpos (by linarith : discreteWave F-discreteWave E≤0)] at hc
  linarith

/-- Uniform signed phase separation. This implies strict monotonicity once
q/2 exceeds B, and makes the total grid phase range explicit. -/
theorem discreteEnergyPhase_difference_lower {R E F l : ℝ} (hR : R<2)
    (hE : E∈Icc (-R) R) (hF : F∈Icc (-R) R) (hEF : E≤F)
    (hl : l∈Icc (0:ℝ) 1) (B : ℝ≥0)
    (hB : LipschitzOnWith B discreteBeta ((Icc (-R) R) ×ˢ (Icc (0:ℝ) 1))) (q : ℕ) :
    ((q:ℝ)/2-B)*(F-E) ≤ discreteEnergyPhase E l q-discreteEnergyPhase F l q := by
  have hβ := hB.dist_le_mul (x:=(E,l)) (y:=(F,l)) ⟨hE,hl⟩ ⟨hF,hl⟩
  simp only [Prod.dist_eq, dist_self, Real.dist_eq] at hβ
  rw [max_eq_left (abs_nonneg (E-F))] at hβ
  rw [abs_of_nonpos (sub_nonpos.mpr hEF)] at hβ
  have hb := (abs_le.mp hβ).1
  have hw := mul_le_mul_of_nonneg_left (discreteWave_difference_lower hR hE hF hEF)
    (Nat.cast_nonneg (α:=ℝ) q)
  dsimp [discreteEnergyPhase]
  nlinarith

theorem discreteEnergyPhase_difference_upper {R E F l : ℝ}
    (hE : E∈Icc (-R) R) (hF : F∈Icc (-R) R) (hl : l∈Icc (0:ℝ) 1)
    (K B : ℝ≥0) (hK : LipschitzOnWith K discreteWave (Icc (-R) R))
    (hB : LipschitzOnWith B discreteBeta ((Icc (-R) R) ×ˢ (Icc (0:ℝ) 1))) (q : ℕ) :
    |discreteEnergyPhase E l q-discreteEnergyPhase F l q| ≤
      ((q:ℝ)*K+B)*|E-F| := by
  have hk := hK.dist_le_mul E hE F hF
  have hb := hB.dist_le_mul (x:=(E,l)) (y:=(F,l)) ⟨hE,hl⟩ ⟨hF,hl⟩
  simp only [Prod.dist_eq, dist_self, Real.dist_eq] at hb
  rw [max_eq_left (abs_nonneg (E-F))] at hb
  simp only [Real.dist_eq] at hk
  have hsplit : discreteEnergyPhase E l q-discreteEnergyPhase F l q =
      (q:ℝ)*(discreteWave E-discreteWave F)+(discreteBeta (E,l)-discreteBeta (F,l)) := by
    dsimp [discreteEnergyPhase]
    ring
  rw [hsplit]
  have ht := abs_add_le ((q:ℝ)*(discreteWave E-discreteWave F))
    (discreteBeta (E,l)-discreteBeta (F,l))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at ht
  have hw := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) q)
  nlinarith
end ACInstability.Transfer
