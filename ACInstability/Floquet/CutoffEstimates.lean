/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Floquet.CutoffPackets
public import ACInstability.Floquet.L2Cells

/-! Length-independent residual bounds and growing mass of genuine
cutoff packets. The growing core contains N+1 full periods; all cutoff
derivatives live in two fixed unit intervals. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ACInstability.Floquet
open WholeLine

theorem cutoffPacket_norm_sq (L : ℝ) (F : ℝ → ℂ) (hF : Continuous F) :
    ‖cutoffPacket L F hF‖^2 = ∫ x, ‖cutoffValue L F x‖^2 := by
  rw [wholeLineL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [coeFn_cutoffPacket L F hF] with x hx
  rw [hx]

theorem cutoffPacket_norm_sq_lower (q N : ℕ) (hq : 2 ≤ q) (F : ℝ → ℂ)
    (hF : Continuous F) (μ : ℝ)
    (hcore : (∫ x in (q:ℝ)..((N+2:ℕ):ℝ)*q, ‖F x‖^2) = ((N:ℝ)+1)*μ) :
    ((N:ℝ)+1)*μ ≤ ‖cutoffPacket (((N+3:ℕ):ℝ)*q) F hF‖^2 := by
  let L : ℝ := ((N+3:ℕ):ℝ)*q
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hab : (q:ℝ) ≤ ((N+2:ℕ):ℝ)*q := by push_cast; nlinarith
  have hc : ∀ x ∈ Ioc (q:ℝ) (((N+2:ℕ):ℝ)*q), smoothCutoff L x=1 := by
    intro x hx
    apply smoothCutoff_one L x
    constructor
    · linarith [hx.1]
    · dsimp [L]
      push_cast at hx ⊢
      nlinarith [hx.2]
  have hi := (memLp_two_iff_integrable_sq_norm
    (cutoffValue_continuous L F hF).aestronglyMeasurable).mp (cutoffValue_memLp L F hF)
  have hle := setIntegral_le_integral (s:=Ioc (q:ℝ) (((N+2:ℕ):ℝ)*q)) hi
    (Eventually.of_forall (fun x => sq_nonneg ‖cutoffValue L F x‖))
  have heq : (∫ x in Ioc (q:ℝ) (((N+2:ℕ):ℝ)*q), ‖cutoffValue L F x‖^2) =
      ((N:ℝ)+1)*μ := by
    rw [← hcore,intervalIntegral.integral_of_le hab]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp [cutoffValue,hc x hx]
  rw [heq,← cutoffPacket_norm_sq L F hF] at hle
  exact hle

theorem cutoffError_zero (L : ℝ) (F G : ℝ → ℂ) (x : ℝ) (hx : x∉cutoffLayers L) :
    cutoffError L F G x=0 := by
  simp [cutoffError,(smoothCutoff_derivatives_zero L x hx).1,
    (smoothCutoff_derivatives_zero L x hx).2]

theorem cutoffLayers_volume_bound (L : ℝ) : volume.real (cutoffLayers L) ≤ 2 := by
  have h := measureReal_union_le (μ:=volume) (Icc (0:ℝ) 1) (Icc (L-1) L)
  norm_num [Real.volume_real_Icc] at h
  simpa only [cutoffLayers] using h

theorem cutoffError_pointwise_bound (A B C L : ℝ) (hL : 2≤L)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hcut : ∀ x, |smoothCutoffD L x|≤A ∧ |smoothCutoffDD L x|≤B)
    (F G : ℝ → ℂ) (hF : ∀ x, 0≤x → ‖F x‖≤C) (hG : ∀ x, 0≤x → ‖G x‖≤C) :
    ∀ x, ‖cutoffError L F G x‖ ≤ (B+2*A)*C := by
  intro x
  by_cases hx : x∈cutoffLayers L
  · have hx0 : 0≤x := by rcases hx with hx|hx <;> linarith [hx.1]
    calc
      _ ≤ |smoothCutoffDD L x| * ‖F x‖+2*|smoothCutoffD L x| * ‖G x‖ := by
        simpa [cutoffError,norm_mul,Complex.norm_real,Real.norm_eq_abs] using
          norm_sub_le (-(smoothCutoffDD L x:ℂ)*F x) (2*(smoothCutoffD L x:ℂ)*G x)
      _ ≤ B*C+2*A*C := add_le_add
        (mul_le_mul (hcut x).2 (hF x hx0) (norm_nonneg _) hB)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hcut x).1 (by norm_num))
          (hG x hx0) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  · rw [cutoffError_zero L F G x hx]
    simpa using mul_nonneg (by positivity : 0≤B+2*A) hC

/-- A fixed bound for every packet length and every L² representative of
its actual residual. The constant is chosen before the packet length. -/
theorem cutoffError_uniform_L2_bound (F G : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hF : ∀ x, 0≤x → ‖F x‖≤C) (hG : ∀ x, 0≤x → ‖G x‖≤C) :
    ∃ K : ℝ, 0<K ∧ ∀ L, 2≤L → ∀ u : WholeLineL2,
      u =ᵐ[volume] cutoffError L F G → ‖u‖≤K := by
  obtain ⟨A,B,hA,hB,hcut⟩ := smoothCutoff_uniform_derivative_bounds
  let D := (B+2*A)*C
  have hD : 0≤D := mul_nonneg (by positivity) hC
  refine ⟨2*D+1,by positivity,?_⟩
  intro L hL u hu
  let S := cutoffLayers L
  have hS : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hSf : volume S ≠ ⊤ :=
    (isCompact_Icc.union isCompact_Icc).measure_lt_top.ne
  have hconst : IntegrableOn (fun _ : ℝ => D^2) S volume :=
    integrableOn_const hSf
  have hind : Integrable (S.indicator (fun _ : ℝ => D^2)) volume :=
    (integrable_indicator_iff hS).mpr hconst
  have hbound := cutoffError_pointwise_bound A B C L hL hA hB hC (hcut L) F G hF hG
  have hle : (∫ x : ℝ, ‖u x‖^2) ≤ ∫ x : ℝ, S.indicator (fun _ : ℝ => D^2) x := by
    apply integral_mono_ae (wholeLineL2_integrable_norm_sq u) hind
    filter_upwards [hu] with x hx
    rw [hx]
    by_cases hxs : x∈S
    · rw [Set.indicator_of_mem hxs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
    · simp [Set.indicator_of_notMem hxs,cutoffError_zero L F G x hxs]
  have heq : (∫ x : ℝ, S.indicator (fun _ : ℝ => D^2) x)=volume.real S*D^2 := by
    rw [integral_indicator hS,integral_const]
    simp [Measure.real,smul_eq_mul]
  rw [heq,← wholeLineL2_norm_sq] at hle
  have hvol : volume.real S≤2 := cutoffLayers_volume_bound L
  have hsq : ‖u‖^2≤2*D^2 := hle.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _))
  nlinarith [norm_nonneg u]
end ACInstability.Floquet
