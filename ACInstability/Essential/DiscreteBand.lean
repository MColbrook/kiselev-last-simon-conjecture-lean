module
public import ACInstability.Essential.DiscretePackets
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The free half-line Jacobi essential spectrum, including both band edges,
proved using the actual escaping orthonormal packets. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace
namespace ACInstability.Discrete
open ACInstability.Essential

theorem unitWavePacket_defect_norm_le (E : ℝ) (q : ℂ)
    (hq : q^2-(E : ℂ)*q+1=0) (hqn : ‖q‖=1) (hqe : ‖q-(E : ℂ)‖=1) (n : ℕ) :
    ‖freeDifference E (unitWavePacket q n)‖≤
      4*Real.sqrt (1/((n : ℝ)+1)) := by
  have hp : 0<Real.sqrt ((n+1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [unitWavePacket,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp]
  calc
    _ ≤ (Real.sqrt ((n+1 : ℕ) : ℝ))⁻¹*4 :=
      mul_le_mul_of_nonneg_left
        (wavePacket_defect_norm_le E q hq hqn hqe (packetStart n) (packetStart_pos n) n)
        (inv_nonneg.mpr (le_of_lt hp))
    _ = _ := by
      rw [← Real.sqrt_inv]
      simp only [Nat.cast_add,Nat.cast_one,one_div,mul_comm]

theorem unitWavePacket_defect_tendsto_zero (E : ℝ) (q : ℂ)
    (hq : q^2-(E : ℂ)*q+1=0) (hqn : ‖q‖=1) (hqe : ‖q-(E : ℂ)‖=1) :
    Tendsto (fun n => ‖freeJacobi (unitWavePacket q n)-(E : ℂ) • unitWavePacket q n‖)
      atTop (nhds 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (1/((n : ℝ)+1))) atTop (nhds 0) := by
    convert (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1 <;>
      simp only [Function.comp_def,Real.sqrt_zero] <;> rfl
  have hlim : Tendsto (fun n : ℕ => 4*Real.sqrt (1/((n : ℝ)+1))) atTop (nhds 0) := by
    simpa only [mul_zero] using hs.const_mul 4
  exact squeeze_zero (fun n => norm_nonneg _)
    (unitWavePacket_defect_norm_le E q hq hqn hqe) hlim

theorem freeJacobi_mem_essSpectrum (E : ℝ) (hE : E∈Icc (-2 : ℝ) 2) :
    E∈boundedEssSpectrum freeJacobi_selfAdjoint := by
  obtain ⟨hq,hqn,hqe⟩ := phaseRoot_properties E hE
  refine ⟨unitWavePacket (phaseRoot E),?_,?_,
    unitWavePacket_defect_tendsto_zero E (phaseRoot E) hq hqn hqe⟩
  · have heq : (fun n => ‖unitWavePacket (phaseRoot E) n‖)=fun _ => (1 : ℝ) :=
      funext (unitWavePacket_norm (phaseRoot E) hqn)
    rw [heq]
    exact tendsto_const_nhds
  · exact (unitWavePacket_orthonormal (phaseRoot E) hqn).tendsto_inner_atTop_zero

theorem freeJacobi_essSpectrum :
    boundedEssSpectrum freeJacobi_selfAdjoint=Icc (-2 : ℝ) 2 := by
  apply Set.Subset.antisymm
  · exact boundedEssSpectrum_subset_Icc_of_norm_le freeJacobi_selfAdjoint 2 freeJacobi_norm_le
  · exact fun E hE => freeJacobi_mem_essSpectrum E hE

end ACInstability.Discrete
