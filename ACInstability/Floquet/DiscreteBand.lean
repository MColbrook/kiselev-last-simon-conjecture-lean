module
public import ACInstability.Floquet.BlochValues
public import ACInstability.Floquet.DiscretePackets
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Unit-modulus Bloch modes yield actual whole-line Jacobi Weyl packets.
Their norm grows as the square root of the number of cells; their genuine
operator defect has a uniform four-boundary-term bound. Band edges are included. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction BigOperators
namespace ACInstability.Floquet

theorem mem_wholeRealSpectrum_of_elliptic (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (hband : |Matrix.trace (periodicMonodromy q l E 0)/2|≤1) :
    E∈wholeRealSpectrum (periodicBarrier q l) := by
  obtain ⟨z,w,hz,hw,heigen⟩ := unit_eigenstate_of_halfTrace_le
    (periodicMonodromy q l E 0) (periodicMonodromy_det q l E 0) hband
  let u := blochValue q l E w
  let C := blochCellMass q l E w
  let P : ℕ → Lattice := fun N => finitePacket u ((N+1)*q)
  have hC : 0<C := blochCellMass_pos q hq l E w hw
  have hPsq (N : ℕ) : ‖P N‖^2=((N:ℝ)+1)*C := by
    simpa only [P,u,C,finitePacket_norm_sq,Nat.cast_add,Nat.cast_one] using
      blochValue_sum_sq_periods q l E z hz w heigen (N+1)
  have hPnorm (N : ℕ) : ‖P N‖=Real.sqrt (((N:ℝ)+1)*C) := by
    rw [← hPsq,Real.sqrt_sq_eq_abs,abs_norm]
  have hPpos (N : ℕ) : 0<‖P N‖ := by
    rw [hPnorm]
    exact Real.sqrt_pos.mpr (mul_pos (by positivity) hC)
  have hzero : u 1=((E-periodicBarrier q l 0):ℂ)*u 0-w 1 := by
    simpa only [u,blochValue,blochState_zero,Nat.cast_zero,periodicBarrier_apply] using
      blochState_succ_first q l E w 0
  have hrec (n : ℕ) : u (n+2)=((E-periodicBarrier q l ((n+1:ℕ):ℤ)):ℂ)*u (n+1)-u n := by
    exact blochValue_recurrence q l E w n
  have hu0 : u 0=w 0 := congrArg (fun s : Fin 2 → ℂ => s 0) (blochState_zero q l E w)
  have hqs : blochState q l E w q=z •w := by
    simpa only [zero_add,blochState_zero] using blochState_add_period q l E z w heigen 0
  have hlast : ‖u (q-1)‖=‖w 1‖ := by
    have hp := blochState_succ_second q l E w (q-1)
    rw [Nat.sub_add_cancel (by omega : 1≤q)] at hp
    have heq : u (q-1)=z*w 1 := by
      change blochValue q l E w (q-1)=z*w 1
      rw [← hp,hqs]
      rfl
    rw [heq,norm_mul,hz,one_mul]
  have hL (N : ℕ) : ‖u ((N+1)*q)‖=‖w 0‖ := by
    have h := blochValue_add_mul_norm q l E z hz w heigen 0 (N+1)
    change ‖u (0+(N+1)*q)‖=‖u 0‖ at h
    simpa only [zero_add,hu0] using h
  have hLm (N : ℕ) : ‖u ((N+1)*q-1)‖=‖w 1‖ := by
    have heq : (N+1)*q-1=(q-1)+N*q := by rw [Nat.succ_mul]; omega
    rw [heq]
    exact (blochValue_add_mul_norm q l E z hz w heigen (q-1) N).trans hlast
  let B := 2*(‖w 0‖+‖w 1‖)
  have hdefect (N : ℕ) : ‖wholeJacobi (periodicBarrier q l) (P N)-(E:ℂ) •P N‖≤B := by
    have hn : 1≤(N+1)*q := by nlinarith
    have h := finitePacket_defect_norm_le (periodicBarrier q l) E u (w 1) hzero hrec
      ((N+1)*q-1)
    rw [Nat.sub_add_cancel hn] at h
    change ‖wholeJacobi (periodicBarrier q l) (P N)-(E:ℂ) •P N‖≤_
    rw [hL N,hLm N,hu0] at h
    calc
      _≤‖w 0‖+‖w 1‖+‖w 0‖+‖w 1‖ := h
      _=B := by dsimp [B]; ring
  have hs : Tendsto (fun N : ℕ => Real.sqrt (1/((N:ℝ)+1))) atTop (nhds 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hinv : Tendsto (fun N : ℕ => ‖P N‖⁻¹) atTop (nhds 0) := by
    have heq : (fun N : ℕ => ‖P N‖⁻¹)=
        (fun N : ℕ => (Real.sqrt C)⁻¹*Real.sqrt (1/((N:ℝ)+1))) := by
      funext N
      rw [hPnorm,Real.sqrt_mul (by positivity),mul_inv_rev,one_div,Real.sqrt_inv]
    rw [heq]
    simpa only [mul_zero] using hs.const_mul ((Real.sqrt C)⁻¹)
  let Ψ : ℕ → Lattice := fun N => (‖P N‖:ℂ)⁻¹ •P N
  have hΨnorm (N : ℕ) : ‖Ψ N‖=1 := by
    dsimp only [Ψ]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (hPpos N).ne']
  have hΨdefect : Tendsto (fun N => ‖wholeJacobi (periodicBarrier q l) (Ψ N)-(E:ℂ) •Ψ N‖)
      atTop (nhds 0) := by
    have hb (N : ℕ) : ‖wholeJacobi (periodicBarrier q l) (Ψ N)-(E:ℂ) •Ψ N‖≤‖P N‖⁻¹*B := by
      have heq : wholeJacobi (periodicBarrier q l) (Ψ N)-(E:ℂ) •Ψ N=
          (‖P N‖:ℂ)⁻¹ •(wholeJacobi (periodicBarrier q l) (P N)-(E:ℂ) •P N) := by
        dsimp only [Ψ]
        rw [map_smul,smul_comm (E:ℂ) _,← smul_sub]
      rw [heq,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
      exact mul_le_mul_of_nonneg_left (hdefect N) (inv_nonneg.mpr (norm_nonneg _))
    apply squeeze_zero (fun N => norm_nonneg _) hb
    simpa only [zero_mul] using hinv.mul_const B
  apply (Essential.mem_pmapSpectrum_iff_exists_weylSequence
    (wholeJacobiPMap_selfAdjoint (periodicBarrier q l)) E).mpr
  refine ⟨fun N => ⟨Ψ N,Submodule.mem_top⟩,?_,hΨdefect⟩
  simpa only [hΨnorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1))
end ACInstability.Floquet
