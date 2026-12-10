module
public import ACInstability.Transfers.DiscretePhase
public import ACInstability.Transfers.PhaseGrid
public import ACInstability.Transfers.PerturbedBlocks
public import ACInstability.Transfers.Growth

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped NNReal Matrix.Norms.L2Operator
namespace ACInstability.Transfer

theorem discrete_block_relative_growth_of_phase_controls
    (R E : ℝ) (t : ℕ) (hR : R<2) (K B : ℝ≥0)
    (hK : LipschitzOnWith K discreteWave (Icc (-R) R))
    (hB : LipschitzOnWith B discreteBeta ((Icc (-R) R) ×ˢ (Icc (0:ℝ) 1)))
    (hE : -R≤E-height (t+3) ∧ E≤R)
    (hspan : Real.pi ≤ ((period (t+3):ℝ)/2-B)*
      ((stepCount (t+3):ℝ)-1)*stepDrop (t+3))
    (hmesh : ((period (t+3):ℝ)*K+B)*stepDrop (t+3)≤barrierHeight (t+3)/4) :
    ∃ s : ℕ, s<stepCount (t+3) ∧
      Real.exp ((2:ℝ)^(t+3)/8) ≤
      ‖discreteTransfer (fun n => backgroundSite n+perturbationSite n) E
          (blockStart t+(s+1)*stepLength (t+3)) *
        (discreteTransfer (fun n => backgroundSite n+perturbationSite n) E
          (blockStart t+s*stepLength (t+3)))⁻¹‖ := by
  let j := t+3
  let d := stepDrop j
  let m := stepCount j
  let q := period j
  let l := barrierHeight j
  let f : ℝ → ℝ := fun x => discreteEnergyPhase (E-x) l q
  have hd : 0<d := by
    have hj : (0:ℝ)<j := by dsimp [j]; positivity
    exact div_pos hj (by exact_mod_cast stepLength_pos j)
  have hm : 1≤m := stepCount_pos j
  have hq : 1≤q := period_pos j
  have hl : l∈Icc (0:ℝ) 1 := by
    constructor
    · exact (barrierHeight_pos j).le
    · dsimp [l,barrierHeight]
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have henergy (x : ℝ) (hx : x∈Icc d ((m:ℝ)*d)) : E-x∈Icc (-R) R := by
    have hh : (m:ℝ)*d=height j := stepCount_mul_stepDrop j
    constructor <;> dsimp [j] at hh ⊢ <;> linarith [hx.1,hx.2,hE.1,hE.2]
  have hlip : ∀ x∈Icc d ((m:ℝ)*d), ∀ y∈Icc d ((m:ℝ)*d),
      |f x-f y|≤((q:ℝ)*K+B)*|x-y| := by
    intro x hx y hy
    have hh := discreteEnergyPhase_difference_upper (henergy x hx) (henergy y hy)
      hl K B hK hB q
    have heq : (E-x)-(E-y)=-(x-y) := by ring
    simpa only [f, heq, abs_neg] using hh
  have hf : ContinuousOn f (Icc d ((m:ℝ)*d)) := by
    have hL : LipschitzOnWith ((q:ℝ≥0)*K+B) f (Icc d ((m:ℝ)*d)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] using hlip x hx y hy
    exact hL.continuousOn
  have hspan' : Real.pi≤f ((m:ℝ)*d)-f d := by
    have hdm : d≤(m:ℝ)*d := by
      have hm' : (1:ℝ)≤m := by exact_mod_cast hm
      nlinarith
    have hh := discreteEnergyPhase_difference_lower hR
      (henergy ((m:ℝ)*d) ⟨hdm,le_rfl⟩) (henergy d ⟨le_rfl,hdm⟩)
      (by linarith) hl B hB q
    dsimp [f]
    dsimp [j,d,m,q,l] at hh ⊢
    nlinarith [hspan]
  obtain ⟨i,hi,n,hn⟩ := exists_grid_phase_near f ((q:ℝ)*K+B) d m (by positivity) hd hm hf hspan' hlip
  let s := m-(i+1)
  have hs : s<m := by dsimp [s]; omega
  have hindex : m-s=i+1 := by dsimp [s]; omega
  have hlevel : (m:ℝ)-(s:ℝ)=(i:ℝ)+1 := by
    rw [← Nat.cast_sub (show s≤m by omega), hindex, Nat.cast_add, Nat.cast_one]
  have himem : ((i:ℝ)+1)*d∈Icc d ((m:ℝ)*d) := by
    have hi' : (i:ℝ)+1≤m := by exact_mod_cast hi
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have he := henergy _ himem
  have hk := ne_of_gt (discreteWave_sin_pos hR he)
  have hp : discretePhase (discreteWave (E-((i:ℝ)+1)*d)) l (q-1)=
      f (((i:ℝ)+1)*d) := by
    have hcast : ((q-1:ℕ):ℝ)+1=(q:ℝ) := by exact_mod_cast Nat.sub_add_cancel hq
    dsimp [discretePhase,f,discreteEnergyPhase,discreteBeta]
    rw [hcast]
  have hnear : |discretePhase (discreteWave (E-((i:ℝ)+1)*d)) l (q-1)-(n:ℝ)*Real.pi|≤l/4 := by
    rw [hp]
    exact hn.trans hmesh
  have hg := discreteCell_gap_growth _ l (q-1) hk (barrierHeight_pos j) (by linarith [hl.2]) n hnear m
  have hcos : 2*Real.cos (discreteWave (E-((i:ℝ)+1)*d))=E-((i:ℝ)+1)*d := by
    rw [discreteWave_cos hR he]
    ring
  rw [hcos] at hg
  refine ⟨s,hs,?_⟩
  rw [perturbed_transfer_relative_step E t s hs]
  have hexp : (l/8)*(m:ℝ)=(2:ℝ)^j/8 := by
    have hh := stepCount_mul_barrierHeight j
    dsimp [l,m]
    nlinarith
  rw [hexp] at hg
  simpa only [j,d,m,q,l,hlevel] using hg

/-- Uniform selected-step growth on every compact subinterval of the free
band, with no phase-control assumptions left over. -/
theorem eventually_discrete_block_relative_growth (R₀ : ℝ) (hR₀ : R₀<2) :
    ∀ᶠ t : ℕ in atTop, ∀ E∈Icc (-R₀) R₀,
      ∃ s : ℕ, s<stepCount (t+3) ∧
        Real.exp ((2:ℝ)^(t+3)/8) ≤
        ‖discreteTransfer (fun n => backgroundSite n+perturbationSite n) E
            (blockStart t+(s+1)*stepLength (t+3)) *
          (discreteTransfer (fun n => backgroundSite n+perturbationSite n) E
            (blockStart t+s*stepLength (t+3)))⁻¹‖ := by
  let R := (R₀+2)/2
  have hR : R<2 := by dsimp [R]; linarith
  have hgap : 0<R-R₀ := by dsimp [R]; linarith
  obtain ⟨K,B,hK,hB⟩ := discrete_phase_lipschitz_constants hR
  have hh := height_tendsto_zero.eventually (gt_mem_nhds hgap)
  have hs := eventually_phase_span_large (B:ℝ)
  have hm := eventually_phase_mesh_small (K:ℝ) (B:ℝ) K.coe_nonneg B.coe_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (hs.and hm))
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro t ht E hE
  have hall := hN (t+3) (by omega)
  exact discrete_block_relative_growth_of_phase_controls R E t hR K B hK hB
    ⟨by linarith [hall.1,hE.1], by linarith [hE.2]⟩ hall.2.1 hall.2.2

theorem discreteTransfer_relative_congr_tail (u v : ℕ → ℝ) (E : ℝ) (N a n : ℕ)
    (huv : ∀ k, N≤k → u k=v k) (ha : N≤a) :
    discreteTransfer u E (a+n)*(discreteTransfer u E a)⁻¹ =
      discreteTransfer v E (a+n)*(discreteTransfer v E a)⁻¹ := by
  rw [discreteTransfer_relative, discreteTransfer_relative]
  apply discreteTransferFrom_congr
  intro i hi
  exact huv (a+i) (by omega)

/-- Compactly supported changes, including every capped perturbation,
preserve the actual selected-block growth. -/
theorem eventually_discrete_block_relative_growth_tail_eq
    (u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ n, N≤n → u n=backgroundSite n+perturbationSite n)
    (R₀ : ℝ) (hR₀ : R₀<2) :
    ∀ᶠ t : ℕ in atTop, ∀ E∈Icc (-R₀) R₀,
      ∃ s : ℕ, s<stepCount (t+3) ∧
        Real.exp ((2:ℝ)^(t+3)/8) ≤
        ‖discreteTransfer u E (blockStart t+(s+1)*stepLength (t+3)) *
          (discreteTransfer u E (blockStart t+s*stepLength (t+3)))⁻¹‖ := by
  filter_upwards [eventually_discrete_block_relative_growth R₀ hR₀,
    eventually_ge_atTop N] with t ht htN
  intro E hE
  obtain ⟨s,hs,hg⟩ := ht E hE
  refine ⟨s,hs,?_⟩
  have ha : N≤blockStart t+s*stepLength (t+3) := by
    have hh := index_le_blockStart t
    omega
  have heq : blockStart t+(s+1)*stepLength (t+3)=
      (blockStart t+s*stepLength (t+3))+stepLength (t+3) := by ring
  rw [heq,discreteTransfer_relative_congr_tail u
    (fun n => backgroundSite n+perturbationSite n) E N _ _ hu ha,←heq]
  exact hg
end ACInstability.Transfer
