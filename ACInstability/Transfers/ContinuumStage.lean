module
public import ACInstability.Transfers.ContinuumGap
public import ACInstability.Transfers.ContinuumPerturbedBlocks
public import ACInstability.Transfers.PhaseGrid
public import ACInstability.Transfers.GeneralAsymptotics

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open ACInstability.Background ACInstability.ContinuumTransfer
open scoped NNReal Matrix.Norms.L2Operator
namespace ACInstability.Transfer

theorem continuum_block_relative_growth_of_phase_controls
    (a b σ l0 E : ℝ) (t : ℕ) (ha : 0<a) (hab : a≤b) (hσ : 0<σ)
    (K B : ℝ≥0) (hK : LipschitzOnWith K Real.sqrt (Icc a b))
    (hB : LipschitzOnWith B continuumBeta ((Icc a b)×ˢ(Icc (0:ℝ) l0)))
    (hgap : ∀ F∈Icc a b, ∀ l∈Ioc (0:ℝ) l0, ∀ q : ℕ, ∀ n : ℤ,
      |continuumEnergyPhase F l q-(n:ℝ)*Real.pi|≤(σ/(8*b))*l →
      ∀ r : ℕ, Real.exp ((σ/(16*b))*l*(r:ℝ))≤‖continuumPeriod F l q^r‖)
    (hE : a≤E-height (t+3) ∧ E≤b) (hl : barrierHeight (t+3)≤l0)
    (hspan : Real.pi≤((1/(2*Real.sqrt b))*(period (t+3):ℝ)-B)*
      ((stepCount (t+3):ℝ)-1)*stepDrop (t+3))
    (hmesh : ((period (t+3):ℝ)*K+B)*stepDrop (t+3)≤(σ/(8*b))*barrierHeight (t+3)) :
    ∃ s : ℕ, s<stepCount (t+3) ∧
      Real.exp ((σ/(16*b))*(2:ℝ)^(t+3))≤
      ‖transfer (fun n => backgroundSite n+perturbationSite n) E
          (blockStart t+(s+1)*stepLength (t+3):ℕ) *
        (transfer (fun n => backgroundSite n+perturbationSite n) E
          (blockStart t+s*stepLength (t+3):ℕ))⁻¹‖ := by
  let j := t+3
  let d := stepDrop j
  let m := stepCount j
  let q := period j
  let l := barrierHeight j
  let f : ℝ → ℝ := fun x => -continuumEnergyPhase (E-x) l q
  have hd : 0<d := by
    have hj : (0:ℝ)<j := by dsimp [j]; positivity
    exact div_pos hj (by exact_mod_cast stepLength_pos j)
  have hm : 1≤m := stepCount_pos j
  have hbarrier : l∈Icc (0:ℝ) l0 := ⟨(barrierHeight_pos j).le,hl⟩
  have henergy (x : ℝ) (hx : x∈Icc d ((m:ℝ)*d)) : E-x∈Icc a b := by
    have hh : (m:ℝ)*d=height j := stepCount_mul_stepDrop j
    constructor <;> dsimp [j] at hh ⊢ <;> linarith [hx.1,hx.2,hE.1,hE.2]
  have hlip : ∀ x∈Icc d ((m:ℝ)*d), ∀ y∈Icc d ((m:ℝ)*d),
      |f x-f y|≤((q:ℝ)*K+B)*|x-y| := by
    intro x hx y hy
    have hh := continuumEnergyPhase_difference_upper (henergy x hx) (henergy y hy)
      hbarrier K B hK hB q
    have harg : (E-x)-(E-y)=-(x-y) := by ring
    have hf : f x-f y=-(continuumEnergyPhase (E-x) l q-continuumEnergyPhase (E-y) l q) := by
      dsimp [f]
      ring
    rw [hf,abs_neg]
    simpa only [harg,abs_neg] using hh
  have hf : ContinuousOn f (Icc d ((m:ℝ)*d)) := by
    have hL : LipschitzOnWith ((q:ℝ≥0)*K+B) f (Icc d ((m:ℝ)*d)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [Real.dist_eq,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast] using hlip x hx y hy
    exact hL.continuousOn
  have hspan' : Real.pi≤f ((m:ℝ)*d)-f d := by
    have hdm : d≤(m:ℝ)*d := by
      have hm' : (1:ℝ)≤m := by exact_mod_cast hm
      nlinarith
    have hh := continuumEnergyPhase_difference_lower ha
      (henergy ((m:ℝ)*d) ⟨hdm,le_rfl⟩) (henergy d ⟨le_rfl,hdm⟩)
      (by linarith) hbarrier B hB q
    dsimp [f]
    dsimp [j,d,m,q,l] at hh ⊢
    nlinarith [hspan]
  obtain ⟨i,hi,n,hn⟩ := exists_grid_phase_near f ((q:ℝ)*K+B) d m (by positivity) hd hm hf hspan' hlip
  let s := m-(i+1)
  have hs : s<m := by dsimp [s]; omega
  have hindex : m-s=i+1 := by dsimp [s]; omega
  have hlevel : (m:ℝ)-(s:ℝ)=(i:ℝ)+1 := by
    rw [←Nat.cast_sub (show s≤m by omega),hindex,Nat.cast_add,Nat.cast_one]
  have himem : ((i:ℝ)+1)*d∈Icc d ((m:ℝ)*d) := by
    have hi' : (i:ℝ)+1≤m := by exact_mod_cast hi
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have hnear : |continuumEnergyPhase (E-((i:ℝ)+1)*d) l q-((-n:ℤ):ℝ)*Real.pi|≤(σ/(8*b))*l := by
    have heq : continuumEnergyPhase (E-((i:ℝ)+1)*d) l q-((-n:ℤ):ℝ)*Real.pi =
        -(f (((i:ℝ)+1)*d)-(n:ℝ)*Real.pi) := by
      dsimp [f]
      push_cast
      ring
    rw [heq,abs_neg]
    exact hn.trans hmesh
  have hg := hgap _ (henergy _ himem) l ⟨barrierHeight_pos j,hl⟩ q (-n) hnear m
  refine ⟨s,hs,?_⟩
  rw [perturbed_continuum_transfer_relative_step E t s hs]
  have hexp : (σ/(16*b))*l*(m:ℝ)=(σ/(16*b))*(2:ℝ)^j := by
    have hh := stepCount_mul_barrierHeight j
    calc
      _ = (σ/(16*b))*((m:ℝ)*l) := by ring
      _ = _ := by rw [hh]
  rw [hexp] at hg
  simpa only [j,d,m,q,l,hlevel] using hg

/-- Actual continuum step growth uniformly on every inner compact interval
of a box separated from the exceptional zeros of sin(sqrt E). -/
theorem eventually_continuum_block_relative_growth
    (a b σ ε : ℝ) (ha : 0<a) (hab : a≤b) (hσ : 0<σ) (hε : 0<ε)
    (hsine : ∀ E∈Icc a b, σ≤|Real.sin (Real.sqrt E)|) :
    ∀ᶠ t : ℕ in atTop, ∀ E∈Icc (a+ε) b,
      ∃ s : ℕ, s<stepCount (t+3) ∧
        Real.exp ((σ/(16*b))*(2:ℝ)^(t+3))≤
        ‖transfer (fun n => backgroundSite n+perturbationSite n) E
            (blockStart t+(s+1)*stepLength (t+3):ℕ) *
          (transfer (fun n => backgroundSite n+perturbationSite n) E
            (blockStart t+s*stepLength (t+3):ℕ))⁻¹‖ := by
  have hb : 0<b := ha.trans_le hab
  obtain ⟨l0,hl0,hlhalf,K,B,hK,hB,hgap⟩ := continuum_phase_gap_constants a b σ ha hab hσ hsine
  have hh := height_tendsto_zero.eventually (gt_mem_nhds hε)
  have hl := barrierHeight_tendsto_zero.eventually (gt_mem_nhds hl0)
  have hs := eventually_phase_span_large_general (1/(2*Real.sqrt b)) B (by positivity)
  have hm := eventually_phase_mesh_small_general K B (σ/(8*b)) K.coe_nonneg B.coe_nonneg (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and (hl.and (hs.and hm)))
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro t ht E hE
  have hall := hN (t+3) (by omega)
  exact continuum_block_relative_growth_of_phase_controls a b σ l0 E t ha hab hσ K B hK hB hgap
    ⟨by linarith [hall.1,hE.1],hE.2⟩ hall.2.1.le hall.2.2.1 hall.2.2.2

theorem constructed_step_endpoints_strictMono (t : ℕ) :
    StrictMono (fun s : ℕ => blockStart t+s*stepLength (t+3)) := by
  intro s r hsr
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hsr (stepLength_pos _)) _

/-- Finite initial changes include all capped continuum perturbations. -/
theorem eventually_continuum_block_relative_growth_tail_eq
    (u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ n, N≤n → u n=backgroundSite n+perturbationSite n)
    (a b σ ε : ℝ) (ha : 0<a) (hab : a≤b) (hσ : 0<σ) (hε : 0<ε)
    (hsine : ∀ E∈Icc a b, σ≤|Real.sin (Real.sqrt E)|) :
    ∀ᶠ t : ℕ in atTop, ∀ E∈Icc (a+ε) b,
      ∃ s : ℕ, s<stepCount (t+3) ∧
        Real.exp ((σ/(16*b))*(2:ℝ)^(t+3))≤
        ‖transfer u E (blockStart t+(s+1)*stepLength (t+3):ℕ) *
          (transfer u E (blockStart t+s*stepLength (t+3):ℕ))⁻¹‖ := by
  filter_upwards [eventually_continuum_block_relative_growth a b σ ε ha hab hσ hε hsine,
    eventually_ge_atTop N] with t ht htN
  intro E hE
  obtain ⟨s,hs,hg⟩ := ht E hE
  refine ⟨s,hs,?_⟩
  have haN : N≤blockStart t+s*stepLength (t+3) := by
    have hh := index_le_blockStart t
    omega
  have heq : blockStart t+(s+1)*stepLength (t+3)=
      (blockStart t+s*stepLength (t+3))+stepLength (t+3) := by ring
  rw [heq,continuumTransfer_relative_congr_tail u
    (fun n => backgroundSite n+perturbationSite n) E N _ _ hu haN,←heq]
  exact hg
end ACInstability.Transfer
