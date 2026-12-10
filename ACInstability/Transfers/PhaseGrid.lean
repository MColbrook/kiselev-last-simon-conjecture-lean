module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-! Energy-independent finite grids sample a phase close to a multiple of pi.
The chosen grid index may depend on the energy; the grid itself does not. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace ACInstability.Transfer

theorem exists_pi_multiple_between (a b : ℝ) (h : Real.pi≤b-a) :
    ∃ n : ℤ, a≤(n:ℝ)*Real.pi ∧ (n:ℝ)*Real.pi≤b := by
  refine ⟨Int.ceil (a/Real.pi), ?_, ?_⟩
  · exact (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
  · have hc := Int.ceil_lt_add_one (a/Real.pi)
    have ht : (Int.ceil (a/Real.pi):ℝ)*Real.pi < a+Real.pi := by
      apply (lt_div_iff₀ Real.pi_pos).mp
      convert hc using 1 <;> field_simp <;> ring
    linarith

theorem exists_grid_close (m : ℕ) (d x : ℝ) (hd : 0<d)
    (hx : d≤x ∧ x≤(m:ℝ)*d) :
    ∃ s : ℕ, s<m ∧ |x-((s:ℝ)+1)*d|≤d := by
  let k := Nat.floor (x/d)
  have hx0 : 0≤x := hd.le.trans hx.1
  have hk1 : 1≤k := (Nat.one_le_floor_iff (x/d)).mpr ((le_div_iff₀ hd).mpr (by simpa using hx.1))
  have hkm : k≤m := Nat.floor_le_of_le ((div_le_iff₀ hd).mpr hx.2)
  have hklo := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx0 hd.le))
  have hkhi := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))
  refine ⟨k-1, by omega, ?_⟩
  have hcast : ((k-1:ℕ):ℝ)+1=(k:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hk1
  rw [hcast, abs_of_nonneg (by dsimp [k] at ⊢; linarith)]
  dsimp [k] at ⊢
  nlinarith

/-- A continuous increasing phase whose range spans pi is sampled to within
`B*d` on the actual perturbation heights `d,2d,...,md`. -/
theorem exists_grid_phase_near (f : ℝ → ℝ) (B d : ℝ) (m : ℕ)
    (hB : 0≤B) (hd : 0<d) (hm : 1≤m)
    (hf : ContinuousOn f (Icc d ((m:ℝ)*d)))
    (hspan : Real.pi ≤ f ((m:ℝ)*d)-f d)
    (hlip : ∀ x∈Icc d ((m:ℝ)*d), ∀ y∈Icc d ((m:ℝ)*d),
      |f x-f y|≤B*|x-y|) :
    ∃ s : ℕ, s<m ∧ ∃ n : ℤ, |f (((s:ℝ)+1)*d)-(n:ℝ)*Real.pi|≤B*d := by
  have hdm : d≤(m:ℝ)*d := by
    have hm' : (1:ℝ)≤m := by exact_mod_cast hm
    nlinarith
  obtain ⟨n, hnlo, hnhi⟩ := exists_pi_multiple_between (f d) (f ((m:ℝ)*d)) hspan
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hdm hf ⟨hnlo, hnhi⟩
  obtain ⟨s, hs, hclose⟩ := exists_grid_close m d x hd hx
  refine ⟨s, hs, n, ?_⟩
  have hsreal : ((s:ℝ)+1)≤m := by exact_mod_cast hs
  have hsmem : ((s:ℝ)+1)*d∈Icc d ((m:ℝ)*d) := by
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have hl := hlip (((s:ℝ)+1)*d) hsmem x hx
  rw [hfx] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hclose) hB)
end ACInstability.Transfer
