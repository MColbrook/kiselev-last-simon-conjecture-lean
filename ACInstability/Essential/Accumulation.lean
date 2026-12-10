module
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Distinct points approaching a nonisolated real set point, obtained from
a strictly decreasing sequence of positive distances. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
namespace ACInstability.Essential

theorem exists_injective_sequence_of_accumulation (S : Set ℝ) (E δ : ℝ) (hδ : 0<δ)
    (hacc : ∀ r : ℝ,0<r → ∃ t∈S,0 < |t-E| ∧ |t-E|<r) :
    ∃ t : ℕ → ℝ,Function.Injective t ∧ (∀ n,t n∈S ∧ |t n-E|<δ) ∧
      Tendsto (fun n => |t n-E|) atTop (nhds 0) := by
  let D : Set ℝ := {d | ∃ t∈S,d=|t-E| ∧ 0<d ∧ d<δ}
  have hD : D.Nonempty := by
    obtain ⟨t,ht,hpos,hlt⟩ := hacc δ hδ
    exact ⟨|t-E|,t,ht,rfl,hpos,hlt⟩
  have hglb : IsGLB D 0 := by
    constructor
    · intro d hd
      obtain ⟨t,ht,he,hpos,hlt⟩ := hd
      exact hpos.le
    · intro a ha
      by_contra hn
      have hapos : 0<a := lt_of_not_ge hn
      obtain ⟨t,ht,hpos,hlt⟩ := hacc (min δ a) (lt_min hδ hapos)
      have hd : |t-E|∈D := ⟨t,ht,rfl,hpos,hlt.trans_le (min_le_left _ _)⟩
      exact (not_lt_of_ge (ha hd)) (hlt.trans_le (min_le_right _ _))
  have hzero : (0 : ℝ)∉D := by
    rintro ⟨t,ht,he,hpos,hlt⟩
    exact (lt_irrefl 0) hpos
  obtain ⟨d,hanti,hpos,hlim,hd⟩ :=
    hglb.exists_seq_strictAnti_tendsto_of_notMem hzero hD
  choose t ht he hpos' hlt using hd
  refine ⟨t,?_,fun n => ⟨ht n,?_⟩,?_⟩
  · intro m n hmn
    apply hanti.injective
    rw [he m,he n,hmn]
  · rw [← he n]
    exact hlt n
  · simpa only [← he] using hlim

end ACInstability.Essential
