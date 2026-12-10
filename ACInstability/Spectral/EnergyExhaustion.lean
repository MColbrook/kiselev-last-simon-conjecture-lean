module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace ACInstability.Spectral

@[expose] def continuumExceptionalEnergies : Set ℝ :=
  {E | 0≤E ∧ Real.sin (Real.sqrt E)=0}

theorem continuumExceptionalEnergies_volume_zero : volume continuumExceptionalEnergies=0 := by
  have hsub : continuumExceptionalEnergies ⊆ Set.range (fun n : ℤ => ((n:ℝ)*Real.pi)^2) := by
    intro E hE
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hE.2
    refine ⟨n,?_⟩
    change ((n:ℝ)*Real.pi)^2=E
    rw [hn,Real.sq_sqrt hE.1]
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

@[expose] def continuumGapDomain : Set ℝ := Ioi 0 \ continuumExceptionalEnergies

/-- Compact energy boxes with a positive lower sine bound exhaust all
positive energies except the countable exceptional set. The neighborhood
argument uses Mathlib's second-countable locally-null theorem. -/
theorem measure_continuumGapDomain_zero_of_boxes (μ : Measure ℝ)
    (hboxes : ∀ a b σ ε : ℝ, 0<a → a≤b → 0<σ → 0<ε →
      (∀ E∈Icc a b, σ≤|Real.sin (Real.sqrt E)|) → μ (Icc (a+ε) b)=0) :
    μ continuumGapDomain=0 := by
  apply measure_null_of_locally_null continuumGapDomain
  intro E hE
  have hEpos : 0<E := hE.1
  have hsine : Real.sin (Real.sqrt E) ≠ 0 := by
    intro h
    exact hE.2 ⟨hEpos.le,h⟩
  let σ := |Real.sin (Real.sqrt E)|/2
  have hσ : 0<σ := by dsimp [σ]; positivity
  let U : Set ℝ := Ioi 0∩{x : ℝ | σ < |Real.sin (Real.sqrt x)| }
  have hcont : Continuous (fun x : ℝ => |Real.sin (Real.sqrt x)|) :=
    (Real.continuous_sin.comp Real.continuous_sqrt).abs
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_lt continuous_const hcont)
  have hEU : E∈U := ⟨hEpos,by dsimp [σ]; linarith [abs_pos.mpr hsine]⟩
  obtain ⟨a,b,hEab,habN,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hEU)
  have hab : a≤b := hEab.1.trans hEab.2
  have ha : 0<a := (hsub (left_mem_Icc.mpr hab)).1
  have hs (F : ℝ) (hF : F∈Icc a b) : σ≤|Real.sin (Real.sqrt F)| :=
    (hsub hF).2.le
  have hstrict : a<E ∧ E<b := by
    simpa only [interior_Icc,mem_Ioo] using (mem_interior_iff_mem_nhds.mpr habN)
  let ε := (E-a)/2
  have hε : 0<ε := by dsimp [ε]; linarith [hstrict.1]
  refine ⟨Icc (a+ε) b, ?_,hboxes a b σ ε ha hab hσ hε hs⟩
  apply mem_nhdsWithin_of_mem_nhds
  apply Icc_mem_nhds (by dsimp [ε]; linarith [hstrict.1]) hstrict.2

theorem measure_positive_zero_of_continuum_gap_boxes (μ : Measure ℝ)
    (hμ : μ≪(volume : Measure ℝ))
    (hboxes : ∀ a b σ ε : ℝ, 0<a → a≤b → 0<σ → 0<ε →
      (∀ E∈Icc a b, σ≤|Real.sin (Real.sqrt E)|) → μ (Icc (a+ε) b)=0) :
    μ (Ioi 0)=0 := by
  have hgap := measure_continuumGapDomain_zero_of_boxes μ hboxes
  have hexc := hμ continuumExceptionalEnergies_volume_zero
  apply measure_mono_null (t:=continuumGapDomain∪continuumExceptionalEnergies)
  · intro E hE
    by_cases he : E∈continuumExceptionalEnergies
    · exact Or.inr he
    · exact Or.inl ⟨hE,he⟩
  · exact measure_union_null hgap hexc
end ACInstability.Spectral
