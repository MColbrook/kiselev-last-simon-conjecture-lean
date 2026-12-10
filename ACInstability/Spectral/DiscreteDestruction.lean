module
public import ACInstability.Spectral.EndpointCriterion
public import ACInstability.Transfers.DiscreteStage
public import ACInstability.Potentials.Bounded
public import Mathlib.Topology.Instances.Rat

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open ACInstability.Transfer
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator
namespace ACInstability.Spectral

/-- No AC density remains on any compact subinterval of the free band,
including after arbitrary finite initial changes to the perturbed potential. -/
theorem discreteACSupport_compact_null_of_tail_eq
    (v : ℕ →ᵇ ℝ) (N : ℕ)
    (hv : ∀ n, N≤n → v n=backgroundSite n+perturbationSite n)
    (R : ℝ) (hR : R<2) : volume (Icc (-R) R∩discreteACSupport v)=0 := by
  apply discreteACSupport_null_of_eventual_endpoint_growth v (Icc (-R) R) measurableSet_Icc
    (fun t => stepCount (t+3)) (fun t => Real.exp ((2:ℝ)^(t+3)/8))
    (fun t s => blockStart t+s*stepLength (t+3))
    (eventually_discrete_block_relative_growth_tail_eq v N hv R hR)
  simpa only [Function.comp_def] using exponential_growth_div_endpoints_tendsto_atTop.comp
    (tendsto_add_atTop_nat 3)

theorem discreteACSupport_freeBand_null_of_tail_eq
    (v : ℕ →ᵇ ℝ) (N : ℕ)
    (hv : ∀ n, N≤n → v n=backgroundSite n+perturbationSite n) :
    volume (Ioo (-2:ℝ) 2∩discreteACSupport v)=0 := by
  let Q : Type := {q : ℚ // (q:ℝ)<2}
  have hsub : Ioo (-2:ℝ) 2∩discreteACSupport v ⊆
      ⋃ q : Q, Icc (-(q.val:ℝ)) (q.val:ℝ)∩discreteACSupport v := by
    intro E hE
    have hab : |E|<2 := abs_lt.mpr hE.1
    obtain ⟨q,hqlo,hqhi⟩ := exists_rat_btwn hab
    apply mem_iUnion.mpr
    refine ⟨⟨q,hqhi⟩, ⟨?_,hE.2⟩⟩
    constructor <;> linarith [neg_abs_le E,le_abs_self E]
  apply measure_mono_null hsub
  apply measure_iUnion_null
  intro q
  exact discreteACSupport_compact_null_of_tail_eq v N hv q.val q.property

theorem perturbed_discreteACSupport_freeBand_null :
    volume (Ioo (-2:ℝ) 2∩discreteACSupport (boundedBackground+boundedPerturbation))=0 := by
  apply discreteACSupport_freeBand_null_of_tail_eq _ 0
  intro n hn
  rfl

theorem capped_discreteACSupport_freeBand_null (J : ℕ) :
    volume (Ioo (-2:ℝ) 2∩discreteACSupport (boundedBackground+boundedCappedPerturbation J))=0 := by
  apply discreteACSupport_freeBand_null_of_tail_eq _ (blockStart J)
  intro n hn
  simp only [BoundedContinuousFunction.add_apply, boundedBackground_apply,
    boundedCappedPerturbation_apply,cappedPerturbationSite_eq_on_tail J n hn]
end ACInstability.Spectral
