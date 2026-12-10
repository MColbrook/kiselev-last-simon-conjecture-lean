/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.SubmissionDefinitions
public import ACInstability.Transfers.ExactPhaseRegularity
public import ACInstability.Background.ExactArcsine
public import ACInstability.Transfers.ExactHyperbolic
public import ACInstability.SourceConsequences

/-! Literal proof-side adapters for the separately reviewed Mathlib-only
phase, arcsine, hyperbolic-spectrum, product and spatial-mean interfaces.
No interface conclusion is supplied as a hypothesis. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.L2Operator
namespace ACInstability.Palomar

theorem continuumOscillator_actual (v E t : ℝ) :
    continuumOscillator v E t = ContinuumTransfer.constantTransfer v E t := rfl

theorem continuumMonodromy_actual (l : ℝ) (q : ℕ) (E : ℝ) :
    continuumMonodromy l q E = Background.continuumPeriod E l q := rfl

theorem continuumBracket_actual : continuumBracket = Transfer.sourceBracket := rfl
theorem continuumZ_actual : continuumZ = Transfer.sourceZ := rfl

theorem discretePhaseCorrection_actual : discretePhaseCorrection = Transfer.discreteBeta := by
  funext p
  simp only [discretePhaseCorrection,Transfer.discreteBeta,Transfer.discreteWave,Nat.cast_ofNat]

theorem halfTrace_actual (M : RealTransferMatrix) : halfTrace M=Matrix.trace M/2 := by
  norm_num [halfTrace]

theorem phase_source_facts : PhaseSourceFacts := by
  unfold PhaseSourceFacts
  rw [continuumBracket_actual,continuumZ_actual,discretePhaseCorrection_actual]
  simp_rw [continuumMonodromy_actual,halfTrace_actual]
  refine ⟨?_,Transfer.sourceBracket_contDiffOn,Transfer.sourceZ_contDiffOn,?_,?_,
    Transfer.sourceZ_tendsto_uniformly,Transfer.sourceZ_principal_regularities⟩
  · simpa only [Nat.cast_ofNat] using Transfer.discreteBeta_contDiffOn_all
  · intro E hE
    exact ⟨Transfer.sourceZ_zero E hE,fun t => Transfer.sourceBracket_zero E t hE⟩
  · intro E l hE hlE
    refine ⟨Transfer.sourceZ_norm_pos E l hE hlE,?_,?_⟩
    · simpa only [Nat.cast_ofNat] using Transfer.sourceZ_norm_sq E l hE hlE
    · intro q _hq
      exact ⟨Transfer.continuumPeriod_complex_trace E l q hE hlE,
        Transfer.continuumPeriod_principal_arg_phase E l q hE hlE⟩

theorem arcsine_source_facts : ExactArcsineSourceFacts := by
  intro q hq
  constructor
  · intro m ε hε hε1
    have heq :
        Ico ((m:ℝ)*Real.pi/(q:ℝ)) (((m:ℝ)+1)*Real.pi/(q:ℝ)) ∩
          {k : ℝ | |Real.sin ((q:ℝ)*k)|<ε} =
        {k : ℝ | (m:ℝ)*Real.pi/(q:ℝ)≤k ∧
          k<((m:ℝ)+1)*Real.pi/(q:ℝ) ∧ |Real.sin ((q:ℝ)*k)|<ε} := by
      ext k
      simp only [mem_inter_iff,mem_Ico,mem_setOf_eq,and_assoc]
    rw [heq]
    simpa only [Nat.cast_ofNat] using Background.full_sine_period_volume q hq m ε hε hε1
  · intro a b hab
    refine ⟨?_,?_⟩
    · simpa only [Nat.cast_ofNat] using Background.full_sine_period_count q hq a b hab
    · intro x hx
      have h := Background.full_sine_period_cover q hq a b x hx
      exact ⟨⌊(q:ℝ)*x/Real.pi⌋,h.1,h.2⟩

theorem hyperbolicTraceSign_actual (M : RealTransferMatrix) :
    hyperbolicTraceSign M=Transfer.hyperbolicSign M := by
  simp only [hyperbolicTraceSign,halfTrace_actual,Transfer.hyperbolicSign]

theorem hyperbolic_source_facts : HyperbolicSourceFacts := by
  intro M hdet hgap
  rw [halfTrace_actual] at hgap
  obtain ⟨hg,hcos,hsinh,_hsum,_hprod⟩ := Transfer.hyperbolic_parameter M hgap
  obtain ⟨_hg,_hsinh,hspec,hpow⟩ := Transfer.exact_hyperbolic_spectrum M hdet hgap
  refine ⟨Transfer.hyperbolicExponent M,hg,?_,?_,?_,?_⟩
  · simpa only [halfTrace_actual] using hcos
  · simpa only [halfTrace_actual] using hsinh
  · rw [show M.map Complex.ofReal=M.map (algebraMap ℝ ℂ) from rfl]
    simpa only [hyperbolicTraceSign_actual,Complex.ofReal_mul] using hspec
  · exact hpow

theorem elementary_source_facts : ElementarySourceFacts := by
  refine ⟨?_,Source.discrete_squared_mean_bound,Source.continuum_squared_mean_bound⟩
  intro C hC
  simpa only [Nat.cast_ofNat] using Source.background_product_multipliable C hC
end ACInstability.Palomar
