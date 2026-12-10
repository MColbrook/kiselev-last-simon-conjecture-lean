module
public import ACInstability.Continuum.Trace
public import ACInstability.Spectral.UnboundedResolventAnalytic
public import ACInstability.Spectral.RenormalizedCauchy

/-! The genuine square-integrable Weyl solution obtained from an exponential
boundary lift and the actual Dirichlet resolvent. Its first trace is exactly
one; membership statements concern the ordinary weak Sobolev spaces. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum

@[expose] def weylCayley (V : BoundedRealPotential) : CayleyRealization (dirichletSchrodinger V) :=
  cayleyRealization (dirichletSchrodinger_isSelfAdjoint V)

@[expose] def weylForcing (V : BoundedRealPotential) (z : ℂ) : HalfLineL2 :=
  V.operator boundaryLift-boundaryLift-z • boundaryLift

@[expose] def weylCorrection (V : BoundedRealPotential) (z : ℂ) : HalfLineL2 :=
  (weylCayley V).totalResolvent z (weylForcing V z)

@[expose] def weylSolution (V : BoundedRealPotential) (z : ℂ) : HalfLineL2 :=
  boundaryLift-weylCorrection V z

theorem weylCorrection_mem_domain (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylCorrection V z ∈ (dirichletSchrodinger V).domain := by
  rw [weylCorrection, (weylCayley V).totalResolvent_eq z hz]
  exact (weylCayley V).resolventOperator_mem_domain z hz _

theorem weylCorrection_mem_H10 (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylCorrection V z ∈ sobolevH10 :=
  ((mem_dirichletSchrodinger_domain_iff V _).mp (weylCorrection_mem_domain V z hz)).1

theorem weylCorrection_mem_H2 (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylCorrection V z ∈ sobolevH2 :=
  ((mem_dirichletSchrodinger_domain_iff V _).mp (weylCorrection_mem_domain V z hz)).2

theorem weylSolution_mem_H1 (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylSolution V z ∈ sobolevH1 :=
  sobolevH1.sub_mem boundaryLift_mem_H1 (sobolevH10_le_H1 (weylCorrection_mem_H10 V z hz))

theorem weylSolution_mem_H2 (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylSolution V z ∈ sobolevH2 :=
  sobolevH2.sub_mem boundaryLift_mem_H2 (weylCorrection_mem_H2 V z hz)

theorem weylSolution_trace (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    trace ⟨weylSolution V z, weylSolution_mem_H1 V z hz⟩=1 := by
  have heq : (⟨weylSolution V z, weylSolution_mem_H1 V z hz⟩ : sobolevH1)=
      ⟨boundaryLift,boundaryLift_mem_H1⟩-
      ⟨weylCorrection V z,sobolevH10_le_H1 (weylCorrection_mem_H10 V z hz)⟩ := Subtype.ext rfl
  change traceLinear ⟨weylSolution V z, weylSolution_mem_H1 V z hz⟩=1
  rw [heq, map_sub]
  change trace ⟨boundaryLift,boundaryLift_mem_H1⟩-
    trace ⟨weylCorrection V z,sobolevH10_le_H1 (weylCorrection_mem_H10 V z hz)⟩=1
  rw [trace_boundaryLift, trace_H10 ⟨weylCorrection V z,weylCorrection_mem_H10 V z hz⟩,
    sub_zero]

theorem weylSolution_ne_zero (V : BoundedRealPotential) (z : ℂ) (hz : z.im ≠ 0) :
    weylSolution V z ≠ 0 := by
  intro hzero
  have heq : (⟨weylSolution V z,weylSolution_mem_H1 V z hz⟩ : sobolevH1)=0 :=
    Subtype.ext hzero
  have h := weylSolution_trace V z hz
  change traceLinear ⟨weylSolution V z,weylSolution_mem_H1 V z hz⟩=1 at h
  rw [heq, map_zero] at h
  exact zero_ne_one h

theorem weylForcing_sub (V : BoundedRealPotential) (z w : ℂ) :
    weylForcing V z=weylForcing V w-(z-w) • boundaryLift := by
  unfold weylForcing
  module

theorem weylSolution_resolvent_identity (V : BoundedRealPotential) (z w : ℂ)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    weylSolution V z=weylSolution V w+(z-w) •
      (weylCayley V).totalResolvent z (weylSolution V w) := by
  have hr := ((weylCayley V).resolventOperator_isResolvent
    (dirichletSchrodinger_isSelfAdjoint V) z hz).sub_eq
      ((weylCayley V).resolventOperator_isResolvent
        (dirichletSchrodinger_isSelfAdjoint V) w hw)
  rw [← (weylCayley V).totalResolvent_eq z hz,
    ← (weylCayley V).totalResolvent_eq w hw] at hr
  have happ := congrArg (fun T : HalfLineL2 →L[ℂ] HalfLineL2 => T (weylForcing V w)) hr
  change (weylCayley V).totalResolvent z (weylForcing V w)-
      (weylCayley V).totalResolvent w (weylForcing V w)=
      (z-w) • (weylCayley V).totalResolvent z
        ((weylCayley V).totalResolvent w (weylForcing V w)) at happ
  simp only [weylSolution, weylCorrection]
  rw [weylForcing_sub V z w, map_sub, map_smul, map_sub]
  linear_combination (norm := module) -happ

end ACInstability.Continuum
