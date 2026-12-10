module

public import ACInstability.Submission.RemainingFormulas
public import ACInstability.Floquet.GapSeparation

/-! Literal adapter for the independently reviewed full gap-geometry
statement. The phase conversion is an identity of functions; the actual
global exponential monodromy is preserved even outside the regular box. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
namespace ACInstability.Submission

theorem periodicGapSet_actual (P : ℝ → Palomar.RealTransferMatrix) :
    Palomar.periodicGapSet P = Floquet.transferGapSet P := rfl

theorem gapComponentGeometry_actual
    (P : ℝ → Palomar.RealTransferMatrix) (phi : ℝ → ℝ)
    (u v g : ℝ) (box : Set ℝ) (x : ℝ) :
    Palomar.GapComponentGeometry P phi u v g box x ↔
      Floquet.ComponentGeometry P phi u v g box x := Iff.rfl

theorem uniformGapGeometry_actual (P : ℝ → ℕ → ℝ → Palomar.RealTransferMatrix)
    (phi : ℝ → ℕ → ℝ → ℝ) (D : Set ℝ) :
    Palomar.UniformGapGeometry P phi D ↔ Floquet.UniformGapGeometry P phi D := Iff.rfl

theorem discreteGeometryPhase_actual (l : ℝ) (q : ℕ) (E : ℝ) :
    Palomar.discreteGeometryPhase l q E = -Transfer.discreteEnergyPhase E l q := by
  rw [Palomar.discreteGeometryPhase,Palomar.discretePhaseCorrection_actual]
  rfl

theorem continuumGeometryPhase_actual (l : ℝ) (q : ℕ) (E : ℝ) :
    Palomar.continuumGeometryPhase l q E = Transfer.continuumEnergyPhase E l q := by
  rw [Palomar.continuumGeometryPhase,Palomar.continuumZ_actual,
    Transfer.sourceZ_im,Transfer.sourceZ_re]
  rfl

theorem uniform_periodic_gap_geometry_certificate :
    Palomar.UniformGapGeometry (fun l q E => Palomar.discreteMonodromy l q E)
      Palomar.discreteGeometryPhase (Ioo (-2:ℝ) 2) ∧
    Palomar.UniformGapGeometry (fun l q E => Palomar.continuumMonodromy l q E)
      Palomar.continuumGeometryPhase {E : ℝ | 0<E ∧ Real.sin (Real.sqrt E)≠0} := by
  constructor
  · rw [uniformGapGeometry_actual]
    have hphase : Palomar.discreteGeometryPhase =
        (fun l q E => -Transfer.discreteEnergyPhase E l q) := by
      funext l q E
      exact discreteGeometryPhase_actual l q E
    rw [hphase]
    exact Floquet.discrete_uniform_gap_geometry
  · rw [uniformGapGeometry_actual]
    have hphase : Palomar.continuumGeometryPhase =
        (fun l q E => Transfer.continuumEnergyPhase E l q) := by
      funext l q E
      exact continuumGeometryPhase_actual l q E
    rw [hphase]
    exact Floquet.continuum_uniform_gap_geometry
end ACInstability.Submission
