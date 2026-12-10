module
public import ACInstability.Spectral.MaximalMeasure
public import ACInstability.Spectral.UnboundedResolventAnalytic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Genuine finite maximal scalar spectral measures and their Lebesgue AC
support for the actual unbounded half-line Schrödinger operators. -/

public noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace LinearPMap
namespace ACInstability.Continuum
open ACInstability.Spectral

instance halfLineL2_separableSpace : TopologicalSpace.SeparableSpace HalfLineL2 := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SFinite halfLineMeasure := by unfold halfLineMeasure; infer_instance
  haveI : SecondCountableTopology (Lp ℂ 2 halfLineMeasure) := inferInstance
  infer_instance

@[expose] def schrodingerMeasure (boundary : LeftBoundary) (V : BoundedRealPotential) : Measure ℝ :=
  maximalMeasure (schrodingerPVM boundary V)

instance schrodingerMeasure_finite (boundary : LeftBoundary) (V : BoundedRealPotential) :
    IsFiniteMeasure (schrodingerMeasure boundary V) := maximalMeasure_finite _

theorem schrodingerMeasure_maximal (boundary : LeftBoundary) (V : BoundedRealPotential)
    (u : HalfLineL2) : (schrodingerPVM boundary V).diag u ≪ schrodingerMeasure boundary V :=
  vectorMeasure_absolutelyContinuous_maximal _ u

theorem schrodingerMeasure_least (boundary : LeftBoundary) (V : BoundedRealPotential)
    (ν : Measure ℝ) (hν : ∀ u : HalfLineL2, (schrodingerPVM boundary V).diag u ≪ ν) :
    schrodingerMeasure boundary V ≪ ν := maximalMeasure_absolutelyContinuous _ ν hν

@[expose] def schrodingerACSupport (boundary : LeftBoundary) (V : BoundedRealPotential) : Set ℝ :=
  maximalACSupport (schrodingerPVM boundary V)

theorem schrodingerACSupport_measurable (boundary : LeftBoundary) (V : BoundedRealPotential) :
    MeasurableSet (schrodingerACSupport boundary V) := maximalACSupport_measurable _

end ACInstability.Continuum
