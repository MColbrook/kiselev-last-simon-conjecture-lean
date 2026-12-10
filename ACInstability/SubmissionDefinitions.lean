/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Order.Interval.Finset.Floor

/-!
Pure statement interfaces, duplicated literally in the Mathlib-only Challenge.
This module is imported only by proof-side modules. No main spectral conclusion
is assumed. A spectral-support certificate must supply actual self-adjoint
operator and spectral-measure data satisfying the displayed characterizations.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap ENNReal NNReal BigOperators

namespace ACInstability.Palomar

/-- The source cap height `h_(J+3)=(J+3)/2^((J+3)²)`, with natural
`J` shifted by three. Its value is explicit and independent of proof imports. -/
def capHeight (J : ℕ) : ℝ :=
  ((J+3:ℕ):ℝ) / (((2:ℕ)^((J+3)*(J+3)):ℕ):ℝ)

/-- The actual start `X_(J+3)` of block `J+3`, as the exact sum of
the preceding block lengths `m_j² q_j`. -/
def capStart (J : ℕ) : ℕ :=
  ∑ t ∈ Finset.range J, ((4:ℕ)^(t+3))^2*(2:ℕ)^((t+3)*(t+3))

/-- A named proof for the literal square-integrability exponent. -/
theorem lpExponentAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩

/-- The literal exponent2, with a named proof in its numeral instance so
the independently elaborated interfaces have identical definitions. -/
abbrev lpExponent : ℝ≥0∞ := @OfNat.ofNat ℝ≥0∞ 2
  (@instOfNatAtLeastTwo ℝ≥0∞ 2
    (@AddMonoidWithOne.toNatCast ℝ≥0∞
      (@AddCommMonoidWithOne.toAddMonoidWithOne ℝ≥0∞ ENNReal.instAddCommMonoidWithOne))
    lpExponentAtLeastTwo)

/-- Complex square-summable sequences; coordinate `n` is paper site `n+1`. -/
abbrev LatticeSpace := lp (fun _ : ℕ => ℂ) lpExponent

/-- Lebesgue measure on the actual open positive half-line. -/
def halfMeasure : Measure ℝ := volume.restrict (Ioi (0:ℝ))

/-- The actual complex Hilbert space `L²((0,∞))`, with a.e. equivalence. -/
abbrev HalfLineSpace := Lp ℂ lpExponent halfMeasure

/-- Compact smooth complex test functions supported strictly inside `(0,∞)`. -/
abbrev HalfLineTest := TestFunction (⟨Ioi (0:ℝ),isOpen_Ioi⟩ : Opens ℝ) ℂ ⊤

/-- Distributional first derivative. The conjugate-linear first inner-product
slot gives an equivalent standard complex test-function formulation. -/
def WeakDerivative (u g : HalfLineSpace) : Prop :=
  ∀ φ : HalfLineTest,
    (∫ x, inner ℂ (u x) (deriv φ x) ∂halfMeasure)=
      -(∫ x, inner ℂ (g x) (φ x) ∂halfMeasure)

/-- The ordinary H¹ trace at zero, represented explicitly by integration
against `exp(-x)`: integration by parts gives `u(0)=∫exp(-x)(u-u')`.
It is used only when `g` is the actual L² weak derivative of `u`. -/
def traceOf (u g : HalfLineSpace) : ℂ :=
  ∫ x, (Real.exp (-x):ℂ)*(u x-g x) ∂halfMeasure

/-- A fixed real discrete endpoint condition. `some b` means virtual value
`u₀=b u₁`; `none` means `u₁=0` and reindexes the surviving sites from site2. -/
def latticeBoundaryPotential (v : ℕ → ℝ) (β : Option ℝ) (n : ℕ) : ℝ :=
  match β with
  | some b => v n+if n=0 then b else 0
  | none => v (n+1)

/-- The exact Jacobi graph, with unit off-diagonals and its endpoint convention. -/
def jacobiGraph (v : ℕ → ℝ) (β : Option ℝ) (u f : LatticeSpace) : Prop :=
  f 0=u 1+(latticeBoundaryPotential v β 0:ℂ)*u 0 ∧
  ∀ n : ℕ, f (n+1)=u n+u (n+2)+(latticeBoundaryPotential v β (n+1):ℂ)*u (n+1)

/-- The exact differential graph on H²: `g=u'`, `h=u''` are L² weak
derivatives and `f=-h+Vu` a.e. `none` is Dirichlet; `some b` is
`u'(0)=b u(0)`. Infinity has no supplied boundary condition. -/
def schrodingerGraph (V : ℝ → ℝ) (β : Option ℝ) (u f : HalfLineSpace) : Prop :=
  ∃ g h : HalfLineSpace, WeakDerivative u g ∧ WeakDerivative g h ∧
    (match β with
     | none => traceOf u g=0
     | some b => traceOf g h=(b:ℂ)*traceOf u g) ∧
    (fun x => f x) =ᵐ[halfMeasure] (fun x => -h x+(V x:ℂ)*u x)

section Spectral
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An ordinary real projection-valued measure. The scalar diagonal fields
are genuine countably additive finite measures; their weld determines the
projections, which are normalized and multiplicative under intersection. -/
structure SpectralPVM where
  proj : ∀ B : Set ℝ, MeasurableSet B → (H →L[ℂ] H)
  diag : H → Measure ℝ
  diag_finite : ∀ u : H, IsFiniteMeasure (diag u)
  inner_proj : ∀ (B : Set ℝ) (hB : MeasurableSet B) (u : H),
    inner ℂ u (proj B hB u)=(((diag u B).toReal:ℝ):ℂ)
  proj_univ : proj univ MeasurableSet.univ=ContinuousLinearMap.id ℂ H
  proj_inter : ∀ (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C),
    proj B hB*proj C hC=proj (B∩C) (hB.inter hC)

variable {H}

/-- The graph is exactly that of this densely defined self-adjoint operator. -/
def IsSelfAdjointGraph (G : H → H → Prop) : Prop :=
  ∃ A : H →ₗ.[ℂ] H, Dense (A.domain:Set H) ∧ IsSelfAdjoint A ∧
    ∀ u f : H, G u f ↔ ∃ hu : u ∈ A.domain, A ⟨u,hu⟩=f

/-- Genuine spectral resolution of the specified graph: for every nonreal
`z`, a bounded two-sided inverse of `A-z` has precisely the scalar Cauchy
integrals of this PVM. This condition refers to every Hilbert-space vector. -/
def IsSpectralResolution (G : H → H → Prop) (P : SpectralPVM H) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 → ∃ R : H →L[ℂ] H,
    (∀ u : H, G (R u) (u+z • R u)) ∧
    (∀ u f : H, G u f → R (f-z • u)=u) ∧
    (∀ u : H, Integrable (fun E : ℝ => ((E:ℂ)-z)⁻¹) (P.diag u)) ∧
    (∀ u : H, (∫ E : ℝ, ((E:ℂ)-z)⁻¹ ∂P.diag u)=inner ℂ u (R u))

/-- A finite scalar measure of maximal spectral type has exactly the null
Borel sets of the actual spectral projections. -/
def IsMaximalScalarMeasure (P : SpectralPVM H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ (B : Set ℝ) (hB : MeasurableSet B),
    μ B=0 ↔ P.proj B hB=0

/-- Ordinary AC support modulo Lebesgue null sets, certified by an actual
self-adjoint graph, its resolvent-characterized PVM and a finite maximal
scalar measure. `S=∅` asserts vanishing AC spectrum, not empty spectrum. -/
def HasACSupport (G : H → H → Prop) (S : Set ℝ) : Prop :=
  IsSelfAdjointGraph G ∧ ∃ P : SpectralPVM H, IsSpectralResolution G P ∧
    ∃ μ : Measure ℝ, IsMaximalScalarMeasure P μ ∧
      ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E ↔ E ∈ S

end Spectral

/-- Boundedness and pointwise decay for a lattice potential. -/
def BoundedDecayNat (v : ℕ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ n : ℕ, |v n| ≤ B) ∧ Tendsto v atTop (nhds 0)

/-- Measurability, boundedness on `[0,∞)` and pointwise tail decay. -/
def BoundedDecayHalfLine (V : ℝ → ℝ) : Prop :=
  Measurable V ∧ (∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → |V x| ≤ B) ∧
    Tendsto V atTop (nhds 0)

/-- Exact Dirichlet quadratic form on H¹₀, whose domain is `WeakDerivative
u g` and `traceOf u g=0`. -/
def dirichletForm (V : ℝ → ℝ) (u g : HalfLineSpace) : ℝ :=
  (∫ x, ‖g x‖^2 ∂halfMeasure)+(∫ x, V x*‖u x‖^2 ∂halfMeasure)

/-- The displayed form represents the actual Dirichlet graph on its domain. -/
def RepresentsDirichletForm (V : ℝ → ℝ) : Prop :=
  ∀ u du v dv f : HalfLineSpace, WeakDerivative u du → traceOf u du=0 →
    WeakDerivative v dv → schrodingerGraph V none v f →
    inner ℂ u f=inner ℂ du dv+
      ∫ x, (V x:ℂ)*inner ℂ (u x) (v x) ∂halfMeasure

/-- Both actual Dirichlet forms dominate the free form, with `ε=1,c=0`. -/
def FormComparison (V W : ℝ → ℝ) : Prop :=
  RepresentsDirichletForm V ∧ RepresentsDirichletForm (fun x => V x+W x) ∧
  ∀ u g : HalfLineSpace, WeakDerivative u g → traceOf u g=0 →
    Integrable (fun x => V x*‖u x‖^2) halfMeasure ∧
    Integrable (fun x => (V x+W x)*‖u x‖^2) halfMeasure ∧
    (∫ x, ‖g x‖^2 ∂halfMeasure) ≤ dirichletForm V u g ∧
    (∫ x, ‖g x‖^2 ∂halfMeasure) ≤ dirichletForm (fun x => V x+W x) u g

/-- The same capped perturbation for all exponents; natural `J` means the
paper's index `J+3`. -/
def capNat (w : ℕ → ℝ) (J n : ℕ) : ℝ := min (w n) (capHeight J)

/-- Literal half-line cap for Remark4.1, with the background left fixed. -/
def capHalfLine (W : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ := min (W x) (capHeight J)

/-- Analytic properties of one common lattice/continuum witness. All real
exponents `p>1` quantify after these four potentials have been chosen. -/
def AnalyticWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  BoundedDecayNat v ∧ BoundedDecayNat w ∧
  BoundedDecayHalfLine V ∧ BoundedDecayHalfLine W ∧
  (∀ n : ℕ, 0 ≤ v n ∧ 0 ≤ w n) ∧
  (∀ x : ℝ, 0 ≤ x → 0 ≤ V x ∧ 0 ≤ W x) ∧
  Antitone w ∧ AntitoneOn W (Ici (0:ℝ)) ∧
  (∀ p : ℝ, 1 < p → Summable (fun n => w n^p) ∧
    MemLp W (ENNReal.ofReal p) halfMeasure) ∧
  (¬ Summable w) ∧ (∫⁻ x, ENNReal.ofReal (W x) ∂halfMeasure)=∞ ∧
  (∀ n : ℕ, ∀ x ∈ Ico (n:ℝ) (n+1), V x=v n ∧ W x=w n) ∧
  w 0=capHeight 0 ∧
  eVariationOn w univ=ENNReal.ofReal (capHeight 0) ∧
  eVariationOn W (Ici (0:ℝ))=ENNReal.ofReal (capHeight 0) ∧
  (¬ Summable (fun n => v n^2)) ∧
  (¬ IntegrableOn (fun x => V x^2) (Ioi (0:ℝ)))

/-- Every fixed left boundary has the specified full AC support; boundary
parameters quantify before their a.e. energy statements inside certificates. -/
def SpectralWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  (∀ β : Option ℝ,
    HasACSupport (jacobiGraph v β) (Ioo (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    HasACSupport (jacobiGraph (fun n => v n+w n) β) ∅ ∧
    ∀ J : ℕ, HasACSupport (jacobiGraph (fun n => v n+capNat w J n) β) ∅) ∧
  (∀ β : Option ℝ,
    HasACSupport (schrodingerGraph V β) (Ioi (0:ℝ)) ∧
    HasACSupport (schrodingerGraph (fun x => V x+W x) β) ∅ ∧
    ∀ J : ℕ, HasACSupport (schrodingerGraph (fun x => V x+capHalfLine W J x) β) ∅)

/-- Fixed-background caps, all their qualitative properties, exact supremum
and variation values, and convergence for every fixed real exponent `p>1`. -/
def CappedWitness (w : ℕ → ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ J : ℕ,
    BoundedDecayNat (capNat w J) ∧ BoundedDecayHalfLine (capHalfLine W J) ∧
    (∀ n : ℕ, 0 ≤ capNat w J n) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ capHalfLine W J x) ∧
    Antitone (capNat w J) ∧ AntitoneOn (capHalfLine W J) (Ici (0:ℝ)) ∧
    (∀ p : ℝ, 1 < p → Summable (fun n => capNat w J n^p) ∧
      MemLp (capHalfLine W J) (ENNReal.ofReal p) halfMeasure) ∧
    (¬ Summable (capNat w J)) ∧
    (∫⁻ x, ENNReal.ofReal (capHalfLine W J x) ∂halfMeasure)=∞ ∧
    IsGreatest (range (fun n : ℕ => ‖capNat w J n‖)) (capHeight J) ∧
    IsGreatest (range (fun x : ℝ≥0 => ‖capHalfLine W J x‖)) (capHeight J) ∧
    eVariationOn (capNat w J) univ=ENNReal.ofReal (capHeight J) ∧
    eVariationOn (capHalfLine W J) (Ici (0:ℝ))=ENNReal.ofReal (capHeight J) ∧
    (∀ n : ℕ, capStart J ≤ n → capNat w J n=w n) ∧
    (∀ x : ℝ, (capStart J:ℝ) ≤ x → capHalfLine W J x=W x)) ∧
  Tendsto (fun J : ℕ => capHeight J) atTop (nhds 0) ∧
  ∀ p : ℝ, 1 < p →
    Tendsto (fun J : ℕ => lpNorm (capNat w J) (ENNReal.ofReal p) Measure.count)
      atTop (nhds 0) ∧
    Tendsto (fun J : ℕ => lpNorm (capHalfLine W J) (ENNReal.ofReal p) halfMeasure)
      atTop (nhds 0)

section Essential
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {H}

/-- A standard normalized weak-null Weyl sequence for this exact graph.
The residual uses the actual graph values, with complex energy scalar. -/
def HasSingularSequence (G : H → H → Prop) (E : ℝ) : Prop :=
  ∃ u f : ℕ → H,
    (∀ n : ℕ, G (u n) (f n)) ∧
    Tendsto (fun n => ‖u n‖) atTop (nhds 1) ∧
    (∀ g : H, Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) ∧
    Tendsto (fun n => ‖f n-(E:ℂ) • u n‖) atTop (nhds 0)

/-- The genuine singular-sequence essential spectrum of a densely defined
self-adjoint graph, with equality as sets of real energies. -/
def HasEssentialSpectrum (G : H → H → Prop) (S : Set ℝ) : Prop :=
  IsSelfAdjointGraph G ∧ ∀ E : ℝ, HasSingularSequence G E ↔ E ∈ S
/-- Failure of a bounded two-sided inverse for the actual graph at a real
energy. This is the ordinary spectral-point condition. -/
def IsRealSpectralPoint (G : H → H → Prop) (E : ℝ) : Prop :=
  ¬ ∃ R : H →L[ℂ] H,
    (∀ u : H, G (R u) (u+(E:ℂ) • R u)) ∧
    (∀ u f : H, G u f → R (f-(E:ℂ) • u)=u)

/-- An actual nonzero eigenvector of the specified graph. -/
def HasNonzeroEigenvector (G : H → H → Prop) (E : ℝ) : Prop :=
  ∃ u : H, u ≠ 0 ∧ G u ((E:ℂ) • u)

/-- For a linear self-adjoint graph this span is its actual eigenspace. -/
def eigenvectorSpan (G : H → H → Prop) (E : ℝ) : Submodule ℂ H :=
  Submodule.span ℂ {u : H | G u ((E:ℂ) • u)}

/-- Isolation among actual real spectral points. The graph is self-adjoint
in the witnesses, so its spectrum lies on the real axis. -/
def IsIsolatedRealSpectralPoint (G : H → H → Prop) (E : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ F : ℝ,
    |F-E| < r → IsRealSpectralPoint G F → F=E

/-- Every spectral point outside the essential set is an isolated eigenvalue
with nonzero finite-dimensional eigenspace. -/
def DiscreteSpectrumOutside (G : H → H → Prop) (S : Set ℝ) : Prop :=
  ∀ E : ℝ, E ∉ S → IsRealSpectralPoint G E →
    HasNonzeroEigenvector G E ∧
    FiniteDimensional ℂ (eigenvectorSpan G E) ∧ IsIsolatedRealSpectralPoint G E

end Essential

/-- The same witnesses have the free closed essential bands, including the
full perturbation and every cap, for all fixed left boundary conditions. -/
def EssentialWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  (∀ β : Option ℝ,
    HasEssentialSpectrum (jacobiGraph v β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    HasEssentialSpectrum (jacobiGraph (fun n => v n+w n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    ∀ J : ℕ, HasEssentialSpectrum (jacobiGraph (fun n => v n+capNat w J n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ))) ∧
  (∀ β : Option ℝ,
    HasEssentialSpectrum (schrodingerGraph V β) (Ici (0:ℝ)) ∧
    HasEssentialSpectrum (schrodingerGraph (fun x => V x+W x) β) (Ici (0:ℝ)) ∧
    ∀ J : ℕ, HasEssentialSpectrum (schrodingerGraph (fun x => V x+capHalfLine W J x) β)
      (Ici (0:ℝ)))

/-- The actual discrete-spectrum interpretation outside the free essential
bands, for the same backgrounds, full perturbations, caps and fixed boundaries. -/
def DiscreteSpectrumWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  (∀ β : Option ℝ,
    DiscreteSpectrumOutside (jacobiGraph v β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    DiscreteSpectrumOutside (jacobiGraph (fun n => v n+w n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    ∀ J : ℕ, DiscreteSpectrumOutside (jacobiGraph (fun n => v n+capNat w J n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ))) ∧
  (∀ β : Option ℝ,
    DiscreteSpectrumOutside (schrodingerGraph V β) (Ici (0:ℝ)) ∧
    DiscreteSpectrumOutside (schrodingerGraph (fun x => V x+W x) β) (Ici (0:ℝ)) ∧
    ∀ J : ℕ, DiscreteSpectrumOutside (schrodingerGraph (fun x => V x+capHalfLine W J x) β)
      (Ici (0:ℝ)))

/-- Real two-dimensional state-transfer matrices. -/
abbrev RealTransferMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Energy first, then nonnegative spatial endpoint. -/
abbrev RealTransferFamily := ℝ → ℝ → RealTransferMatrix

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean induced operator norm, fixed explicitly for all criteria. -/
def euclideanMatrixNorm (M : RealTransferMatrix) : ℝ := ‖M‖

/-- A measurable real potential bounded on the actual open half-line. -/
def BoundedHalfLinePotential (V : ℝ → ℝ) : Prop :=
  Measurable V ∧ ∃ B : ℝ, ∀ x : ℝ, 0 < x → |V x| ≤ B

/-- The genuine normalized fundamental for `-u''+Vu=Eu`, in scalar
coordinate integral form. No classical derivative of measurable V is assumed. -/
def IsFundamentalTransfer (V : ℝ → ℝ) (T : RealTransferFamily) : Prop :=
  (∀ E : ℝ, T E 0=1 ∧ ContinuousOn (T E) (Ici (0:ℝ)) ∧
    (∀ x : ℝ, 0 ≤ x → (T E x).det=1) ∧
    ∀ x : ℝ, 0 ≤ x → ∀ j : Fin 2,
      T E x 0 j=(1:RealTransferMatrix) 0 j+(∫ s in (0:ℝ)..x, T E s 1 j) ∧
      T E x 1 j=(1:RealTransferMatrix) 1 j+
        (∫ s in (0:ℝ)..x, (V s-E)*T E s 0 j)) ∧
  ∀ x : ℝ, 0 ≤ x → Continuous (fun E : ℝ => T E x)

/-- Full recalled Lemma2.1: the spatial bound may depend on energy. -/
def BoundedTransferToAC (T : RealTransferFamily) (S : Set ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    (∀ᵐ E : ℝ ∂volume, E ∈ B → ∃ C : ℝ,
      ∀ x : ℝ, 0 ≤ x → euclideanMatrixNorm (T E x) ≤ C) →
    volume (B\S)=0

/-- Full recalled Lemma2.2, with a literal real density and one common
finite measure/constant chosen before all spatial points. Empty intervals
are allowed. The support statement is modulo Lebesgue-null sets. -/
def CompactTransferMoments (T : RealTransferFamily) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
    IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧
    (∀ E : ℝ, 0 ≤ h E) ∧
    ν=volume.withDensity (fun E : ℝ => ENNReal.ofReal (h E)) ∧
    (∀ E : ℝ, E ∉ Icc a b → h E=0) ∧
    (∀ᵐ E : ℝ ∂volume, 0 < h E ↔ E ∈ Icc a b ∧ E ∈ S) ∧
    0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      Integrable (fun E : ℝ => euclideanMatrixNorm (T E x)^2) ν ∧
      (∫ E : ℝ, euclideanMatrixNorm (T E x)^2 ∂ν) ≤ C

/-- Full Proposition2.3: endpoint arrays are fixed before the energy,
while the successful adjacent index may depend on that energy. -/
def EndpointGrowthExclusion (T : RealTransferFamily) (S : Set ℝ) : Prop :=
  ∀ (a b : ℝ) (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℝ),
    (∀ j l : ℕ, l ≤ m j → 0 ≤ x j l) →
    (∀ j : ℕ, StrictMonoOn (x j) (Iic (m j))) →
    (∀ j : ℕ, 0 < M j) →
    (∀ j : ℕ, ∀ E ∈ Icc a b, ∃ s : ℕ, s < m j ∧
      M j ≤ euclideanMatrixNorm (T E (x j (s+1))*(T E (x j s))⁻¹)) →
    Tendsto (fun j : ℕ => M j/((m j:ℝ)+1)) atTop atTop →
    volume (Icc a b∩S)=0

/-- The actual fundamental and a common measurable AC-support representative
for every fixed boundary, with all three general continuum criteria. -/
def GeneralContinuumCriteria (V : ℝ → ℝ) : Prop :=
  ∃ (T : RealTransferFamily) (S : Set ℝ),
    IsFundamentalTransfer V T ∧ MeasurableSet S ∧
    (∀ β : Option ℝ, HasACSupport (schrodingerGraph V β) S) ∧
    BoundedTransferToAC T S ∧ CompactTransferMoments T S ∧ EndpointGrowthExclusion T S

/-- Discrete energy-to-endpoint transfer family; v(n) is paper site n+1. -/
abbrev DiscreteTransferFamily := ℝ → ℕ → RealTransferMatrix

/-- An arbitrary bounded real lattice potential, with no sign or decay condition. -/
def BoundedLatticePotential (v : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |v n| ≤ B

/-- The actual ordered discrete fundamental, including normalization,
determinant one and continuity in the real energy. -/
def IsDiscreteFundamentalTransfer (v : ℕ → ℝ) (T : DiscreteTransferFamily) : Prop :=
  (∀ E : ℝ, T E 0=1 ∧
    (∀ n : ℕ, T E (n+1)=!![E-v n,-1;1,0]*T E n) ∧
    ∀ n : ℕ, (T E n).det=1) ∧
  ∀ n : ℕ, Continuous (fun E : ℝ => T E n)

/-- Full discrete Lemma2.1, with a bound depending on energy. -/
def BoundedDiscreteTransferToAC (T : DiscreteTransferFamily) (S : Set ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    (∀ᵐ E : ℝ ∂volume, E ∈ B → ∃ C : ℝ,
      ∀ n : ℕ, euclideanMatrixNorm (T E n) ≤ C) →
    volume (B\S)=0

/-- Full discrete Lemma2.2: a literal real density and one common finite
measure/constant chosen before every natural spatial endpoint. -/
def CompactDiscreteTransferMoments (T : DiscreteTransferFamily) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
    IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧
    (∀ E : ℝ, 0 ≤ h E) ∧
    ν=volume.withDensity (fun E : ℝ => ENNReal.ofReal (h E)) ∧
    (∀ E : ℝ, E ∉ Icc a b → h E=0) ∧
    (∀ᵐ E : ℝ ∂volume, 0 < h E ↔ E ∈ Icc a b ∧ E ∈ S) ∧
    0 < C ∧ ∀ n : ℕ,
      Integrable (fun E : ℝ => euclideanMatrixNorm (T E n)^2) ν ∧
      (∫ E : ℝ, euclideanMatrixNorm (T E n)^2 ∂ν) ≤ C

/-- Full discrete Proposition2.3, retaining natural strictly ordered endpoints,
positive growth thresholds and an energy-dependent successful adjacent index. -/
def DiscreteEndpointGrowthExclusion (T : DiscreteTransferFamily) (S : Set ℝ) : Prop :=
  ∀ (a b : ℝ) (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℕ),
    (∀ j : ℕ, StrictMonoOn (x j) (Iic (m j))) →
    (∀ j : ℕ, 0 < M j) →
    (∀ j : ℕ, ∀ E ∈ Icc a b, ∃ s : ℕ, s < m j ∧
      M j ≤ euclideanMatrixNorm (T E (x j (s+1))*(T E (x j s))⁻¹)) →
    Tendsto (fun j : ℕ => M j/((m j:ℝ)+1)) atTop atTop →
    volume (Icc a b∩S)=0

/-- The general lattice fundamental and common actual AC-support representative
for every fixed boundary, with all three general discrete criteria. -/
def GeneralDiscreteCriteria (v : ℕ → ℝ) : Prop :=
  ∃ (T : DiscreteTransferFamily) (S : Set ℝ),
    IsDiscreteFundamentalTransfer v T ∧ MeasurableSet S ∧
    (∀ β : Option ℝ, HasACSupport (jacobiGraph v β) S) ∧
    BoundedDiscreteTransferToAC T S ∧ CompactDiscreteTransferMoments T S ∧
    DiscreteEndpointGrowthExclusion T S

end ACInstability.Palomar

namespace ACInstability.Palomar
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace ENNReal NNReal BigOperators ContDiff

/-- Ordinary whole-line carriers, with no endpoint summand or boundary. -/
abbrev WholeLatticeSpace := lp (fun _ : ℤ => ℂ) lpExponent
abbrev WholeLineSpace := Lp ℂ lpExponent (volume : Measure ℝ)
abbrev WholeLineTest := TestFunction (⟨univ,isOpen_univ⟩ : Opens ℝ) ℂ ⊤
def WholeWeakDerivative (u g : WholeLineSpace) : Prop :=
  ∀ φ : WholeLineTest, (∫ x, inner ℂ (u x) (deriv φ x)) = -(∫ x, inner ℂ (g x) (φ x))
def wholeJacobiGraph (v : ℤ → ℝ) (u f : WholeLatticeSpace) : Prop :=
  ∀ n : ℤ, f n=u (n-1)+u (n+1)+(v n:ℂ)*u n
def wholeSchrodingerGraph (V : ℝ → ℝ) (u f : WholeLineSpace) : Prop :=
  ∃ g h : WholeLineSpace, WholeWeakDerivative u g ∧ WholeWeakDerivative g h ∧
    (fun x => f x) =ᵐ[volume] (fun x => -h x+(V x:ℂ)*u x)
/-- q-1 zero sites/units followed by one barrier, extended through all periods. -/
def periodicWholeSite (l : ℝ) (q : ℕ) (n : ℤ) : ℝ := if n%(q:ℤ)=(q:ℤ)-1 then l else 0
def periodicWholePotential (l : ℝ) (q : ℕ) (x : ℝ) : ℝ := periodicWholeSite l q ⌊x⌋
def discreteMonodromy (l : ℝ) (q : ℕ) (E : ℝ) : RealTransferMatrix :=
  !![E-l,-1;1,0]*!![E,-1;1,0]^(q-1)
open scoped Matrix.Norms.Operator in
def continuumOscillator (v E t : ℝ) : RealTransferMatrix :=
  NormedSpace.exp (t • (!![0,1;v-E,0] : RealTransferMatrix))
def continuumMonodromy (l : ℝ) (q : ℕ) (E : ℝ) : RealTransferMatrix :=
  continuumOscillator l E 1*continuumOscillator 0 E ((q:ℝ)-1)
def halfTrace (M : RealTransferMatrix) : ℝ := Matrix.trace M/((2:ℕ):ℝ)
/-- Genuine bounded-inverse spectrum and its gap connected components. -/
def FloquetSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : H → H → Prop) (D : ℝ → ℝ) : Prop :=
  IsSelfAdjointGraph G ∧ (∀ E : ℝ, IsRealSpectralPoint G E ↔ |D E|≤1) ∧
  ∀ E : ℝ, connectedComponentIn {t | ¬IsRealSpectralPoint G t} E =
    connectedComponentIn {t | 1 < |D t|} E

/-- Literal normalized partial-barrier factor and source complex amplitude. -/
def continuumBracket (p : (ℝ×ℝ)×ℝ) : RealTransferMatrix :=
  let S : RealTransferMatrix := !![1,0;0,-Real.sqrt p.1.1]
  S⁻¹*continuumOscillator p.1.2 p.1.1 p.2*continuumOscillator 0 p.1.1 (-p.2)*S
def continuumZ (p : ℝ×ℝ) : ℂ :=
  Complex.exp (-(Real.sqrt p.1:ℂ)*Complex.I)*((Real.cos (Real.sqrt (p.1-p.2)):ℂ)+
    Complex.I*((((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/
      ((2:ℕ):ℝ))*Real.sin (Real.sqrt (p.1-p.2)):ℝ):ℂ))
def discretePhaseCorrection (p : ℝ×ℝ) : ℝ :=
  Real.arctan (p.2/(((2:ℕ):ℝ)*Real.sin (Real.arccos (p.1/((2:ℕ):ℝ)))))
open scoped Matrix.Norms.L2Operator in
def PhaseSourceFacts : Prop :=
  ContDiffOn ℝ ∞ discretePhaseCorrection {p | p.1∈Ioo (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)} ∧
  ContDiffOn ℝ ∞ continuumBracket {p | 0<p.1.1 ∧ p.1.2<p.1.1} ∧
  ContDiffOn ℝ ∞ continuumZ {p | 0<p.1 ∧ p.2<p.1} ∧
  (∀ E : ℝ, 0<E → continuumZ (E,0)=1 ∧ ∀ t : ℝ, continuumBracket ((E,0),t)=1) ∧
  (∀ E l : ℝ, 0<E → l<E → 0<‖continuumZ (E,l)‖ ∧
    ‖continuumZ (E,l)‖^2=1+l^2*Real.sin (Real.sqrt (E-l))^2/(((4:ℕ):ℝ)*E*(E-l)) ∧
    ∀ q : ℕ, 2≤q → halfTrace (continuumMonodromy l q E)=
      (Complex.exp (((q:ℝ)*Real.sqrt E:ℂ)*Complex.I)*continuumZ (E,l)).re ∧
      halfTrace (continuumMonodromy l q E)=‖continuumZ (E,l)‖*
        Real.cos ((q:ℝ)*Real.sqrt E+Complex.arg (continuumZ (E,l)))) ∧
  (∀ a b : ℝ, 0<a → ∀ e : ℝ, 0<e → ∃ d : ℝ, 0<d ∧
    ∀ l : ℝ, |l|<d → ∀ E∈Icc a b, ‖continuumZ (E,l)-1‖<e) ∧
  (∀ a b : ℝ, 0<a → ∃ d : ℝ, 0<d ∧ ∀ E∈Icc a b, ∀ l : ℝ, |l|<d →
    0<(continuumZ (E,l)).re ∧
    Complex.arg (continuumZ (E,l))=Real.arctan ((continuumZ (E,l)).im/(continuumZ (E,l)).re) ∧
    ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Complex.arg (continuumZ p)) (E,l))

/-- Full-period bad-set length, actual period cover and its arbitrary-interval count. -/
def ExactArcsineSourceFacts : Prop := ∀ q : ℕ, 0<q →
  (∀ m : ℤ, ∀ a : ℝ, 0≤a → a≤1 →
    volume (Ico ((m:ℝ)*Real.pi/(q:ℝ)) (((m:ℝ)+1)*Real.pi/(q:ℝ))∩
      {k : ℝ | |Real.sin ((q:ℝ)*k)|<a})=ENNReal.ofReal (((2:ℕ):ℝ)*Real.arcsin a/(q:ℝ))) ∧
  (∀ a b : ℝ, a≤b →
    ((Finset.Icc ⌊(q:ℝ)*a/Real.pi⌋ ⌊(q:ℝ)*b/Real.pi⌋).card:ℝ)≤(q:ℝ)*(b-a)/Real.pi+((2:ℕ):ℝ) ∧
    ∀ x∈Icc a b, ∃ m∈Finset.Icc ⌊(q:ℝ)*a/Real.pi⌋ ⌊(q:ℝ)*b/Real.pi⌋,
      x∈Ico ((m:ℝ)*Real.pi/(q:ℝ)) (((m:ℝ)+1)*Real.pi/(q:ℝ)))
def hyperbolicTraceSign (M : RealTransferMatrix) : ℝ := if 0≤halfTrace M then 1 else -1
def HyperbolicSourceFacts : Prop := ∀ M : RealTransferMatrix, M.det=1 → 1 < |halfTrace M| →
  ∃ g : ℝ, 0<g ∧ Real.cosh g=|halfTrace M| ∧ Real.sinh g^2=(halfTrace M)^2-1 ∧
    spectrum ℂ (M.map Complex.ofReal)=
      {((hyperbolicTraceSign M:ℝ):ℂ)*(Real.exp g:ℂ),
       ((hyperbolicTraceSign M:ℝ):ℂ)*(Real.exp (-g):ℂ)} ∧
    ∀ r : ℕ, Real.exp (g*(r:ℝ))≤euclideanMatrixNorm (M^r)
/-- Literal convergence and spatial means, supplementary to the spectral lemmas. -/
def ElementarySourceFacts : Prop :=
  (∀ C : ℝ, 0≤C → Multipliable (fun j : ℕ => 1+C*Real.sqrt (1/((2:ℕ):ℝ)^(j+3)))) ∧
  (∀ f : ℕ → ℝ, ∀ C : ℝ, 0≤C → (∀ n, |f n|≤C) → ∀ N : ℕ, 0<N →
    (∑ n∈Finset.range N, (f (n+1))^2)/(N:ℝ)≤C^2) ∧
  (∀ f : ℝ → ℝ, ∀ C : ℝ, 0≤C → ContinuousOn f (Ici 0) → (∀ x≥0, |f x|≤C) →
    ∀ L : ℝ, 0<L → (∫ x in 0..L, (f x)^2)/L≤C^2)
end ACInstability.Palomar

namespace ACInstability.Palomar
/-- The preceding Floquet theorems identify this set with the actual operator gaps. -/
def periodicGapSet (P : ℝ → RealTransferMatrix) : Set ℝ := {x | 1 < |halfTrace (P x)|}
def GapComponentGeometry (P : ℝ → RealTransferMatrix) (phi : ℝ → ℝ)
    (innerWidth outerWidth growth : ℝ) (box : Set ℝ) (x : ℝ) : Prop :=
  ∃ z∈box, ∃ m : ℤ, phi z=(m:ℝ)*Real.pi ∧
    z∈connectedComponentIn (periodicGapSet P) x ∧
    Icc (z-innerWidth) (z+innerWidth)⊆connectedComponentIn (periodicGapSet P) x ∧
    connectedComponentIn (periodicGapSet P) x⊆Icc (z-outerWidth) (z+outerWidth) ∧
    (∀ y∈Icc (z-innerWidth) (z+innerWidth), ∃ mu : ℂ,
      mu∈spectrum ℂ ((P y).map Complex.ofReal) ∧ Real.exp growth≤‖mu‖) ∧
    (∀ y∈connectedComponentIn (periodicGapSet P) x, ∀ n : ℤ,
      phi y=(n:ℝ)*Real.pi → y=z ∧ n=m)
def UniformGapGeometry (P : ℝ → ℕ → ℝ → RealTransferMatrix)
    (phi : ℝ → ℕ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ a b : ℝ, a≤b → Icc a b⊆D →
    ∃ A B delta : ℝ, A<a ∧ b<B ∧ Icc A B⊆D ∧ 0<delta ∧
    ∃ Q : ℕ, 2≤Q ∧ ∃ u v g d e : ℝ, 0<u ∧ 0<v ∧ 0<g ∧ 0<d ∧ 0<e ∧
      ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
        (∀ x∈Icc a b, x∈periodicGapSet (P l q) →
          GapComponentGeometry (P l q) (phi l q) (u*l/(q:ℝ)) (v*l/(q:ℝ)) (g*l) (Icc A B) x) ∧
        (∀ z∈Icc A B, ∀ w∈Icc A B, ∀ m : ℤ,
          phi l q z=(m:ℝ)*Real.pi → phi l q w=((m:ℝ)+1)*Real.pi →
            d/(q:ℝ)≤w-z ∧ w-z≤e/(q:ℝ))
def discreteGeometryPhase (l : ℝ) (q : ℕ) (E : ℝ) : ℝ :=
  -((q:ℝ)*Real.arccos (E/((2:ℕ):ℝ))+discretePhaseCorrection (E,l))
def continuumGeometryPhase (l : ℝ) (q : ℕ) (E : ℝ) : ℝ :=
  (q:ℝ)*Real.sqrt E+Real.arctan ((continuumZ (E,l)).im/(continuumZ (E,l)).re)
end ACInstability.Palomar
