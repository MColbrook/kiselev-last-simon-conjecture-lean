module
public import ACInstability.Floquet.Discrete

/-! Literal proof-side adapter for the independently reviewed pure
whole-line periodic Jacobi statement. It preserves the coordinate graph,
the actual bounded-inverse spectrum, the complete real-energy domain,
and the source order of the free and barrier steps. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology InnerProductSpace Matrix
namespace ACInstability.Submission

theorem periodic_discrete_floquet_actual (l : ℝ) (q : ℕ) (_hl : 0<l) (hq : 2≤q) :
    Palomar.FloquetSpectrum (Palomar.wholeJacobiGraph (Palomar.periodicWholeSite l q))
      (fun E => Palomar.halfTrace (Palomar.discreteMonodromy l q E)) := by
  have hgraph : Palomar.wholeJacobiGraph (Palomar.periodicWholeSite l q)=
      Floquet.wholeGraph (Floquet.periodicBarrier q l) := rfl
  have htrace (E : ℝ) : Palomar.halfTrace (Palomar.discreteMonodromy l q E)=
      Matrix.trace (Transfer.discreteCell E l (q-1))/2 := by rfl
  unfold Palomar.FloquetSpectrum
  rw [hgraph]
  refine ⟨Floquet.wholeGraph_isSelfAdjoint _,?_,?_⟩
  · intro E
    simpa only [htrace] using Floquet.whole_periodic_spectralPoint_iff q hq l E
  · intro E
    simp only [htrace]
    exact Floquet.whole_periodic_gap_components q hq l E
end ACInstability.Submission
