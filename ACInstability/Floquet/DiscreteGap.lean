module
public import ACInstability.Floquet.Residues
public import ACInstability.Floquet.DiscreteDynamics
public import ACInstability.Floquet.HyperbolicCoercivity

/-! The ordinary Jacobi spectrum has no hyperbolic monodromy energy.
This module first states the explicit finite-family coercivity interface;
the actual hyperbolic matrix theorem supplies it in the final specialization.
The operator spectrum throughout is the genuine bounded-inverse spectrum. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction BigOperators
namespace ACInstability.Floquet

theorem not_mem_wholeRealSpectrum_of_monodromy_coercive (q : ℕ) (hq : 0<q) (l E : ℝ)
    (hcoercive : ∀ r∈Finset.range q,∃ C : ℝ,0<C ∧ ∀ u v : Lattice,
      ‖u‖+‖v‖≤C*(
        ‖translate (-(q:ℤ)) u-periodicMonodromy q l E r 0 0 •u-
          periodicMonodromy q l E r 0 1 •v‖+
        ‖translate (-(q:ℤ)) v-periodicMonodromy q l E r 1 0 •u-
          periodicMonodromy q l E r 1 1 •v‖)) :
    E∉wholeRealSpectrum (periodicBarrier q l) := by
  intro hspec
  obtain ⟨ψ,hn,hres⟩ :=
    (Essential.mem_pmapSpectrum_iff_exists_weylSequence
      (wholeJacobiPMap_selfAdjoint (periodicBarrier q l)) E).mp hspec
  let U : ℕ → Lattice := fun j => (ψ j:Lattice)
  let f : ℕ → Lattice := fun j => wholeJacobi (periodicBarrier q l) (U j)-(E:ℂ) •U j
  have hf : Tendsto f atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hres
  have hmask (r : ℕ) (hr : r∈Finset.range q) :
      Tendsto (fun j => residueProjection q r (U j)) atTop (nhds 0) := by
    let X : ℕ → ℕ → Lattice := fun n j => stateSlice q r (n:ℤ) (U j)
    let Y : ℕ → ℕ → Lattice := fun n j => stateSlice q r ((n:ℤ)-1) (U j)
    let v : ℕ → ℝ := fun n => periodicBarrierSite q l n
    have hY (n j : ℕ) : Y (n+1) j=X n j := by
      dsimp only [X,Y]
      congr 2
      omega
    have herr (n : ℕ) : Tendsto (fun j => X (n+1) j-((E-v (r+n)) •X n j-Y n j))
        atTop (nhds 0) := by
      have heq : (fun j => X (n+1) j-((E-v (r+n)) •X n j-Y n j))=
          (fun j => stateSlice q r (n:ℤ) (f j)) := by
        funext j
        exact stateSlice_nat_forcing_error q r l E n (U j)
      rw [heq]
      simpa only [map_zero,Function.comp_def] using ((stateSlice q r (n:ℤ)).continuous.tendsto 0).comp hf
    obtain ⟨C,hC,hbound⟩ := hcoercive r hr
    have hT := recurrence_transfer_defects_tendsto_zero v E r X Y hY herr q
    have hfirst : Tendsto (fun j =>
        translate (-(q:ℤ)) (residueProjection q r (U j))-
          periodicMonodromy q l E r 0 0 •residueProjection q r (U j)-
          periodicMonodromy q l E r 0 1 •stateSlice q r (-1) (U j)) atTop (nhds 0) := by
      simpa only [X,Y,v,Nat.cast_zero,stateSlice_q,stateSlice_zero,Int.zero_sub,periodicMonodromy,
        sub_add_eq_sub_sub] using hT.1
    have hsecond : Tendsto (fun j =>
        translate (-(q:ℤ)) (stateSlice q r (-1) (U j))-
          periodicMonodromy q l E r 1 0 •residueProjection q r (U j)-
          periodicMonodromy q l E r 1 1 •stateSlice q r (-1) (U j)) atTop (nhds 0) := by
      simpa only [X,Y,v,Nat.cast_zero,stateSlice_q_sub_one,stateSlice_zero,Int.zero_sub,periodicMonodromy,
        sub_add_eq_sub_sub] using hT.2
    have hl := (hfirst.norm.add hsecond.norm).const_mul C
    have hnorm : Tendsto (fun j => ‖residueProjection q r (U j)‖) atTop (nhds 0) := by
      apply squeeze_zero (fun j => norm_nonneg _)
        (fun j => (le_add_of_nonneg_right (norm_nonneg (stateSlice q r (-1) (U j)))).trans
          (hbound (residueProjection q r (U j)) (stateSlice q r (-1) (U j))))
      simpa only [norm_zero,add_zero,mul_zero] using hl
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsum : Tendsto (fun j => ∑ r∈Finset.range q,residueProjection q r (U j))
      atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.range q) hmask
  have heq : (fun j => ∑ r∈Finset.range q,residueProjection q r (U j))=U := by
    funext j
    have h := congrArg (fun A : Lattice →L[ℂ] Lattice => A (U j)) (residueProjection_partition q hq)
    simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.one_apply] using h
  rw [heq] at hsum
  have hnzero : Tendsto (fun j => ‖(ψ j:Lattice)‖) atTop (nhds 0) := by
    simpa only [U,norm_zero] using hsum.norm
  exact (by norm_num : (1:ℝ)≠0) (tendsto_nhds_unique hn hnzero)

theorem not_mem_wholeRealSpectrum_of_hyperbolic (q : ℕ) (hq : 0<q) (l E : ℝ)
    (hgap : 1 < |Matrix.trace (periodicMonodromy q l E 0)/2|) :
    E∉wholeRealSpectrum (periodicBarrier q l) := by
  apply not_mem_wholeRealSpectrum_of_monodromy_coercive q hq l E
  intro r hr
  have hg : 1 < |Matrix.trace (periodicMonodromy q l E r)/2| := by
    rw [periodicMonodromy_trace]
    exact hgap
  obtain ⟨C,hC,hbound⟩ := hyperbolic_shift_coercivity (periodicMonodromy q l E r)
    (periodicMonodromy_det q l E r) hg ((translate (-(q:ℤ))).restrictScalars ℝ)
      (fun u => translate_norm (-(q:ℤ)) u)
  exact ⟨C,hC,hbound⟩

theorem wholeRealSpectrum_subset_monodromy_band (q : ℕ) (hq : 0<q) (l : ℝ) :
    wholeRealSpectrum (periodicBarrier q l)⊆
      {E | |Matrix.trace (periodicMonodromy q l E 0)/2|≤1} := by
  intro E hE
  by_contra hbad
  exact not_mem_wholeRealSpectrum_of_hyperbolic q hq l E (lt_of_not_ge hbad) hE

end ACInstability.Floquet
