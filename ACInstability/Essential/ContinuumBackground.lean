module
public import ACInstability.Essential.PositiveWindows
public import ACInstability.Spectral.ContinuumBoundedAC
public import ACInstability.Spectral.PositiveDirichlet

/-! The actual constructed background has essential spectrum [0,infinity),
with essential spectrum in the standard singular/Weyl-sequence sense. Its
already proved AC density supplies packets on every positive spectral window;
positivity excludes negative essential energies. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped LinearPMap
namespace ACInstability
open ACInstability.Continuum ACInstability.Spectral

theorem background_weyl_positive_interval_mass (a b : ℝ) (ha : 0<a) (hab : a<b) :
    weylVectorMeasure boundedContinuumBackground (Ioo a b)≠0 := by
  intro hz
  have hν : commonWeylMeasure boundedContinuumBackground (Ioo a b)=0 :=
    (commonWeylMeasure_le boundedContinuumBackground).absolutelyContinuous hz
  have hzero := (commonWeylMeasure_null_iff boundedContinuumBackground (Ioo a b)).mp hν
  have heq : Ioo a b∩{t | 0<(weylVectorMeasure boundedContinuumBackground).rnDeriv volume t}
      =ᵐ[volume] Ioo a b := by
    filter_upwards [ae_background_weyl_density_pos] with t ht
    apply propext
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h,ht (ha.trans h.1)⟩
  have hvzero : volume (Ioo a b)=0 := (measure_congr heq).symm.trans hzero
  have hvpos : 0<volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (ne_of_gt hvpos) hvzero

theorem continuum_background_essential_spectrum :
    Essential.essSpectrum (dirichletSchrodinger_isSelfAdjoint boundedContinuumBackground)=
      Ici (0:ℝ) := by
  apply Set.Subset.antisymm
  · exact Essential.essSpectrum_nonnegative_of_inner _
      (dirichletSchrodinger_inner_re_nonneg boundedContinuumBackground
        (fun x _ => boundedContinuumBackground_nonneg x))
  · intro E hE
    exact (weylCayley boundedContinuumBackground).mem_essSpectrum_of_positive_interval_mass
      (dirichletSchrodinger_isSelfAdjoint boundedContinuumBackground)
      (weylSolution boundedContinuumBackground Complex.I) background_weyl_positive_interval_mass E hE
end ACInstability
