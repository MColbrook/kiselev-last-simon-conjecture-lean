module
public import ACInstability.Essential.ContinuumBackground
public import ACInstability.Continuum.EssentialPerturbation
public import ACInstability.Essential.Boundary
public import ACInstability.Potentials.ContinuumBounded

/-! Actual essential-spectrum equalities under decay. The background's
positive spectral packets anchor the comparison, and checked compact
resolvent differences transfer it to every bounded decaying potential. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
namespace ACInstability.Essential
open ACInstability.Continuum

theorem dirichlet_essential_spectrum_of_decay (V : BoundedRealPotential)
    (hV : Tendsto (fun x : ℝ => V x) atTop (nhds 0)) :
    essSpectrum (dirichletSchrodinger_isSelfAdjoint V)=Ici (0:ℝ) := by
  have hb : Tendsto (fun x : ℝ => boundedContinuumBackground x) atTop (nhds 0) :=
    continuumBackground_tendsto_zero
  exact (schrodinger_essSpectrum_eq_of_both_decay .dirichlet V
    boundedContinuumBackground hV hb).trans continuum_background_essential_spectrum

def zeroContinuumPotential : BoundedRealPotential where
  toFun _ := 0
  measurable := measurable_const
  bound := 0
  abs_le _ _ := by simp

theorem free_continuum_essential_spectrum :
    essSpectrum (dirichletSchrodinger_isSelfAdjoint zeroContinuumPotential)=Ici (0:ℝ) :=
  dirichlet_essential_spectrum_of_decay zeroContinuumPotential tendsto_const_nhds

theorem perturbed_continuum_essential_spectrum :
    essSpectrum (dirichletSchrodinger_isSelfAdjoint boundedContinuumPerturbed)=Ici (0:ℝ) := by
  apply dirichlet_essential_spectrum_of_decay
  have ht := continuumBackground_tendsto_zero.add continuumPerturbation_tendsto_zero
  simp only [zero_add] at ht
  exact ht.congr' (Eventually.of_forall (fun _ => rfl))

theorem capped_continuum_essential_spectrum (J : ℕ) :
    essSpectrum (dirichletSchrodinger_isSelfAdjoint (boundedCappedContinuumPerturbed J))=
      Ici (0:ℝ) := by
  apply dirichlet_essential_spectrum_of_decay
  have ht := continuumBackground_tendsto_zero.add (cappedContinuumPerturbation_tendsto_zero J)
  simp only [zero_add] at ht
  exact ht.congr' (Eventually.of_forall (fun _ => rfl))

theorem continuum_essential_spectrum_of_decay (V : BoundedRealPotential)
    (hV : Tendsto (fun x : ℝ => V x) atTop (nhds 0)) (boundary : LeftBoundary) :
    essSpectrum (schrodinger_isSelfAdjoint boundary V)=Ici (0:ℝ) :=
  (schrodinger_essSpectrum_boundary V boundary).symm.trans
    (dirichlet_essential_spectrum_of_decay V hV)

theorem background_continuum_ess_all_boundaries (boundary : LeftBoundary) :
    essSpectrum (schrodinger_isSelfAdjoint boundary boundedContinuumBackground)=Ici (0:ℝ) :=
  (schrodinger_essSpectrum_boundary boundedContinuumBackground boundary).symm.trans
    continuum_background_essential_spectrum

theorem perturbed_continuum_ess_all_boundaries (boundary : LeftBoundary) :
    essSpectrum (schrodinger_isSelfAdjoint boundary boundedContinuumPerturbed)=Ici (0:ℝ) :=
  (schrodinger_essSpectrum_boundary boundedContinuumPerturbed boundary).symm.trans
    perturbed_continuum_essential_spectrum

theorem capped_continuum_ess_all_boundaries (J : ℕ) (boundary : LeftBoundary) :
    essSpectrum (schrodinger_isSelfAdjoint boundary (boundedCappedContinuumPerturbed J))=
      Ici (0:ℝ) :=
  (schrodinger_essSpectrum_boundary (boundedCappedContinuumPerturbed J) boundary).symm.trans
    (capped_continuum_essential_spectrum J)
end ACInstability.Essential
