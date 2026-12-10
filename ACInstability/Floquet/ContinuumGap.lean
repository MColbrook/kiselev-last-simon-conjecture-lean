module
public import ACInstability.Floquet.GlobalReconstruction
public import ACInstability.Floquet.SampleDefect
public import ACInstability.Essential.Spectrum

/-! Hyperbolic one-period monodromy excludes the ordinary whole-line
Schrödinger spectrum. Every approximate eigenvector is an actual weak H²
domain vector. Forced cell reconstruction and genuine ℓ² sampling reduce
its state to the checked bilateral hyperbolic coercivity estimate. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators Matrix
namespace ACInstability.Floquet.WholeLine

theorem norm_sq_tendsto_zero_of_hyperbolic_residual (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (hgap : 1 < |continuumHalfTrace q l E|) (u : ℕ → sobolevH2)
    (hf : Tendsto (fun n => ‖residual (boundedContinuumPeriodicPotential q l) E (u n)‖)
      atTop (nhds 0)) :
    Tendsto (fun n => ‖(u n:WholeLineL2)‖^2) atTop (nhds 0) := by
  let V := boundedContinuumPeriodicPotential q l
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from by omega)
  let X := fun n => sampledValue V E (u n) q hqR
  let Y := fun n => sampledDerivative V E (u n) q hqR
  let A := continuumMonodromy q l E
  let D := periodDefectConstant V E q
  have hzero : Tendsto (fun n => Real.sqrt D*‖residual V E (u n)‖) atTop (nhds 0) := by
    simpa only [mul_zero] using hf.const_mul (Real.sqrt D)
  have hfirst : Tendsto (fun n => ‖sampleDefectFirst A (X n) (Y n)‖) atTop (nhds 0) :=
    squeeze_zero (fun n => norm_nonneg _)
      (fun n => (sampled_period_defects_norm_le q hq l E (u n)).1) hzero
  have hsecond : Tendsto (fun n => ‖sampleDefectSecond A (X n) (Y n)‖) atTop (nhds 0) :=
    squeeze_zero (fun n => norm_nonneg _)
      (fun n => (sampled_period_defects_norm_le q hq l E (u n)).2) hzero
  obtain ⟨C,hC,hbound⟩ := Floquet.hyperbolic_shift_coercivity A
    (continuumMonodromy_det q l E) hgap
    ((Floquet.translate (-1)).restrictScalars ℝ) (fun w => Floquet.translate_norm (-1) w)
  have hupper : Tendsto (fun n => C*(‖sampleDefectFirst A (X n) (Y n)‖+
      ‖sampleDefectSecond A (X n) (Y n)‖)) atTop (nhds 0) := by
    simpa only [add_zero,mul_zero] using (hfirst.add hsecond).const_mul C
  have hX : Tendsto (fun n => ‖X n‖) atTop (nhds 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hupper
    exact (le_add_of_nonneg_right (norm_nonneg (Y n))).trans (hbound (X n) (Y n))
  have hY : Tendsto (fun n => ‖Y n‖) atTop (nhds 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hupper
    exact (le_add_of_nonneg_left (norm_nonneg (X n))).trans (hbound (X n) (Y n))
  have hglobal : Tendsto (fun n => reconstructionConstant V E q*
      (‖X n‖^2+‖Y n‖^2+(q:ℝ)*‖residual V E (u n)‖^2)) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] using
      (((hX.pow 2).add (hY.pow 2)).add ((hf.pow 2).const_mul (q:ℝ))).const_mul
        (reconstructionConstant V E q)
  exact squeeze_zero (fun n => sq_nonneg _) (fun n => global_reconstruction V E (u n) q hqR) hglobal

theorem not_mem_schrodingerSpectrum_of_hyperbolic (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (hgap : 1 < |continuumHalfTrace q l E|) :
    (E:ℂ)∉Continuum.pmapSpectrum (schrodinger (boundedContinuumPeriodicPotential q l)) := by
  let V := boundedContinuumPeriodicPotential q l
  intro hspec
  obtain ⟨ψ,hn,hf⟩ := (Essential.mem_pmapSpectrum_iff_exists_weylSequence
    (schrodinger_selfAdjoint V) E).mp hspec
  let u : ℕ → sobolevH2 := fun n => ⟨(ψ n:WholeLineL2),by
    rw [← schrodinger_domain V]
    exact (ψ n).2⟩
  have hres (n : ℕ) : residual V E (u n)=
      schrodinger V (ψ n)-(E:ℂ) • (ψ n:WholeLineL2) := by
    have ha := schrodinger_eq_differentialExpression V (u n)
    have hd : (⟨u n,(schrodinger_domain V).symm ▸ (u n).2⟩:(schrodinger V).domain)=ψ n :=
      Subtype.ext rfl
    rw [hd] at ha
    unfold residual
    rw [← ha]
  have hres0 : Tendsto (fun n => ‖residual V E (u n)‖) atTop (nhds 0) := by
    simpa only [hres] using hf
  have h0 := norm_sq_tendsto_zero_of_hyperbolic_residual q hq l E hgap u hres0
  have h1 : Tendsto (fun n => ‖(u n:WholeLineL2)‖^2) atTop (nhds 1) := by
    simpa only [one_pow] using hn.pow 2
  exact (by norm_num : (1:ℝ)≠0) (tendsto_nhds_unique h1 h0)
end ACInstability.Floquet.WholeLine
