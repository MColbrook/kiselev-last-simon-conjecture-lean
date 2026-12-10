module
public import ACInstability.Floquet.PeriodDefect
public import ACInstability.Floquet.HyperbolicCoercivity

/-! The genuine ℓ² period-boundary state satisfies the monodromy recurrence
up to an error bounded by the actual whole-line operator residual. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators Matrix
namespace ACInstability.Floquet.WholeLine

def sampleDefectFirst (A : Transfer.Mat2) (X Y : Floquet.Lattice) : Floquet.Lattice :=
  Floquet.translate (-1) X-A 0 0 •X-A 0 1 •Y

def sampleDefectSecond (A : Transfer.Mat2) (X Y : Floquet.Lattice) : Floquet.Lattice :=
  Floquet.translate (-1) Y-A 1 0 •X-A 1 1 •Y

theorem sampleDefect_coordinate (q : ℕ) (hq : 2≤q) (l E : ℝ) (u : sobolevH2) (k : ℤ) :
    let V := boundedContinuumPeriodicPotential q l
    let hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from by omega)
    let X := sampledValue V E u q hqR
    let Y := sampledDerivative V E u q hqR
    (sampleDefectFirst (continuumMonodromy q l E) X Y k,
      sampleDefectSecond (continuumMonodromy q l E) X Y k)=
      canonicalState u (((k:ℝ)+1)*q)-homogeneousState V E u ((k:ℝ)*q) q := by
  dsimp only
  rw [homogeneousState_period q hq]
  apply Prod.ext
  all_goals
    simp only [sampleDefectFirst,sampleDefectSecond,lp.coeFn_sub,lp.coeFn_smul,
      Pi.sub_apply,Pi.smul_apply,Floquet.translate_coordinate,sampledValue_apply,
      sampledDerivative_apply,Int.sub_neg,Int.cast_add,Int.cast_one,Complex.real_smul,
      canonicalState,Prod.fst_sub,Prod.snd_sub]
    ring

theorem sampled_period_defects_norm_le (q : ℕ) (hq : 2≤q) (l E : ℝ) (u : sobolevH2) :
    let V := boundedContinuumPeriodicPotential q l
    let hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from by omega)
    let X := sampledValue V E u q hqR
    let Y := sampledDerivative V E u q hqR
    let D := periodDefectConstant V E q
    ‖sampleDefectFirst (continuumMonodromy q l E) X Y‖≤Real.sqrt D*‖residual V E u‖ ∧
      ‖sampleDefectSecond (continuumMonodromy q l E) X Y‖≤Real.sqrt D*‖residual V E u‖ := by
  dsimp only
  let V := boundedContinuumPeriodicPotential q l
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from by omega)
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q from by omega)
  let X := sampledValue V E u q hqR
  let Y := sampledDerivative V E u q hqR
  let D := periodDefectConstant V E q
  let f := residual V E u
  let A := continuumMonodromy q l E
  have hD : 0≤D := by dsimp [D,periodDefectConstant]; positivity
  have hpair (k : ℤ) :
      ‖(sampleDefectFirst A X Y k,sampleDefectSecond A X Y k)‖^2≤
        D*(∫ t in Floquet.periodCell q k,‖f t‖^2) := by
    rw [sampleDefect_coordinate q hq l E u k]
    exact period_state_defect_sq_le q hq l E u k
  have hbound (g : Floquet.Lattice)
      (hg : ∀ k : ℤ,‖g k‖≤‖(sampleDefectFirst A X Y k,sampleDefectSecond A X Y k)‖) :
      ‖g‖≤Real.sqrt D*‖f‖ := by
    apply Floquet.l2_norm_le_of_finite_square_sum_bound g _ (by positivity)
    intro s
    calc
      _≤∑ k∈s,D*(∫ t in Floquet.periodCell q k,‖f t‖^2) :=
        Finset.sum_le_sum (fun k hk =>
          (pow_le_pow_left₀ (norm_nonneg _) (hg k) 2).trans (hpair k))
      _=D*(∑ k∈s,∫ t in Floquet.periodCell q k,‖f t‖^2) := (Finset.mul_sum _ _ _).symm
      _≤D*(∫ t,‖f t‖^2) := mul_le_mul_of_nonneg_left
        (Floquet.sum_cell_integral_le q hq0 _ (wholeLineL2_integrable_norm_sq f)
          (fun t => sq_nonneg _) s) hD
      _=(Real.sqrt D*‖f‖)^2 := by rw [mul_pow,Real.sq_sqrt hD,wholeLineL2_norm_sq]
  exact ⟨hbound _ (fun k => norm_fst_le (sampleDefectFirst A X Y k,sampleDefectSecond A X Y k)),
    hbound _ (fun k => norm_snd_le (sampleDefectFirst A X Y k,sampleDefectSecond A X Y k))⟩

end ACInstability.Floquet.WholeLine
