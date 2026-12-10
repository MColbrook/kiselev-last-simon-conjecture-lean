module
public import ACInstability.Floquet.ForcedState
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Whole-line L² reconstruction from genuine period-boundary samples and
the actual operator residual. The countable cells partition all of ℝ. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace ACInstability.Floquet.WholeLine

def reconstructionConstant (V : BoundedRealPotential) (E q : ℝ) : ℝ :=
  2*q*Real.exp (2*stateCoefficientBound V E*q)

theorem reconstructionConstant_pos (V : BoundedRealPotential) (E q : ℝ) (hq : 0<q) :
    0<reconstructionConstant V E q := by unfold reconstructionConstant; positivity

theorem state_norm_sq_le (u : sobolevH2) (x : ℝ) :
    ‖canonicalState u x‖^2≤‖value (h2ToH1 u) x‖^2+‖derivativeValue u x‖^2 := by
  change (max ‖value (h2ToH1 u) x‖ ‖derivativeValue u x‖)^2≤_
  rcases le_total ‖value (h2ToH1 u) x‖ ‖derivativeValue u x‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem value_cell_reconstruction (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (q : ℝ) (hq : 0<q) (k : ℤ) :
    (∫ t in Floquet.periodCell q k,‖value (h2ToH1 u) t‖^2)≤
      reconstructionConstant V E q*
        (‖value (h2ToH1 u) ((k:ℝ)*q)‖^2+‖derivativeValue u ((k:ℝ)*q)‖^2+
          q*(∫ t in Floquet.periodCell q k,‖residual V E u t‖^2)) := by
  let a := (k:ℝ)*q
  have hend : a+q=((k:ℝ)+1)*q := by dsimp [a]; ring
  have hh := state_cell_reconstruction V E u a q hq
  have hF := value_norm_sq_intervalIntegrable (h2ToH1 u) a (a+q)
  have hW : IntervalIntegrable (fun t => ‖canonicalState u t‖^2) volume a (a+q) :=
    ((canonicalState_continuous u).norm.pow 2).intervalIntegrable a (a+q)
  have hmono : (∫ t in a..a+q,‖value (h2ToH1 u) t‖^2)≤
      ∫ t in a..a+q,‖canonicalState u t‖^2 := by
    apply intervalIntegral.integral_mono_on (by linarith) hF hW
    intro t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (canonicalState u t)) 2
  have hC := (reconstructionConstant_pos V E q hq).le
  have hfinal := (hmono.trans hh).trans (mul_le_mul_of_nonneg_left
    (add_le_add (state_norm_sq_le u a) le_rfl) hC)
  dsimp only [reconstructionConstant] at hfinal ⊢
  have hinterval (f : ℝ → ℝ) : (∫ t in a..a+q,f t)=∫ t in Floquet.periodCell q k,f t := by
    rw [intervalIntegral.integral_of_le (by linarith : a≤a+q)]
    change (∫ t in Ioc a (a+q),f t)=_
    rw [hend]
    rfl
  simpa only [hinterval] using hfinal

theorem global_reconstruction (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (q : ℝ) (hq : 1≤q) :
    ‖(u:WholeLineL2)‖^2≤reconstructionConstant V E q*
      (‖sampledValue V E u q hq‖^2+‖sampledDerivative V E u q hq‖^2+
        q*‖residual V E u‖^2) := by
  have hq0 : 0<q := by linarith
  let X := sampledValue V E u q hq
  let Y := sampledDerivative V E u q hq
  let r := fun k : ℤ => ∫ t in Floquet.periodCell q k,‖residual V E u t‖^2
  let C := reconstructionConstant V E q
  have hX := Floquet.l2_norm_sq_summable X
  have hY := Floquet.l2_norm_sq_summable Y
  have hr : Summable r := Floquet.cell_integrals_summable q hq0 _
    (wholeLineL2_integrable_norm_sq (residual V E u))
  have hsum : Summable (fun k : ℤ => C*(‖X k‖^2+‖Y k‖^2+q*r k)) :=
    ((hX.add hY).add (hr.mul_left q)).mul_left C
  have hleft := Floquet.cell_integrals_summable q hq0 _
    (value_norm_sq_integrable (h2ToH1 u))
  have hbound := hleft.tsum_le_tsum
    (fun k : ℤ => value_cell_reconstruction V E u q hq0 k) hsum
  have hrEq : (∑' k : ℤ,r k)=‖residual V E u‖^2 := by
    rw [Floquet.tsum_cell_integral_eq q hq0 _ (wholeLineL2_integrable_norm_sq _)]
    exact (wholeLineL2_norm_sq _).symm
  have hlEq : (∑' k : ℤ,∫ t in Floquet.periodCell q k,‖value (h2ToH1 u) t‖^2)=
      ‖(u:WholeLineL2)‖^2 := by
    rw [Floquet.tsum_cell_integral_eq q hq0 _ (value_norm_sq_integrable _),integral_value_norm_sq]
    rfl
  change (∑' k : ℤ,∫ t in Floquet.periodCell q k,‖value (h2ToH1 u) t‖^2)≤
    ∑' k : ℤ,C*(‖X k‖^2+‖Y k‖^2+q*r k) at hbound
  rw [hlEq,tsum_mul_left,(hX.add hY).tsum_add (hr.mul_left q),
    hX.tsum_add hY,tsum_mul_left,hrEq,← Floquet.l2_norm_sq_eq_tsum X,
    ← Floquet.l2_norm_sq_eq_tsum Y] at hbound
  exact hbound

end ACInstability.Floquet.WholeLine
