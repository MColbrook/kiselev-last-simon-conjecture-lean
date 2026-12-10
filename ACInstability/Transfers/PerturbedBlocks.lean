module
public import ACInstability.Background.DiscreteBlocks

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
open ACInstability.Background
namespace ACInstability.Transfer

theorem background_transfer_periods_from (E : ℝ) (t a r : ℕ)
    (har : a+r≤stepCount (t+3)^2) :
    discreteTransferFrom backgroundSite E (blockStart t+a*period (t+3))
      (r*period (t+3)) =
      discreteCell E (barrierHeight (t+3)) (period (t+3)-1)^r := by
  induction r with
  | zero => simp [discreteTransferFrom]
  | succ r ih =>
    rw [Nat.succ_mul, discreteTransferFrom_concat, ih (by omega)]
    have heq : blockStart t+a*period (t+3)+r*period (t+3) =
        blockStart t+(a+r)*period (t+3) := by ring
    rw [heq, background_transfer_one_period E t (a+r) (by omega), pow_succ']

theorem perturbationSite_step_constant (t s i : ℕ)
    (hs : s<stepCount (t+3)) (hi : i<stepLength (t+3)) :
    perturbationSite ((blockStart t+s*stepLength (t+3))+i) =
      ((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3) := by
  have hl := stepLength_pos (t+3)
  have hoff : s*stepLength (t+3)+i<blockLength t := by
    dsimp [blockLength]
    nlinarith
  rw [Nat.add_assoc, perturbationSite_at_offset t _ hoff]
  have hdiv : (s*stepLength (t+3)+i)/stepLength (t+3)=s := by
    simp [Nat.add_div, Nat.div_eq_of_lt hi, Nat.mul_div_cancel _ hl]
    exact Nat.mod_lt i hl
  rw [hdiv]
  rw [Nat.cast_sub (Nat.le_of_lt hs)]

/-- A selected actual perturbation step is exactly a constant energy shift
of m copies of the genuine background cell. -/
theorem perturbed_transfer_step (E : ℝ) (t s : ℕ) (hs : s<stepCount (t+3)) :
    discreteTransferFrom (fun n => backgroundSite n+perturbationSite n) E
      (blockStart t+s*stepLength (t+3)) (stepLength (t+3)) =
      discreteCell (E-((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3))
        (barrierHeight (t+3)) (period (t+3)-1)^stepCount (t+3) := by
  let c := ((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3)
  calc
    _ = discreteTransferFrom (fun n => backgroundSite n+c) E
        (blockStart t+s*stepLength (t+3)) (stepLength (t+3)) := by
      apply discreteTransferFrom_congr
      intro i hi
      rw [perturbationSite_step_constant t s i hs hi]
    _ = discreteTransferFrom backgroundSite (E-c)
        (blockStart t+s*stepLength (t+3)) (stepLength (t+3)) :=
      discreteTransferFrom_energy_shift _ _ _ _ _
    _ = _ := by
      unfold stepLength
      rw [← Nat.mul_assoc]
      exact background_transfer_periods_from (E-c) t (s*stepCount (t+3)) (stepCount (t+3))
        (by nlinarith)

theorem perturbed_transfer_relative_step (E : ℝ) (t s : ℕ) (hs : s<stepCount (t+3)) :
    discreteTransfer (fun n => backgroundSite n+perturbationSite n) E
        (blockStart t+(s+1)*stepLength (t+3)) *
      (discreteTransfer (fun n => backgroundSite n+perturbationSite n) E
        (blockStart t+s*stepLength (t+3)))⁻¹ =
      discreteCell (E-((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3))
        (barrierHeight (t+3)) (period (t+3)-1)^stepCount (t+3) := by
  have heq : blockStart t+(s+1)*stepLength (t+3) =
      (blockStart t+s*stepLength (t+3))+stepLength (t+3) := by ring
  rw [heq, discreteTransfer_relative, perturbed_transfer_step E t s hs]
end ACInstability.Transfer
