module
public import ACInstability.Background.ContinuumBlocks
public import ACInstability.Transfers.PerturbedBlocks
public import ACInstability.Transfers.ContinuumDeterminant

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open ACInstability.Background ACInstability.ContinuumTransfer
open scoped Matrix.Norms.L2Operator
namespace ACInstability.Transfer

theorem continuumEndpointFrom_congr (v w : ℕ → ℝ) (E : ℝ) (a n : ℕ)
    (h : ∀ i, i<n → v (a+i)=w (a+i)) :
    continuumEndpointFrom v E a n=continuumEndpointFrom w E a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [continuumEndpointFrom]
    rw [h n (by omega),ih (fun i hi => h i (by omega))]

theorem continuumEndpointFrom_energy_shift (v : ℕ → ℝ) (E c : ℝ) (a n : ℕ) :
    continuumEndpointFrom (fun k => v k+c) E a n=continuumEndpointFrom v (E-c) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [continuumEndpointFrom,ih]
    have hh : constantTransfer (v (a+n)+c) E 1=constantTransfer (v (a+n)) (E-c) 1 := by
      rw [constantTransfer_energy_shift (v (a+n)+c) E 1,
        constantTransfer_energy_shift (v (a+n)) (E-c) 1]
      congr 1
      ring
    rw [hh]

theorem continuumEndpointFrom_relative (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    endpointTransfer v E (a+n)*(endpointTransfer v E a)⁻¹=continuumEndpointFrom v E a n := by
  have hu : IsUnit (endpointTransfer v E a).det := by rw [endpointTransfer_det]; exact isUnit_one
  rw [endpointTransfer_concat,mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]

theorem continuumTransfer_relative_at_nat (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    transfer v E (a+n:ℕ)*(transfer v E a)⁻¹=continuumEndpointFrom v E a n := by
  rw [transfer_nat,transfer_nat,continuumEndpointFrom_relative]

theorem background_continuum_periods_from (E : ℝ) (t a r : ℕ)
    (har : a+r≤stepCount (t+3)^2) :
    continuumEndpointFrom backgroundSite E (blockStart t+a*period (t+3))
      (r*period (t+3))=continuumPeriod E (barrierHeight (t+3)) (period (t+3))^r := by
  induction r with
  | zero => simp [continuumEndpointFrom]
  | succ r ih =>
    rw [Nat.succ_mul,continuumEndpointFrom_concat,ih (by omega)]
    have heq : blockStart t+a*period (t+3)+r*period (t+3)=
        blockStart t+(a+r)*period (t+3) := by ring
    rw [heq,background_continuum_one_period E t (a+r) (by omega),pow_succ']

theorem perturbed_continuum_transfer_step (E : ℝ) (t s : ℕ) (hs : s<stepCount (t+3)) :
    continuumEndpointFrom (fun n => backgroundSite n+perturbationSite n) E
      (blockStart t+s*stepLength (t+3)) (stepLength (t+3)) =
      continuumPeriod (E-((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3))
        (barrierHeight (t+3)) (period (t+3))^stepCount (t+3) := by
  let c := ((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3)
  calc
    _ = continuumEndpointFrom (fun n => backgroundSite n+c) E
        (blockStart t+s*stepLength (t+3)) (stepLength (t+3)) := by
      apply continuumEndpointFrom_congr
      intro i hi
      rw [perturbationSite_step_constant t s i hs hi]
    _ = continuumEndpointFrom backgroundSite (E-c)
        (blockStart t+s*stepLength (t+3)) (stepLength (t+3)) :=
      continuumEndpointFrom_energy_shift _ _ _ _ _
    _ = _ := by
      unfold stepLength
      rw [← Nat.mul_assoc]
      exact background_continuum_periods_from (E-c) t (s*stepCount (t+3)) (stepCount (t+3))
        (by nlinarith)

theorem perturbed_continuum_transfer_relative_step (E : ℝ) (t s : ℕ) (hs : s<stepCount (t+3)) :
    transfer (fun n => backgroundSite n+perturbationSite n) E
        (blockStart t+(s+1)*stepLength (t+3):ℕ) *
      (transfer (fun n => backgroundSite n+perturbationSite n) E
        (blockStart t+s*stepLength (t+3):ℕ))⁻¹ =
      continuumPeriod (E-((stepCount (t+3):ℝ)-(s:ℝ))*stepDrop (t+3))
        (barrierHeight (t+3)) (period (t+3))^stepCount (t+3) := by
  have heq : blockStart t+(s+1)*stepLength (t+3)=
      (blockStart t+s*stepLength (t+3))+stepLength (t+3) := by ring
  rw [heq,continuumTransfer_relative_at_nat,perturbed_continuum_transfer_step E t s hs]

theorem continuumTransfer_relative_congr_tail (u v : ℕ → ℝ) (E : ℝ) (N a n : ℕ)
    (huv : ∀ k, N≤k → u k=v k) (ha : N≤a) :
    transfer u E (a+n:ℕ)*(transfer u E a)⁻¹=transfer v E (a+n:ℕ)*(transfer v E a)⁻¹ := by
  rw [continuumTransfer_relative_at_nat,continuumTransfer_relative_at_nat]
  apply continuumEndpointFrom_congr
  intro i hi
  exact huv (a+i) (by omega)
end ACInstability.Transfer
