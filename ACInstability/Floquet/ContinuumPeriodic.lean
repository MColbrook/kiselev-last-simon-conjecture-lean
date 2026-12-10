/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.Periodic
public import ACInstability.Transfers.ContinuumDeterminant
public import Mathlib.MeasureTheory.Function.Floor

/-! The literal whole-line square-barrier potential and the genuine
all-energy exponential monodromy. Every definition covers negative energies
and both thresholds; no square root or oscillatory-energy assumption occurs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator
namespace ACInstability.Floquet

def continuumPeriodicPotential (q : ℕ) (l : ℝ) (x : ℝ) : ℝ :=
  periodicBarrierSite q l (Int.floor x)

theorem continuumPeriodicPotential_measurable (q : ℕ) (l : ℝ) :
    Measurable (continuumPeriodicPotential q l) :=
  (periodicBarrier q l).continuous.measurable.comp Int.measurable_floor

theorem continuumPeriodicPotential_abs_le (q : ℕ) (l x : ℝ) :
    |continuumPeriodicPotential q l x|≤|l| := periodicBarrierSite_abs_le q l _

theorem continuumPeriodicPotential_nonneg (q : ℕ) (l : ℝ) (hl : 0≤l) (x : ℝ) :
    0≤continuumPeriodicPotential q l x := by
  unfold continuumPeriodicPotential periodicBarrierSite
  split_ifs <;> positivity

theorem continuumPeriodicPotential_periodic (q : ℕ) (l : ℝ) :
    Function.Periodic (continuumPeriodicPotential q l) q := by
  intro x
  unfold continuumPeriodicPotential
  rw [Int.floor_add_natCast]
  exact periodicBarrierSite_add_period q l (Int.floor x)

theorem continuumPeriodicPotential_cell (q : ℕ) (l : ℝ) (n : ℤ) (x : ℝ)
    (hx : x∈Ico (n:ℝ) (n+1)) :
    continuumPeriodicPotential q l x=periodicBarrierSite q l n := by
  unfold continuumPeriodicPotential
  rw [Int.floor_eq_iff.mpr hx]

/-- Free propagation for q-1 units, followed by the final unit barrier. -/
def continuumMonodromy (q : ℕ) (l E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ContinuumTransfer.constantTransfer l E 1*
    ContinuumTransfer.constantTransfer 0 E ((q:ℝ)-1)

def continuumHalfTrace (q : ℕ) (l E : ℝ) : ℝ :=
  Matrix.trace (continuumMonodromy q l E)/2

theorem continuumMonodromy_det (q : ℕ) (l E : ℝ) : (continuumMonodromy q l E).det=1 := by
  rw [continuumMonodromy,Matrix.det_mul,
    Transfer.constantTransfer_det_all,
    Transfer.constantTransfer_det_all,one_mul]

theorem constantTransfer_energy_continuous (v t : ℝ) :
    Continuous (fun E : ℝ => ContinuumTransfer.constantTransfer v E t) := by
  have hg : Continuous (fun E : ℝ => ContinuumTransfer.generator v E) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ContinuumTransfer.generator] <;> fun_prop
  apply NormedSpace.exp_continuous.comp
  convert ((continuous_const : Continuous (fun _ : ℝ => t)).smul hg)
    using 1

theorem continuumMonodromy_continuous (q : ℕ) (l : ℝ) :
    Continuous (continuumMonodromy q l) :=
  (constantTransfer_energy_continuous l 1).mul (constantTransfer_energy_continuous 0 _)

theorem continuumHalfTrace_continuous (q : ℕ) (l : ℝ) :
    Continuous (continuumHalfTrace q l) :=
  ((continuumMonodromy_continuous q l).matrix_trace).div_const 2
end ACInstability.Floquet
