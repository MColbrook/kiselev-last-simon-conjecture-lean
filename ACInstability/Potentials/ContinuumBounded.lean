module

public import ACInstability.Potentials.Caps
public import ACInstability.Operators.Continuum

/-! Canonical actual bounded measurable potentials supplied to the
self-adjoint continuum operators and their scalar spectral measures. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace ACInstability

@[expose] def boundedContinuumBackground : Continuum.BoundedRealPotential where
  toFun := continuumBackground
  measurable := continuumBackground_measurable
  bound := ⟨1/8,by positivity⟩
  abs_le := fun x _ => by
    rw [abs_of_nonneg (continuumBackground_nonneg x)]
    exact continuumBackground_le_eighth x

@[expose] def boundedContinuumPerturbation : Continuum.BoundedRealPotential where
  toFun := continuumPerturbation
  measurable := continuumPerturbation_measurable
  bound := ⟨height 3,height_nonneg _⟩
  abs_le := fun x _ => by
    rw [abs_of_nonneg (continuumPerturbation_nonneg x)]
    exact continuumPerturbation_le_first_height x

@[expose] def boundedCappedContinuumPerturbation (J : ℕ) : Continuum.BoundedRealPotential where
  toFun := cappedContinuumPerturbation J
  measurable := cappedContinuumPerturbation_measurable J
  bound := ⟨height (J+3),height_nonneg _⟩
  abs_le := fun x _ => by
    rw [abs_of_nonneg (cappedContinuumPerturbation_nonneg J x)]
    exact min_le_right _ _

@[expose] def boundedContinuumPerturbed : Continuum.BoundedRealPotential where
  toFun := fun x => continuumBackground x+continuumPerturbation x
  measurable := continuumBackground_measurable.add continuumPerturbation_measurable
  bound := ⟨1/8+height 3,add_nonneg (by norm_num) (height_nonneg _)⟩
  abs_le := fun x _ => by
    rw [abs_of_nonneg (add_nonneg (continuumBackground_nonneg x) (continuumPerturbation_nonneg x))]
    exact add_le_add (continuumBackground_le_eighth x) (continuumPerturbation_le_first_height x)

@[expose] def boundedCappedContinuumPerturbed (J : ℕ) : Continuum.BoundedRealPotential where
  toFun := fun x => continuumBackground x+cappedContinuumPerturbation J x
  measurable := continuumBackground_measurable.add (cappedContinuumPerturbation_measurable J)
  bound := ⟨1/8+height (J+3),add_nonneg (by norm_num) (height_nonneg _)⟩
  abs_le := fun x _ => by
    rw [abs_of_nonneg (add_nonneg (continuumBackground_nonneg x) (cappedContinuumPerturbation_nonneg J x))]
    exact add_le_add (continuumBackground_le_eighth x) (min_le_right _ _)

@[simp] theorem boundedContinuumBackground_apply (x : ℝ) :
    boundedContinuumBackground x=continuumBackground x := rfl

@[simp] theorem boundedContinuumPerturbation_apply (x : ℝ) :
    boundedContinuumPerturbation x=continuumPerturbation x := rfl

@[simp] theorem boundedCappedContinuumPerturbation_apply (J : ℕ) (x : ℝ) :
    boundedCappedContinuumPerturbation J x=cappedContinuumPerturbation J x := rfl

@[simp] theorem boundedContinuumPerturbed_apply (x : ℝ) :
    boundedContinuumPerturbed x=continuumBackground x+continuumPerturbation x := rfl

@[simp] theorem boundedCappedContinuumPerturbed_apply (J : ℕ) (x : ℝ) :
    boundedCappedContinuumPerturbed J x=continuumBackground x+cappedContinuumPerturbation J x := rfl

theorem boundedContinuumBackground_nonneg (x : ℝ) : 0≤boundedContinuumBackground x :=
  continuumBackground_nonneg x

theorem boundedContinuumPerturbed_nonneg (x : ℝ) : 0≤boundedContinuumPerturbed x :=
  add_nonneg (continuumBackground_nonneg x) (continuumPerturbation_nonneg x)

theorem boundedCappedContinuumPerturbed_nonneg (J : ℕ) (x : ℝ) :
    0≤boundedCappedContinuumPerturbed J x :=
  add_nonneg (continuumBackground_nonneg x) (cappedContinuumPerturbation_nonneg J x)

theorem boundedCappedContinuumPerturbed_eq_on_tail (J : ℕ) (x : ℝ)
    (hx : (blockStart J:ℝ)≤x) :
    boundedCappedContinuumPerturbed J x=boundedContinuumPerturbed x := by
  simp only [boundedCappedContinuumPerturbed_apply,boundedContinuumPerturbed_apply,
    cappedContinuumPerturbation_eq_on_tail J x hx]

end ACInstability
