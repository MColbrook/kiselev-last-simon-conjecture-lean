/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Transfers.PhaseDerivatives
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Literal source complex amplitude, including its global principal-argument
phase formula. These identities hold throughout E>0, lambda<E and do not
silently assume a positive real coefficient or a small barrier. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator
open ACInstability.Background
namespace ACInstability.Transfer

def sourceZ (p : ℝ×ℝ) : ℂ :=
  Complex.exp (-(Real.sqrt p.1:ℂ)*Complex.I)*((Real.cos (Real.sqrt (p.1-p.2)):ℂ)+
    Complex.I*((((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/
      ((2:ℕ):ℝ))*Real.sin (Real.sqrt (p.1-p.2)):ℝ):ℂ))

theorem sourceZ_re (E l : ℝ) : (sourceZ (E,l)).re=continuumRealPart (E,l) := by
  rw [continuumRealPart_formula]
  simp [sourceZ, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  ring

theorem sourceZ_im (E l : ℝ) : (sourceZ (E,l)).im=continuumImagPart (E,l) := by
  rw [continuumImagPart_formula]
  simp [sourceZ, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  ring

theorem sourceZ_zero (E : ℝ) (hE : 0<E) : sourceZ (E,0)=1 := by
  apply Complex.ext
  · rw [sourceZ_re,continuumRealPart,continuumBarrierFactor_zero E 1 hE]
    norm_num
  · rw [sourceZ_im,continuumImagPart,continuumBarrierFactor_zero E 1 hE]
    norm_num

theorem sourceZ_norm_sq (E l : ℝ) (hE : 0<E) (hlE : l<E) :
    ‖sourceZ (E,l)‖^2=1+l^2*Real.sin (Real.sqrt (E-l))^2/(4*E*(E-l)) := by
  have h := continuumAmplitude_sq E l hE hlE
  rw [continuumAmplitude,Real.sq_sqrt (by positivity)] at h
  rw [Complex.sq_norm,Complex.normSq_apply,sourceZ_re,sourceZ_im]
  simpa only [pow_two] using h

theorem sourceZ_norm_pos (E l : ℝ) (hE : 0<E) (hlE : l<E) : 0<‖sourceZ (E,l)‖ := by
  have hsq := sourceZ_norm_sq E l hE hlE
  have hterm : 0≤l^2*Real.sin (Real.sqrt (E-l))^2/(4*E*(E-l)) := by positivity
  nlinarith [norm_nonneg (sourceZ (E,l))]

theorem exp_I_mul_sourceZ_re (E l t : ℝ) :
    (Complex.exp ((t:ℂ)*Complex.I)*sourceZ (E,l)).re=
      continuumRealPart (E,l)*Real.cos t-continuumImagPart (E,l)*Real.sin t := by
  simp [Complex.mul_re,Complex.exp_re,Complex.exp_im,sourceZ_re,sourceZ_im]
  ring

theorem continuumPeriod_complex_trace (E l : ℝ) (q : ℕ) (hE : 0<E) (hlE : l<E) :
    Matrix.trace (continuumPeriod E l q)/2=
      (Complex.exp (((q:ℝ)*Real.sqrt E:ℂ)*Complex.I)*sourceZ (E,l)).re := by
  have hexp := exp_I_mul_sourceZ_re E l ((q:ℝ)*Real.sqrt E)
  simp only [Complex.ofReal_mul] at hexp
  rw [hexp]
  have hnormalized : Matrix.trace (continuumConjugate E (continuumPeriod E l q))=
      Matrix.trace (continuumPeriod E l q) := by
    unfold continuumConjugate
    rw [Matrix.trace_mul_comm,←mul_assoc,
      Matrix.mul_nonsing_inv _ (continuumBasis_isUnit_det E hE),one_mul]
  rw [←hnormalized,continuumPeriod_normalized E l q hE hlE]
  simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,rotation,
    continuumRealPart,continuumImagPart,mul_comm]
  ring

theorem norm_cos_add_arg (z : ℂ) (t : ℝ) :
    ‖z‖*Real.cos (t+Complex.arg z)=(Complex.exp ((t:ℂ)*Complex.I)*z).re := by
  calc
    _ = (‖z‖*Real.cos (Complex.arg z))*Real.cos t-
        (‖z‖*Real.sin (Complex.arg z))*Real.sin t := by rw [Real.cos_add]; ring
    _ = _ := by
      rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
      simp [Complex.mul_re,Complex.exp_re,Complex.exp_im]
      ring

theorem continuumPeriod_principal_arg_phase (E l : ℝ) (q : ℕ)
    (hE : 0<E) (hlE : l<E) :
    Matrix.trace (continuumPeriod E l q)/2=‖sourceZ (E,l)‖*
      Real.cos ((q:ℝ)*Real.sqrt E+Complex.arg (sourceZ (E,l))) := by
  have harg := norm_cos_add_arg (sourceZ (E,l)) ((q:ℝ)*Real.sqrt E)
  simp only [Complex.ofReal_mul] at harg
  exact (continuumPeriod_complex_trace E l q hE hlE).trans harg.symm
end ACInstability.Transfer
