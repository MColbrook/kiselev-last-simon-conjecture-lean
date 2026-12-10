module

public import ACInstability.Continuum.Translation

/-! Boundary-independent interpolation on the genuine H² half-line space.
Green's identity controls the first derivative by the actual L² graph of
the second derivative, without choosing an endpoint condition. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped NNReal InnerProductSpace LinearPMap

namespace ACInstability.Continuum

theorem trace_norm_sq_le (u : sobolevH1) :
    ‖trace u‖^2≤2*‖(u:HalfLineL2)‖*‖maximalDerivative u‖ := by
  have hn : starRingEnd ℂ (trace u)*trace u=((‖trace u‖^2:ℝ):ℂ) := by
    calc
      _ = ⟪trace u,trace u⟫_ℂ := by simp only [RCLike.inner_apply,mul_comm]
      _ = _ := by
        rw [inner_self_eq_norm_sq_to_K]
        exact (Complex.ofReal_pow ‖trace u‖ 2).symm
  have h := congrArg Complex.re (sobolevH1_green u u)
  rw [neg_mul,hn] at h
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re] at h
  have ha := Complex.abs_re_le_norm ⟪(u:HalfLineL2),maximalDerivative u⟫_ℂ
  have hb := Complex.abs_re_le_norm ⟪maximalDerivative u,(u:HalfLineL2)⟫_ℂ
  have hna := norm_inner_le_norm (𝕜 := ℂ) (u:HalfLineL2) (maximalDerivative u)
  have hnb := norm_inner_le_norm (𝕜 := ℂ) (maximalDerivative u) (u:HalfLineL2)
  nlinarith [(abs_le.mp ha).1,(abs_le.mp hb).1]

theorem h2_first_derivative_sq_le (u : sobolevH2) :
    ‖(h2FirstDerivative u:HalfLineL2)‖^2≤
      ‖(u:HalfLineL2)‖*‖h2SecondDerivative u‖+
        ‖(h2FirstDerivative u:HalfLineL2)‖*(‖(u:HalfLineL2)‖+‖h2SecondDerivative u‖) := by
  have ht := trace_norm_sq_le (h2ToH1 u)
  have hd := trace_norm_sq_le (h2FirstDerivative u)
  have hprod : ‖trace (h2ToH1 u)‖*‖trace (h2FirstDerivative u)‖≤
      ‖(h2FirstDerivative u:HalfLineL2)‖*(‖(u:HalfLineL2)‖+‖h2SecondDerivative u‖) := by
    change ‖trace (h2ToH1 u)‖^2≤2*‖(u:HalfLineL2)‖*‖(h2FirstDerivative u:HalfLineL2)‖ at ht
    change ‖trace (h2FirstDerivative u)‖^2≤2*‖(h2FirstDerivative u:HalfLineL2)‖*‖h2SecondDerivative u‖ at hd
    nlinarith [sq_nonneg (‖trace (h2ToH1 u)‖-‖trace (h2FirstDerivative u)‖)]
  have h := congrArg Complex.re (sobolevH1_green (h2ToH1 u) (h2FirstDerivative u))
  change (⟪(u:HalfLineL2),h2SecondDerivative u⟫_ℂ+
      ⟪(h2FirstDerivative u:HalfLineL2),(h2FirstDerivative u:HalfLineL2)⟫_ℂ).re=
    (-(starRingEnd ℂ (trace (h2ToH1 u)))*trace (h2FirstDerivative u)).re at h
  have hself : (⟪(h2FirstDerivative u:HalfLineL2),(h2FirstDerivative u:HalfLineL2)⟫_ℂ).re=
      ‖(h2FirstDerivative u:HalfLineL2)‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (h2FirstDerivative u:HalfLineL2)).symm
  rw [Complex.add_re,hself] at h
  have hbound := Complex.re_le_norm (-(starRingEnd ℂ (trace (h2ToH1 u)))*trace (h2FirstDerivative u))
  simp only [norm_mul,norm_neg] at hbound
  have hstar : ‖starRingEnd ℂ (trace (h2ToH1 u))‖=‖trace (h2ToH1 u)‖ := by
    change ‖star (trace (h2ToH1 u))‖=‖trace (h2ToH1 u)‖
    exact norm_star _
  rw [hstar] at hbound
  have hre := Complex.abs_re_le_norm ⟪(u:HalfLineL2),h2SecondDerivative u⟫_ℂ
  have hnorm := norm_inner_le_norm (𝕜 := ℂ) (u:HalfLineL2) (h2SecondDerivative u)
  nlinarith [(abs_le.mp hre).1]

theorem norm_h2FirstDerivative_le_graph (u : sobolevH2) :
    ‖(h2FirstDerivative u:HalfLineL2)‖≤2*(‖(u:HalfLineL2)‖+‖h2SecondDerivative u‖) := by
  have h := h2_first_derivative_sq_le u
  let A := ‖(u:HalfLineL2)‖
  let B := ‖(h2FirstDerivative u:HalfLineL2)‖
  let C := ‖h2SecondDerivative u‖
  change B≤2*(A+C)
  have hA : 0≤A := norm_nonneg _
  have hB : 0≤B := norm_nonneg _
  have hC : 0≤C := norm_nonneg _
  change B^2≤A*C+B*(A+C) at h
  by_contra hneg
  have hgt : 2*(A+C)<B := lt_of_not_ge hneg
  have hp : 0<(B-2*(A+C))*B := mul_pos (by linarith) (by linarith)
  have hq : 0≤(B-2*(A+C))*(A+C) := mul_nonneg (by linarith) (add_nonneg hA hC)
  nlinarith [sq_nonneg A,sq_nonneg C,mul_nonneg hA hC]

theorem norm_traceH2At_le_graph (x : ℝ≥0) (u : sobolevH2) :
    ‖traceH2At x u‖≤‖boundaryLift‖*(3*‖(u:HalfLineL2)‖+2*‖h2SecondDerivative u‖) := by
  exact (norm_traceH2At_le x u).trans (mul_le_mul_of_nonneg_left
    (by linarith [norm_h2FirstDerivative_le_graph u]) (norm_nonneg boundaryLift))

theorem norm_derivativeTraceAt_le_graph (x : ℝ≥0) (u : sobolevH2) :
    ‖derivativeTraceAt x u‖≤‖boundaryLift‖*(2*‖(u:HalfLineL2)‖+3*‖h2SecondDerivative u‖) := by
  exact (norm_derivativeTraceAt_le x u).trans (mul_le_mul_of_nonneg_left
    (by linarith [norm_h2FirstDerivative_le_graph u]) (norm_nonneg boundaryLift))

end ACInstability.Continuum
