module

public import ACInstability.Transfers.ExactHyperbolic
public import Mathlib.Tactic.Module

/-! Hyperbolic two-component transfer defects for an isometric shift.
The cofactor identity reduces the matrix recurrence to two scalar factors.
This estimate is independent of the discrete/continuum realization.
-/

public noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem small_scalar_shift_lower (S : H →L[ℝ] H) (hS : ∀ u, ‖S u‖ = ‖u‖)
    (r : ℝ) (u : H) : (1 - |r|) * ‖u‖ ≤ ‖S u - r • u‖ := by
  have h := norm_add_le (S u - r • u) (r • u)
  rw [sub_add_cancel, hS, norm_smul, Real.norm_eq_abs] at h
  linarith

theorem large_scalar_shift_lower (S : H →L[ℝ] H) (hS : ∀ u, ‖S u‖ = ‖u‖)
    (r : ℝ) (u : H) : (|r| - 1) * ‖u‖ ≤ ‖S u - r • u‖ := by
  have h := norm_sub_le (S u) (S u - r • u)
  rw [sub_sub_cancel, hS, norm_smul, Real.norm_eq_abs] at h
  linarith

theorem factored_shift_lower (S : H →L[ℝ] H) (hS : ∀ u, ‖S u‖ = ‖u‖)
    (p m : ℝ) (hp : 1 < |p|) (hm : |m| < 1) (u : H) :
    ((|p| - 1) * (1 - |m|)) * ‖u‖ ≤
      ‖S (S u - m • u) - p • (S u - m • u)‖ := by
  have hl := small_scalar_shift_lower S hS m u
  have hr := large_scalar_shift_lower S hS p (S u - m • u)
  calc
    _ = (|p| - 1) * ((1 - |m|) * ‖u‖) := by ring
    _ ≤ (|p| - 1) * ‖S u - m • u‖ :=
      mul_le_mul_of_nonneg_left hl (sub_pos.mpr hp).le
    _ ≤ _ := hr

theorem cofactor_first (S : H →L[ℝ] H) (a b c d p m : ℝ)
    (hs : p + m = a + d) (hp : p * m = a * d - b * c) (u v : H) :
    S (S u - m • u) - p • (S u - m • u) =
      S (S u - a • u - b • v) - d • (S u - a • u - b • v) +
        b • (S v - c • u - d • v) := by
  calc
    _ = S (S u) - (p + m) • S u + (p * m) • u := by
      simp only [map_sub, map_smul]
      module
    _ = S (S u) - (a + d) • S u + (a * d - b * c) • u := by rw [hs, hp]
    _ = _ := by
      simp only [map_sub, map_smul]
      module

theorem cofactor_second (S : H →L[ℝ] H) (a b c d p m : ℝ)
    (hs : p + m = a + d) (hp : p * m = a * d - b * c) (u v : H) :
    S (S v - m • v) - p • (S v - m • v) =
      S (S v - c • u - d • v) - a • (S v - c • u - d • v) +
        c • (S u - a • u - b • v) := by
  calc
    _ = S (S v) - (p + m) • S v + (p * m) • v := by
      simp only [map_sub, map_smul]
      module
    _ = S (S v) - (d + a) • S v + (d * a - c * b) • v := by
      rw [hs, hp]
      module
    _ = _ := by
      simp only [map_sub, map_smul]
      module

theorem root_pair_shift_coercivity (S : H →L[ℝ] H) (hS : ∀ u, ‖S u‖ = ‖u‖)
    (a b c d p m : ℝ) (hs : p + m = a + d) (hprod : p * m = a * d - b * c)
    (hp : 1 < |p|) (hm : |m| < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : H,
      ‖u‖ + ‖v‖ ≤ C *
        (‖S u - a • u - b • v‖ + ‖S v - c • u - d • v‖) := by
  let α := (|p| - 1) * (1 - |m|)
  let B := 2 + |a| + |b| + |c| + |d|
  have hα : 0 < α := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hm)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B / α, div_pos hB hα, ?_⟩
  intro u v
  let f := S u - a • u - b • v
  let g := S v - c • u - d • v
  have hfirst : α * ‖u‖ ≤ (1 + |d|) * ‖f‖ + |b| * ‖g‖ := by
    calc
      _ ≤ ‖S (S u - m • u) - p • (S u - m • u)‖ :=
        factored_shift_lower S hS p m hp hm u
      _ = ‖S f - d • f + b • g‖ := by rw [cofactor_first S a b c d p m hs hprod]
      _ ≤ (‖S f‖ + ‖d • f‖) + ‖b • g‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = _ := by rw [hS, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; ring
  have hsecond : α * ‖v‖ ≤ (1 + |a|) * ‖g‖ + |c| * ‖f‖ := by
    calc
      _ ≤ ‖S (S v - m • v) - p • (S v - m • v)‖ :=
        factored_shift_lower S hS p m hp hm v
      _ = ‖S g - a • g + c • f‖ := by rw [cofactor_second S a b c d p m hs hprod]
      _ ≤ (‖S g‖ + ‖a • g‖) + ‖c • f‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = _ := by rw [hS, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; ring
  have hbound : α * (‖u‖ + ‖v‖) ≤ B * (‖f‖ + ‖g‖) := by
    have h1 : 0 ≤ (1 + |a| + |b|) * ‖f‖ := by positivity
    have h2 : 0 ≤ (1 + |c| + |d|) * ‖g‖ := by positivity
    calc
      _ = α * ‖u‖ + α * ‖v‖ := by ring
      _ ≤ ((1 + |d|) * ‖f‖ + |b| * ‖g‖) +
          ((1 + |a|) * ‖g‖ + |c| * ‖f‖) := add_le_add hfirst hsecond
      _ ≤ ((1 + |d|) * ‖f‖ + |b| * ‖g‖) +
          ((1 + |a|) * ‖g‖ + |c| * ‖f‖) +
          ((1 + |a| + |b|) * ‖f‖ + (1 + |c| + |d|) * ‖g‖) :=
        le_add_of_nonneg_right (add_nonneg h1 h2)
      _ = _ := by dsimp [B]; ring
  change ‖u‖ + ‖v‖ ≤ B / α * (‖f‖ + ‖g‖)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hα).mpr
  simpa only [mul_comm α] using hbound

/-- A fixed positive bound for genuine bilateral hyperbolic monodromy
defects. Complex sequence spaces use their restriction of scalars to real. -/
theorem hyperbolic_shift_coercivity (A : Mat2) (hdet : A.det = 1)
    (hgap : 1 < |Matrix.trace A / 2|)
    (S : H →L[ℝ] H) (hS : ∀ u, ‖S u‖ = ‖u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : H,
      ‖u‖ + ‖v‖ ≤ C *
        (‖S u - A 0 0 • u - A 0 1 • v‖ + ‖S v - A 1 0 • u - A 1 1 • v‖) := by
  obtain ⟨hg, hc, hsin, _, _⟩ := hyperbolic_parameter A hgap
  obtain ⟨hs, hp, hpabs, hmabs⟩ := hyperbolic_root_pair A hdet hgap
  have hpu : 1 < Real.exp (hyperbolicExponent A) := Real.one_lt_exp_iff.mpr hg
  have hms : Real.exp (-hyperbolicExponent A) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hg)
  simp only [Matrix.trace_fin_two] at hs
  simp only [Matrix.det_fin_two] at hp
  exact root_pair_shift_coercivity S hS _ _ _ _ _ _ hs hp
    (by rw [hpabs]; exact hpu) (by rw [hmabs]; exact hms)
end ACInstability.Floquet
