module

public import ACInstability.Transfers.DiscreteCell
public import ACInstability.Transfers.ContinuumODE
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FunProp

/-! Actual continuum constant cells, smooth normalized barrier factors and
uniform compact-energy rotation errors. All matrix norms are Euclidean. -/

public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator
open Set Filter
open ACInstability.Transfer

namespace ACInstability.Background

abbrev CellParameters := (ℝ × ℝ) × ℝ

@[expose] def cellParameterDomain : Set CellParameters :=
  {p | 0 < p.1.1 ∧ p.1.2 < p.1.1}

@[expose] def matrixUnit (i j : Fin 2) : Mat2 := fun a b => if a = i ∧ b = j then 1 else 0

/-- `S(E)⁻¹ F_sqrt(E-l)(t) S(E)` in the fixed background coordinates. -/
@[expose] def normalizedContinuumConstant (E l t : ℝ) : Mat2 :=
  !![Real.cos (Real.sqrt (E - l) * t),
      -(Real.sqrt E / Real.sqrt (E - l)) * Real.sin (Real.sqrt (E - l) * t);
    (Real.sqrt (E - l) / Real.sqrt E) * Real.sin (Real.sqrt (E - l) * t),
      Real.cos (Real.sqrt (E - l) * t)]

/-- The bracketed barrier factor in equation `eq:continuum-normalisation`,
including the whole partial-barrier range `0≤t≤1`. -/
@[expose] def continuumBarrierFactor (E l t : ℝ) : Mat2 :=
  normalizedContinuumConstant E l t * rotation (-Real.sqrt E * t)

theorem normalizedContinuumConstant_representation (E l t : ℝ) :
    normalizedContinuumConstant E l t =
      Real.cos (Real.sqrt (E - l) * t) • matrixUnit 0 0 +
      (-(Real.sqrt E / Real.sqrt (E - l)) * Real.sin (Real.sqrt (E - l) * t)) • matrixUnit 0 1 +
      ((Real.sqrt (E - l) / Real.sqrt E) * Real.sin (Real.sqrt (E - l) * t)) • matrixUnit 1 0 +
      Real.cos (Real.sqrt (E - l) * t) • matrixUnit 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalizedContinuumConstant, matrixUnit]

theorem rotation_representation (t : ℝ) :
    rotation t = Real.cos t • matrixUnit 0 0 + (-Real.sin t) • matrixUnit 0 1 +
      Real.sin t • matrixUnit 1 0 + Real.cos t • matrixUnit 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, matrixUnit]

theorem normalizedContinuumConstant_contDiffOn :
    ContDiffOn ℝ 1 (fun p : CellParameters => normalizedContinuumConstant p.1.1 p.1.2 p.2)
      cellParameterDomain := by
  have hE : ContDiffOn ℝ 1 (fun p : CellParameters => p.1.1) cellParameterDomain := by fun_prop
  have hl : ContDiffOn ℝ 1 (fun p : CellParameters => p.1.2) cellParameterDomain := by fun_prop
  have ht : ContDiffOn ℝ 1 (fun p : CellParameters => p.2) cellParameterDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  have hh := (hE.sub hl).sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hk0 : ∀ p ∈ cellParameterDomain, Real.sqrt p.1.1 ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr hp.1).ne'
  have hh0 : ∀ p ∈ cellParameterDomain, Real.sqrt (p.1.1 - p.1.2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hcos := (hh.mul ht).cos
  have hsin := (hh.mul ht).sin
  simp_rw [normalizedContinuumConstant_representation]
  exact (((hcos.smul_const (matrixUnit 0 0)).add
    ((((hk.div hh hh0).neg).mul hsin).smul_const (matrixUnit 0 1))).add
    (((hh.div hk hk0).mul hsin).smul_const (matrixUnit 1 0))).add
    (hcos.smul_const (matrixUnit 1 1))

theorem rotation_contDiffOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {g : X → ℝ} (hg : ContDiffOn ℝ 1 g s) :
    ContDiffOn ℝ 1 (fun x => rotation (g x)) s := by
  simp_rw [rotation_representation]
  exact (((hg.cos.smul_const (matrixUnit 0 0)).add
    (hg.sin.neg.smul_const (matrixUnit 0 1))).add
    (hg.sin.smul_const (matrixUnit 1 0))).add (hg.cos.smul_const (matrixUnit 1 1))

theorem continuumBarrierFactor_contDiffOn :
    ContDiffOn ℝ 1 (fun p : CellParameters => continuumBarrierFactor p.1.1 p.1.2 p.2)
      cellParameterDomain := by
  have hE : ContDiffOn ℝ 1 (fun p : CellParameters => p.1.1) cellParameterDomain := by fun_prop
  have ht : ContDiffOn ℝ 1 (fun p : CellParameters => p.2) cellParameterDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  exact normalizedContinuumConstant_contDiffOn.mul (rotation_contDiffOn (hk.neg.mul ht))

theorem normalizedContinuumConstant_zero (E t : ℝ) (hE : 0 < E) :
    normalizedContinuumConstant E 0 t = rotation (Real.sqrt E * t) := by
  have hk : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalizedContinuumConstant, rotation, hk]

theorem continuumBarrierFactor_zero (E t : ℝ) (hE : 0 < E) :
    continuumBarrierFactor E 0 t = 1 := by
  rw [continuumBarrierFactor, normalizedContinuumConstant_zero E t hE, rotation_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

@[expose] def continuumCellBox (a b : ℝ) : Set CellParameters :=
  (Icc a b ×ˢ Icc (0 : ℝ) (a / 2)) ×ˢ Icc (0 : ℝ) 1

theorem continuumCellBox_subset_domain (a b : ℝ) (ha : 0 < a) :
    continuumCellBox a b ⊆ cellParameterDomain := by
  intro p hp
  have hE := hp.1.1.1
  have hl := hp.1.2.2
  exact ⟨by linarith, by linarith⟩

/-- The compact-energy `O(l)` bound is uniform in barrier length `0≤t≤1`
and independent of the free length or period. The constant is obtained from
Mathlib's checked C¹-on-compact-convex-set Lipschitz theorem. -/
theorem continuumBarrierFactor_uniform_error (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E ∈ Icc a b, ∀ l ∈ Icc (0 : ℝ) (a / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, ‖continuumBarrierFactor E l t - 1‖ ≤ C * l := by
  have hcompact : IsCompact (continuumCellBox a b) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hconvex : Convex ℝ (continuumCellBox a b) :=
    (convex_Icc a b).prod (convex_Icc (0 : ℝ) (a / 2)) |>.prod (convex_Icc (0 : ℝ) 1)
  have hdiff := continuumBarrierFactor_contDiffOn.mono (continuumCellBox_subset_domain a b ha)
  obtain ⟨K, hK⟩ := hdiff.exists_lipschitzOnWith (by norm_num : (1 : WithTop ℕ∞) ≠ 0) hconvex hcompact
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro E hE l hl t ht
  have hp : ((E, l), t) ∈ continuumCellBox a b := ⟨⟨hE, hl⟩, ht⟩
  have hq : ((E, 0), t) ∈ continuumCellBox a b := ⟨⟨hE, ⟨le_rfl, by linarith⟩⟩, ht⟩
  have h := hK.dist_le_mul ((E, l), t) hp ((E, 0), t) hq
  change dist (continuumBarrierFactor E l t) (continuumBarrierFactor E 0 t) ≤
    (K : ℝ) * dist (((E, l), t) : CellParameters) ((E, 0), t) at h
  rw [continuumBarrierFactor_zero E t (ha.trans_le hE.1), dist_eq_norm] at h
  have hdist : dist (((E, l), t) : CellParameters) ((E, 0), t) = l := by
    simp [Prod.dist_eq, abs_of_nonneg hl.1]; exact hl.1
  rw [hdist] at h
  nlinarith [hl.1]

@[expose] def continuumConjugate (E : ℝ) (A : Mat2) : Mat2 :=
  (continuumBasis (Real.sqrt E))⁻¹ * A * continuumBasis (Real.sqrt E)

theorem continuumBasis_det_formula (k : ℝ) : (continuumBasis k).det = -k := by
  simp [continuumBasis, Matrix.det_fin_two_of]

theorem continuumBasis_isUnit_det (E : ℝ) (hE : 0 < E) :
    IsUnit (continuumBasis (Real.sqrt E)).det := by
  rw [continuumBasis_det_formula]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (Real.sqrt_pos.mpr hE).ne')

theorem continuumConjugate_mul (E : ℝ) (hE : 0 < E) (A B : Mat2) :
    continuumConjugate E (A * B) = continuumConjugate E A * continuumConjugate E B := by
  unfold continuumConjugate
  symm
  calc
    _ = (continuumBasis (Real.sqrt E))⁻¹ * A *
        (continuumBasis (Real.sqrt E) * (continuumBasis (Real.sqrt E))⁻¹) * B *
        continuumBasis (Real.sqrt E) := by simp only [mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ (continuumBasis_isUnit_det E hE)]
      simp only [mul_one, mul_assoc]

theorem continuumConjugate_pow (E : ℝ) (hE : 0 < E) (A : Mat2) (n : ℕ) :
    continuumConjugate E (A ^ n) = continuumConjugate E A ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, continuumConjugate, mul_one,
      Matrix.nonsing_inv_mul _ (continuumBasis_isUnit_det E hE)]
  | succ n ih => rw [pow_succ, continuumConjugate_mul E hE, ih, pow_succ]

/-- The displayed normalized matrix is the conjugate of the genuine ODE
fundamental matrix, using its proved shifted-wavenumber identification. -/
theorem continuumConstant_conjugacy (E l t : ℝ) (hE : 0 < E) (hlE : l < E) :
    continuumConjugate E (ContinuumTransfer.constantTransfer l E t) =
      normalizedContinuumConstant E l t := by
  have hk : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hh : Real.sqrt (E - l) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlE)).ne'
  have hshape : continuumFree (Real.sqrt (E - l)) t * continuumBasis (Real.sqrt E) =
      continuumBasis (Real.sqrt E) * normalizedContinuumConstant E l t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [continuumFree, continuumBasis, normalizedContinuumConstant]
    all_goals field_simp
  rw [ContinuumTransfer.constantTransfer_eq_continuumFree_shift l E (Real.sqrt (E - l)) t hh
    (Real.sq_sqrt (sub_pos.mpr hlE).le).symm]
  rw [continuumConjugate, mul_assoc, hshape, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (continuumBasis_isUnit_det E hE), one_mul]

theorem continuumFree_conjugacy (E t : ℝ) (hE : 0 < E) :
    continuumConjugate E (ContinuumTransfer.constantTransfer 0 E t) = rotation (Real.sqrt E * t) := by
  rw [continuumConstant_conjugacy E 0 t hE hE, normalizedContinuumConstant_zero E t hE]

/-- A physical continuum period: q-1 free units followed by one barrier unit. -/
@[expose] def continuumPeriod (E l : ℝ) (q : ℕ) : Mat2 :=
  ContinuumTransfer.constantTransfer l E 1 *
    ContinuumTransfer.constantTransfer 0 E ((q : ℝ) - 1)

theorem continuumPeriod_normalized (E l : ℝ) (q : ℕ) (hE : 0 < E) (hlE : l < E) :
    continuumConjugate E (continuumPeriod E l q) =
      continuumBarrierFactor E l 1 * rotation (Real.sqrt E * (q : ℝ)) := by
  rw [continuumPeriod, continuumConjugate_mul E hE,
    continuumConstant_conjugacy E l 1 hE hlE, continuumFree_conjugacy E _ hE]
  rw [continuumBarrierFactor, mul_assoc, rotation_add]
  have hphase : -Real.sqrt E * 1 + Real.sqrt E * (q : ℝ) = Real.sqrt E * ((q : ℝ) - 1) := by ring
  rw [hphase]

theorem continuumConstant_det (E l t : ℝ) (hlE : l < E) :
    (ContinuumTransfer.constantTransfer l E t).det = 1 := by
  have hh : Real.sqrt (E - l) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlE)).ne'
  rw [ContinuumTransfer.constantTransfer_eq_continuumFree_shift l E (Real.sqrt (E - l)) t hh
    (Real.sq_sqrt (sub_pos.mpr hlE).le).symm]
  exact continuumFree_det _ _ hh

theorem continuumPeriod_det (E l : ℝ) (q : ℕ) (hE : 0 < E) (hlE : l < E) :
    (continuumPeriod E l q).det = 1 := by
  rw [continuumPeriod, Matrix.det_mul, continuumConstant_det E l 1 hlE,
    continuumConstant_det E 0 _ hE, one_mul]

theorem continuumPeriod_normalized_det (E l : ℝ) (q : ℕ) (hE : 0 < E) (hlE : l < E) :
    (continuumConjugate E (continuumPeriod E l q)).det = 1 := by
  have hcancel := congrArg Matrix.det
    (Matrix.mul_nonsing_inv _ (continuumBasis_isUnit_det E hE))
  simp only [Matrix.det_mul, Matrix.det_one] at hcancel
  rw [continuumConjugate, Matrix.det_mul, Matrix.det_mul, continuumPeriod_det E l q hE hlE]
  nlinarith

/-- Equation `eq:rotation-error` in the continuum, with a genuine ODE period
and an explicit quantified compact energy interval. -/
theorem continuumPeriod_uniform_rotation_error (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E ∈ Icc a b, ∀ l ∈ Icc (0 : ℝ) (a / 2), ∀ q : ℕ,
      ‖continuumConjugate E (continuumPeriod E l q) - rotation (Real.sqrt E * (q : ℝ))‖ ≤ C * l := by
  obtain ⟨C, hC, hbound⟩ := continuumBarrierFactor_uniform_error a b ha
  refine ⟨C, hC, ?_⟩
  intro E hE l hl q
  have hEpos : 0 < E := ha.trans_le hE.1
  have hlE : l < E := by linarith [hl.2, hE.1]
  rw [continuumPeriod_normalized E l q hEpos hlE]
  have hsub : continuumBarrierFactor E l 1 * rotation (Real.sqrt E * (q : ℝ)) -
      rotation (Real.sqrt E * (q : ℝ)) =
      (continuumBarrierFactor E l 1 - 1) * rotation (Real.sqrt E * (q : ℝ)) := by
    rw [sub_mul, one_mul]
  rw [hsub, norm_mul_rotation]
  exact hbound E hE l hl 1 ⟨by norm_num, le_rfl⟩

theorem normalizedContinuumConstant_norm_le (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E ∈ Icc a b, ∀ l ∈ Icc (0 : ℝ) (a / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖normalizedContinuumConstant E l t‖ ≤ 1 + C * l := by
  obtain ⟨C, hC, hbound⟩ := continuumBarrierFactor_uniform_error a b ha
  refine ⟨C, hC, ?_⟩
  intro E hE l hl t ht
  have hrecover : normalizedContinuumConstant E l t =
      continuumBarrierFactor E l t * rotation (Real.sqrt E * t) := by
    rw [continuumBarrierFactor, mul_assoc, rotation_add]
    have hzero : -Real.sqrt E * t + Real.sqrt E * t = 0 := by ring
    rw [hzero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, normalizedContinuumConstant]
  rw [hrecover, norm_mul_rotation]
  have hadd : continuumBarrierFactor E l t = (continuumBarrierFactor E l t - 1) + 1 := by abel
  calc
    _ = ‖(continuumBarrierFactor E l t - 1) + (1 : Mat2)‖ := congrArg norm hadd
    _ ≤ ‖continuumBarrierFactor E l t - 1‖ + 1 := by
      simpa only [norm_one] using norm_add_le (continuumBarrierFactor E l t - 1) (1 : Mat2)
    _ ≤ _ := by linarith [hbound E hE l hl t ht]

end ACInstability.Background
