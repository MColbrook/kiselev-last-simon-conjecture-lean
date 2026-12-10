module

public import ACInstability.Background.DiscreteBlocks
public import ACInstability.Background.ContinuumCell
public import ACInstability.Transfers.ContinuumPiecewise

/-! Literal one-barrier periods in the actual continuum floor potential.
The integer endpoint products below are linked to the genuine piecewise ODE
fundamental matrix. Products always propagate columns to the right. -/

public noncomputable section

open scoped Matrix Matrix.Norms.L2Operator
open Set
open ACInstability.Transfer
open ACInstability.ContinuumTransfer

namespace ACInstability.Background

@[expose] def continuumEndpointFrom (v : ℕ → ℝ) (E : ℝ) (a : ℕ) : ℕ → Mat2
  | 0 => 1
  | n+1 => constantTransfer (v (a+n)) E 1 * continuumEndpointFrom v E a n

theorem continuumEndpointFrom_concat (v : ℕ → ℝ) (E : ℝ) (a n m : ℕ) :
    continuumEndpointFrom v E a (n+m) =
      continuumEndpointFrom v E (a+n) m * continuumEndpointFrom v E a n := by
  induction m with
  | zero => simp [continuumEndpointFrom]
  | succ m ih =>
    change constantTransfer (v (a+(n+m))) E 1 * continuumEndpointFrom v E a (n+m) =
      (constantTransfer (v ((a+n)+m)) E 1 * continuumEndpointFrom v E (a+n) m) *
        continuumEndpointFrom v E a n
    rw [Nat.add_assoc, mul_assoc, ih]

theorem endpointTransfer_eq_from (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    endpointTransfer v E n = continuumEndpointFrom v E 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [endpointTransfer_succ, continuumEndpointFrom, Nat.zero_add, ih]

theorem endpointTransfer_concat (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    endpointTransfer v E (a+n) = continuumEndpointFrom v E a n * endpointTransfer v E a := by
  simpa only [endpointTransfer_eq_from, Nat.zero_add] using continuumEndpointFrom_concat v E 0 a n

theorem continuumEndpointFrom_free_interval (v : ℕ → ℝ) (E : ℝ) (a n : ℕ)
    (hzero : ∀ i, i < n → v (a+i) = 0) :
    continuumEndpointFrom v E a n = constantTransfer 0 E (n : ℝ) := by
  induction n with
  | zero => simp [continuumEndpointFrom]
  | succ n ih =>
    rw [continuumEndpointFrom, hzero n (by omega), ih (fun i hi => hzero i (by omega)),
      ← constantTransfer_add]
    congr 1
    push_cast
    ring

theorem continuumEndpointFrom_single_barrier (v : ℕ → ℝ) (E l : ℝ) (a q : ℕ)
    (hq : 0 < q) (hshape : ∀ i, i < q → v (a+i) = if i+1=q then l else 0) :
    continuumEndpointFrom v E a q = continuumPeriod E l q := by
  have hlast : v (a+(q-1))=l := by
    rw [hshape (q-1) (by omega)]
    simp [Nat.sub_add_cancel hq]
  have hfree : ∀ i, i<q-1 → v (a+i)=0 := by
    intro i hi
    rw [hshape i (by omega)]
    simp [show i+1≠q by omega]
  conv_lhs => rw [show q=(q-1)+1 by omega]
  rw [continuumEndpointFrom, hlast, continuumEndpointFrom_free_interval v E a (q-1) hfree]
  simp only [continuumPeriod, Nat.cast_sub hq, Nat.cast_one]

theorem background_continuum_one_period (E : ℝ) (t r : ℕ)
    (hr : r < stepCount (t+3)^2) :
    continuumEndpointFrom backgroundSite E (blockStart t+r*period (t+3)) (period (t+3)) =
      continuumPeriod E (barrierHeight (t+3)) (period (t+3)) := by
  exact continuumEndpointFrom_single_barrier _ _ _ _ _ (period_pos _) fun i hi =>
    backgroundSite_period_shape t r i hr hi

theorem background_continuum_complete_periods (E : ℝ) (t r : ℕ)
    (hr : r ≤ stepCount (t+3)^2) :
    continuumEndpointFrom backgroundSite E (blockStart t) (r*period (t+3)) =
      continuumPeriod E (barrierHeight (t+3)) (period (t+3)) ^ r := by
  induction r with
  | zero => simp [continuumEndpointFrom]
  | succ r ih =>
    rw [Nat.succ_mul, continuumEndpointFrom_concat, ih (by omega),
      background_continuum_one_period E t r (by omega), pow_succ']

theorem background_continuum_endpoint_prefix (E : ℝ) (t len : ℕ) (hlen : len ≤ blockLength t) :
    continuumEndpointFrom backgroundSite E (blockStart t) len =
      constantTransfer 0 E ((len % period (t+3) : ℕ) : ℝ) *
        continuumPeriod E (barrierHeight (t+3)) (period (t+3)) ^ (len/period (t+3)) := by
  let q := period (t+3)
  have hq : 0<q := period_pos _
  have hr : len/q ≤ stepCount (t+3)^2 := by
    have h : len/q ≤ blockLength t/q := Nat.div_le_div_right hlen
    rw [blockLength_eq_period_count, Nat.mul_div_cancel _ hq] at h
    exact h
  have hmod : len%q<q := Nat.mod_lt len hq
  have hdecomp : len = (len/q)*q+len%q := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod len q).symm
  have hfree : ∀ i, i<len%q → backgroundSite ((blockStart t+(len/q)*q)+i)=0 := by
    intro i hi
    have hoff : (len/q)*q+i<blockLength t := by omega
    rw [Nat.add_assoc, backgroundSite_at_offset t _ hoff]
    have hmod' : ((len/q)*q+i+1)%period (t+3)=i+1 := by
      change ((len/q)*q+i+1)%q=i+1
      have hiq : i+1<q := by omega
      simp [Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hiq]
    rw [hmod']
    simp
  conv_lhs => rw [hdecomp]
  rw [continuumEndpointFrom_concat,
    continuumEndpointFrom_free_interval backgroundSite E _ (len%q) hfree,
    background_continuum_complete_periods E t (len/q) hr]

/-- A true partial physical unit cell following an integer prefix. -/
@[expose] def continuumBlockPrefix (E : ℝ) (t len : ℕ) (τ : ℝ) : Mat2 :=
  constantTransfer (backgroundSite (blockStart t+len)) E τ *
    continuumEndpointFrom backgroundSite E (blockStart t) len

theorem background_continuum_at_block_position (E : ℝ) (t len : ℕ) (τ : ℝ)
    (hτ : τ ∈ Icc (0:ℝ) 1) :
    ContinuumTransfer.transfer backgroundSite E ((blockStart t+len : ℕ)+τ) =
      continuumBlockPrefix E t len τ * endpointTransfer backgroundSite E (blockStart t) := by
  rw [transfer_one_cell backgroundSite E (blockStart t+len) τ hτ,
    endpointTransfer_concat, continuumBlockPrefix, mul_assoc]

theorem continuumBlockPrefix_normalized (E : ℝ) (t len : ℕ) (τ : ℝ)
    (hE : 0<E) (hlen : len<blockLength t) (hlE : barrierHeight (t+3)<E) :
    continuumConjugate E (continuumBlockPrefix E t len τ) =
      normalizedContinuumConstant E (backgroundSite (blockStart t+len)) τ *
        rotation (Real.sqrt E * ((len%period (t+3) : ℕ):ℝ)) *
          continuumConjugate E (continuumPeriod E (barrierHeight (t+3)) (period (t+3))) ^
            (len/period (t+3)) := by
  have hv : backgroundSite (blockStart t+len)<E := by
    rw [backgroundSite_at_offset t len hlen]
    split_ifs <;> assumption
  rw [continuumBlockPrefix, continuumConjugate_mul E hE,
    continuumConstant_conjugacy E _ τ hE hv,
    background_continuum_endpoint_prefix E t len hlen.le,
    continuumConjugate_mul E hE, continuumFree_conjugacy E _ hE,
    continuumConjugate_pow E hE, ← mul_assoc]

end ACInstability.Background
