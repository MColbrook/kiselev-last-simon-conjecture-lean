module

public import ACInstability.Spectral.ContinuumWeyl
public import ACInstability.Continuum.RepresentativeCell
public import ACInstability.Continuum.CellObservability
public import ACInstability.Continuum.Forms
public import ACInstability.Transfers.ContinuumPiecewise

/-! Canonical values and derivatives of the genuine square-integrable Weyl
solution on the actual unit cells. The observation and finite integral
budgets below concern actual representatives of the L² solution. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped NNReal BigOperators InnerProductSpace LinearPMap

namespace ACInstability.Spectral
open ACInstability.Continuum

def continuumWeylValue (V : BoundedRealPotential) (z : ℂ) (hz : z.im≠0) (x : ℝ) : ℂ :=
  continuousRepresentative (h2ToH1 (weylH2 V z hz)) x

def continuumWeylDerivative (V : BoundedRealPotential) (z : ℂ) (hz : z.im≠0) (x : ℝ) : ℂ :=
  continuousRepresentative (h2FirstDerivative (weylH2 V z hz)) x

theorem continuumWeylValue_zero (V : BoundedRealPotential) (z : ℂ) (hz : z.im≠0) :
    continuumWeylValue V z hz 0=1 := by
  rw [continuumWeylValue,continuousRepresentative_zero]
  exact weylH2_trace V z hz

theorem continuumWeylDerivative_zero (V : BoundedRealPotential) (z : ℂ) (hz : z.im≠0) :
    continuumWeylDerivative V z hz 0=weylM V z := by
  rw [continuumWeylDerivative,continuousRepresentative_zero]
  exact (weylM_apply V z hz).symm

theorem continuumWeyl_cell_ode (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ x : ℝ, 0<x → V x=v (Nat.floor x))
    (z : ℂ) (hz : z.im≠0) (n : ℕ) :
    ContinuousOn (fun s : ℝ => continuumWeylValue V z hz ((n:ℝ)+s)) (Icc (0:ℝ) 1) ∧
    ContinuousOn (fun s : ℝ => continuumWeylDerivative V z hz ((n:ℝ)+s)) (Icc (0:ℝ) 1) ∧
    ∀ s∈Ioo (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => continuumWeylValue V z hz ((n:ℝ)+t))
        (continuumWeylDerivative V z hz ((n:ℝ)+s)) s ∧
      HasDerivAt (fun t : ℝ => continuumWeylDerivative V z hz ((n:ℝ)+t))
        (((v n:ℂ)-z)*continuumWeylValue V z hz ((n:ℝ)+s)) s := by
  let u := weylH2 V z hz
  let f : sobolevH1 := z • h2ToH1 u
  let a : ℝ≥0 := ⟨(n:ℝ),Nat.cast_nonneg n⟩
  let b : ℝ≥0 := ⟨(n:ℝ)+1,by positivity⟩
  have hpotential : ∀ x∈Ioo (a:ℝ) b, V x=v n := by
    intro x hx
    have hpos : 0<x := (Nat.cast_nonneg n).trans_lt hx.1
    rw [hV x hpos,Nat.floor_eq_on_Ico n x ⟨hx.1.le,hx.2⟩]
  have heq : maximalExpression V u=(f:HalfLineL2) := weylH2_homogeneous V z hz
  refine ⟨?_,?_,?_⟩
  · exact ((continuousRepresentative (h2ToH1 u)).continuous.comp
      (continuous_const.add continuous_id)).continuousOn
  · exact ((continuousRepresentative (h2FirstDerivative u)).continuous.comp
      (continuous_const.add continuous_id)).continuousOn
  · intro s hs
    have hx : (n:ℝ)+s∈Ioo (a:ℝ) b := by
      constructor
      · change (n:ℝ)<(n:ℝ)+s
        linarith [hs.1]
      · change (n:ℝ)+s<(n:ℝ)+1
        linarith [hs.2]
    obtain ⟨hF,hG⟩ := maximalExpression_cell_hasDerivAt V u f a b (v n) hpotential heq _ hx
    have harg : HasDerivAt (fun t : ℝ => (n:ℝ)+t) 1 s := (hasDerivAt_id s).const_add (n:ℝ)
    have hF' := hF.scomp s harg
    have hG' := hG.scomp s harg
    refine ⟨?_,?_⟩
    · simpa only [continuumWeylValue,continuumWeylDerivative,u,Function.comp_def,one_smul] using hF'
    · have hcoeff : (v n:ℂ)*continuousRepresentative (h2ToH1 u) ((n:ℝ)+s)-
          continuousRepresentative f ((n:ℝ)+s)=
        ((v n:ℂ)-z)*continuousRepresentative (h2ToH1 u) ((n:ℝ)+s) := by
        dsimp only [f]
        rw [continuousRepresentative_smul]
        change (v n:ℂ)*continuousRepresentative (h2ToH1 u) ((n:ℝ)+s)-
          z*continuousRepresentative (h2ToH1 u) ((n:ℝ)+s)=_
        ring
      simpa only [continuumWeylValue,continuumWeylDerivative,u,Function.comp_def,one_smul,hcoeff] using hG'

def complexScalarOperator (c : ℂ) : ℂ→L[ℝ]ℂ :=
  (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

@[simp] theorem complexScalarOperator_apply (c w : ℂ) : complexScalarOperator c w=c*w := rfl

theorem complexScalarOperator_norm_le (c : ℂ) : ‖complexScalarOperator c‖≤‖c‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
  intro w
  rw [complexScalarOperator_apply,norm_mul]

theorem continuumWeyl_cell_observation (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ x : ℝ, 0<x → V x=v (Nat.floor x))
    (z : ℂ) (hz : z.im≠0) (M : ℝ) (hv : ∀ n : ℕ, |v n|≤M) (n : ℕ) :
    ‖continuumWeylValue V z hz n‖^2+‖continuumWeylDerivative V z hz n‖^2≤
      512*(1+M+‖z‖)^2*
        (∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2) := by
  obtain ⟨hFc,hGc,hode⟩ := continuumWeyl_cell_ode V v hV z hz n
  let A := complexScalarOperator ((v n:ℂ)-z)
  have hA : ‖A‖≤M+‖z‖ := by
    calc
      _ ≤ ‖(v n:ℂ)-z‖ := complexScalarOperator_norm_le _
      _ ≤ ‖(v n:ℂ)‖+‖z‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [Complex.norm_real,Real.norm_eq_abs]
        linarith [hv n]
  have h := unit_cell_observability_on_cell A
    (fun s : ℝ => continuumWeylValue V z hz ((n:ℝ)+s))
    (fun s : ℝ => continuumWeylDerivative V z hz ((n:ℝ)+s)) hFc hGc
    (fun s hs => (hode s hs).1) (fun s hs => (hode s hs).2)
  simp only [add_zero] at h
  have hi : 0≤∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hp : (1+‖A‖)^2≤(1+M+‖z‖)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hp hi])

theorem continuousRepresentative_cell_integral_sum_le (u : sobolevH1) (N : ℕ) :
    (∑ n∈Finset.range N, ∫ s in (0:ℝ)..1,
      ‖continuousRepresentative u ((n:ℝ)+s)‖^2)≤‖(u:HalfLineL2)‖^2 := by
  let f : ℝ→ℝ := fun x => ‖continuousRepresentative u x‖^2
  have hc : Continuous f := (continuousRepresentative u).continuous.norm.pow 2
  have hmem : MemLp (continuousRepresentative u : ℝ→ℂ) 2 halfLineMeasure :=
    (memLp_congr_ae (continuousRepresentative_ae u)).mpr (Lp.memLp (u:HalfLineL2))
  have hi : Integrable f halfLineMeasure := hmem.norm.integrable_sq
  have htotal : (∫ x, f x ∂halfLineMeasure)=‖(u:HalfLineL2)‖^2 := by
    rw [halfLineL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [continuousRepresentative_ae u] with x hx
    rw [show f x=‖continuousRepresentative u x‖^2 from rfl,hx]
  have hsum : (∑ n∈Finset.range N, ∫ s in (0:ℝ)..1, f ((n:ℝ)+s))=
      ∫ x in (0:ℝ)..(N:ℝ), f x := by
    calc
      _ = ∑ n∈Finset.range N, ∫ x in (n:ℝ)..((n+1:ℕ):ℝ), f x := by
        apply Finset.sum_congr rfl
        intro n hn
        simpa only [Nat.cast_add,Nat.cast_one,add_zero,add_comm] using
          (intervalIntegral.integral_comp_add_left (f := f) (a := (0:ℝ)) (b := 1) (n:ℝ))
      _ = _ := by
        simpa only [Nat.cast_zero] using
          (intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n:ℝ))
            (n := N) (fun k _ => hc.intervalIntegrable _ _))
  rw [hsum,intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  have hμ : volume.restrict (Ioc (0:ℝ) (N:ℝ))≤halfLineMeasure :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  exact (integral_mono_measure hμ (Filter.Eventually.of_forall (fun x => sq_nonneg _)) hi).trans_eq htotal

theorem continuumWeyl_prefix_state_bound (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ x : ℝ, 0<x → V x=v (Nat.floor x))
    (z : ℂ) (hz : z.im≠0) (M : ℝ) (hv : ∀ n : ℕ, |v n|≤M) (N : ℕ) :
    (∑ n∈Finset.range N, (‖continuumWeylValue V z hz n‖^2+
      ‖continuumWeylDerivative V z hz n‖^2))≤512*(1+M+‖z‖)^2*‖weylSolution V z‖^2 := by
  calc
    _ ≤ ∑ n∈Finset.range N, 512*(1+M+‖z‖)^2*
        (∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2) :=
      Finset.sum_le_sum fun n _ => continuumWeyl_cell_observation V v hV z hz M hv n
    _ = 512*(1+M+‖z‖)^2*(∑ n∈Finset.range N,
        ∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (continuousRepresentative_cell_integral_sum_le (h2ToH1 (weylH2 V z hz)) N) (by positivity)

end ACInstability.Spectral
