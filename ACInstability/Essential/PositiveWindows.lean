module
public import ACInstability.Essential.CayleyPackets
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped LinearPMap
namespace ACInstability.Essential

def windowRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def positiveWindow (E : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (E+windowRadius (n+1)) (E+windowRadius n)

theorem windowRadius_pos (n : ℕ) : 0<windowRadius n := by unfold windowRadius; positivity

theorem windowRadius_antitone : Antitone windowRadius := by
  intro m n hmn
  have hr : (m:ℝ)≤n := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem windowRadius_succ_lt (n : ℕ) : windowRadius (n+1)<windowRadius n := by
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

theorem windowRadius_le_one (n : ℕ) : windowRadius n≤1 := by
  simpa [windowRadius] using windowRadius_antitone (Nat.zero_le n)

theorem positiveWindow_disjoint (E : ℝ) :
    Pairwise (fun m n => Disjoint (positiveWindow E m) (positiveWindow E n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro t hm hn
  change E+windowRadius (m+1)<t ∧ t<E+windowRadius m at hm
  change E+windowRadius (n+1)<t ∧ t<E+windowRadius n at hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hh := windowRadius_antitone (Nat.succ_le_iff.mpr hlt)
    linarith [hm.1,hn.2]
  · have hh := windowRadius_antitone (Nat.succ_le_iff.mpr hgt)
    linarith [hn.1,hm.2]

end ACInstability.Essential

namespace ACInstability.Continuum.CayleyRealization
open ACInstability.Essential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H→ₗ.[ℂ]H} (C : CayleyRealization A)

theorem mem_essSpectrum_of_positive_interval_mass (hA : IsSelfAdjoint A)
    (u : H) (hmass : ∀ a b : ℝ,0<a → a<b → C.realPVM.diag u (Ioo a b)≠0)
    (E : ℝ) (hE : 0≤E) : E∈Essential.essSpectrum hA := by
  apply C.mem_essSpectrum_of_disjoint_windows hA E (E+2) (by linarith)
    (positiveWindow E) (fun _ => measurableSet_Ioo) _ (positiveWindow_disjoint E) u _
    windowRadius (fun n => (windowRadius_pos n).le) _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · intro n t ht
    change E+windowRadius (n+1)<t ∧ t<E+windowRadius n at ht
    have hp := windowRadius_pos (n+1)
    have hu := windowRadius_le_one n
    constructor <;> linarith
  · intro n
    apply hmass
    · linarith [windowRadius_pos (n+1)]
    · linarith [windowRadius_succ_lt n]
  · intro n t ht
    change E+windowRadius (n+1)<t ∧ t<E+windowRadius n at ht
    rw [abs_of_nonneg (by linarith [windowRadius_pos (n+1)] : 0≤t-E)]
    linarith [ht.2]
end ACInstability.Continuum.CayleyRealization
