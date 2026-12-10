/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Volterra

/-! One canonical half-line integral solution, obtained from the unique
finite-interval solutions. Restriction compatibility proves that choices of
the finite terminal point and of coefficient bounds do not alter the curve.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology

namespace ACInstability.IntegralODE

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem coefficient_measurable_Icc (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ)))) (R : ℝ) :
    AEStronglyMeasurable A (volume.restrict (Icc (0:ℝ) R)) :=
  hA.mono_measure (Measure.restrict_mono (fun _ hs => hs.1) le_rfl)

theorem coefficient_norm_Icc {M : ℝ} (A : ℝ → H→L[ℝ]H)
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M) (R : ℝ) :
    ∀ᵐ s : ℝ ∂volume.restrict (Icc (0:ℝ) R), ‖A s‖≤M :=
  hAM.filter_mono (ae_mono (Measure.restrict_mono (fun _ hs => hs.1) le_rfl))

def finiteHalfLineSolution {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (R : ℝ) (hR : 0≤R) : C(Icc (0:ℝ) R,H) :=
  solutionOn hR hM A (coefficient_measurable_Icc A hA R) (coefficient_norm_Icc A hAM R) u₀

theorem finiteHalfLineSolution_spec {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (R : ℝ) (hR : 0≤R) (t : Icc (0:ℝ) R) :
    finiteHalfLineSolution hM A hA hAM u₀ R hR t=u₀+∫ s in 0..t.1,
      A s (extendCurve hR (finiteHalfLineSolution hM A hA hAM u₀ R hR) s) :=
  solutionOn_spec hR hM A _ _ u₀ t

theorem finiteHalfLineSolution_restrict {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (R d : ℝ) (hR : 0≤R) (hd : 0≤d) (hdR : d≤R) :
    restrictRight hd hdR (finiteHalfLineSolution hM A hA hAM u₀ R hR)=
      finiteHalfLineSolution hM A hA hAM u₀ d hd :=
  solutionOn_restrictRight hR hd hdR hM hM A _ _ _ _ u₀

/-- The unique half-line solution, extended constantly to negative inputs. -/
def halfLineSolution {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (x : ℝ) : H :=
  if hx : 0≤x then finiteHalfLineSolution hM A hA hAM u₀ x hx ⟨x,hx,le_rfl⟩ else u₀

theorem halfLineSolution_eq_finite {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : x∈Icc (0:ℝ) R) :
    halfLineSolution hM A hA hAM u₀ x=
      extendCurve hR (finiteHalfLineSolution hM A hA hAM u₀ R hR) x := by
  simp only [halfLineSolution,dif_pos hx.1]
  rw [extendCurve_of_mem hR _ hx]
  exact (congrArg (fun f : C(Icc (0:ℝ) x,H) => f ⟨x,hx.1,le_rfl⟩)
    (finiteHalfLineSolution_restrict hM A hA hAM u₀ R x hR hx.1 hx.2)).symm

theorem halfLineSolution_initial {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M) (u₀ : H) :
    halfLineSolution hM A hA hAM u₀ 0=u₀ := by
  rw [halfLineSolution_eq_finite hM A hA hAM u₀ 0 le_rfl 0 ⟨le_rfl,le_rfl⟩,
    extendCurve_of_mem le_rfl _ ⟨le_rfl,le_rfl⟩]
  exact solutionOn_initial le_rfl hM A _ _ u₀

theorem halfLineSolution_integral_eq {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (x : ℝ) (hx : 0≤x) :
    halfLineSolution hM A hA hAM u₀ x=
      u₀+∫ s in 0..x, A s (halfLineSolution hM A hA hAM u₀ s) := by
  rw [halfLineSolution_eq_finite hM A hA hAM u₀ x hx x ⟨hx,le_rfl⟩,
    extendCurve_of_mem hx _ ⟨hx,le_rfl⟩,finiteHalfLineSolution_spec]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx] at hs
  exact congrArg (A s) (halfLineSolution_eq_finite hM A hA hAM u₀ x hx s hs).symm

theorem halfLineSolution_continuousOn {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M) (u₀ : H) :
    ContinuousOn (halfLineSolution hM A hA hAM u₀) (Ici (0:ℝ)) := by
  intro x hx
  have hx0 : 0≤x := hx
  have hR : 0≤x+1 := by linarith
  apply (continuous_extendCurve hR
    (finiteHalfLineSolution hM A hA hAM u₀ (x+1) hR)).continuousWithinAt.congr_of_eventuallyEq_of_mem
    (hx:=hx)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show x<x+1 by linarith))] with t ht htx
  exact halfLineSolution_eq_finite hM A hA hAM u₀ (x+1) hR t ⟨ht,htx.le⟩

theorem halfLineSolution_hasDerivAt_ae {M : ℝ} (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M) (u₀ : H) :
    ∀ᵐ x : ℝ, 0<x → HasDerivAt (halfLineSolution hM A hA hAM u₀)
      (A x (halfLineSolution hM A hA hAM u₀ x)) x := by
  have hd : ∀ n : ℕ, ∀ᵐ x : ℝ, x∈Ioo (0:ℝ) (n+1:ℝ) →
      HasDerivAt (extendCurve (show (0:ℝ)≤n+1 by positivity)
        (finiteHalfLineSolution hM A hA hAM u₀ (n+1) (by positivity)))
        (A x (extendCurve (show (0:ℝ)≤n+1 by positivity)
          (finiteHalfLineSolution hM A hA hAM u₀ (n+1) (by positivity)) x)) x := by
    intro n
    exact solutionOn_hasDerivAt_ae (by positivity) hM A _ _ u₀
  filter_upwards [ae_all_iff.mpr hd] with x hx hxp
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have hxn : x<(n+1:ℝ) := by exact hn.trans (by linarith)
  have heq : halfLineSolution hM A hA hAM u₀ =ᶠ[𝓝 x]
      extendCurve (show (0:ℝ)≤n+1 by positivity)
        (finiteHalfLineSolution hM A hA hAM u₀ (n+1) (by positivity)) := by
    filter_upwards [Ioo_mem_nhds hxp hxn] with t ht
    exact halfLineSolution_eq_finite hM A hA hAM u₀ (n+1) (by positivity) t
      ⟨ht.1.le,ht.2.le⟩
  rw [halfLineSolution_eq_finite hM A hA hAM u₀ (n+1) (by positivity) x
    ⟨hxp.le,hxn.le⟩]
  exact (hx n ⟨hxp,hxn⟩).congr_of_eventuallyEq heq

theorem halfLineSolution_unique {M : ℝ} (hM : 0≤M) (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (F : ℝ → H) (hFc : ContinuousOn F (Ici (0:ℝ)))
    (hF : ∀ x : ℝ, 0≤x → F x=u₀+∫ s in 0..x, A s (F s)) :
    EqOn F (halfLineSolution hM A hA hAM u₀) (Ici (0:ℝ)) :=
  eqOn_of_integral_eq_on_Ici hM A hA hAM u₀ F _ hFc
    (halfLineSolution_continuousOn hM A hA hAM u₀) hF
    (halfLineSolution_integral_eq hM A hA hAM u₀)

section Map
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

theorem halfLineSolution_map {M N : ℝ} (hM : 0≤M) (hN : 0≤N)
    (A : ℝ → H→L[ℝ]H) (B : ℝ → K→L[ℝ]K)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (hB : AEStronglyMeasurable B (volume.restrict (Ici (0:ℝ))))
    (hBN : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖B s‖≤N)
    (L : H→L[ℝ]K) (hL : ∀ s : ℝ, 0≤s → ∀ u : H, L (A s u)=B s (L u))
    (u₀ : H) (x : ℝ) (hx : 0≤x) :
    L (halfLineSolution hM A hA hAM u₀ x)=
      halfLineSolution hN B hB hBN (L u₀) x := by
  rw [halfLineSolution_eq_finite hM A hA hAM u₀ x hx x ⟨hx,le_rfl⟩,
    halfLineSolution_eq_finite hN B hB hBN (L u₀) x hx x ⟨hx,le_rfl⟩,
    extendCurve_of_mem hx _ ⟨hx,le_rfl⟩,extendCurve_of_mem hx _ ⟨hx,le_rfl⟩]
  exact congrArg (fun f : C(Icc (0:ℝ) x,K) => f ⟨x,hx,le_rfl⟩)
    (solutionOn_map hx hM hN A B _ _ _ _ L (fun s hs u => hL s hs.1 u) u₀)

end Map

end ACInstability.IntegralODE
