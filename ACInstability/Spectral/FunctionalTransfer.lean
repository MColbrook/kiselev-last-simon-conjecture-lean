module
public import ACInstability.Transfers.ContinuumPiecewise
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-! Actual constant-cell and piecewise fundamental matrices in a Banach
algebra. Continuous algebra maps preserve these transfers, including the
continuous functional calculus used for spectral-band evaluation vectors. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open NormedSpace
open scoped Matrix Matrix.Norms.Operator
namespace ACInstability.Spectral

abbrev AlgebraMat (A : Type*) := Matrix (Fin 2) (Fin 2) A

section AlgebraTransfer
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
variable [NormedRing B] [Algebra ℚ B] [Algebra ℝ A] [Algebra ℝ B]

local instance algebraMatComplete : CompleteSpace (AlgebraMat A) := by
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => A)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))

@[expose] def algebraGenerator (v e : A) : AlgebraMat A := !![0,1;v-e,0]
@[expose] def algebraConstantTransfer (v e : A) (t : ℝ) : AlgebraMat A :=
  exp (t • algebraGenerator v e)

theorem continuous_mapMatrix (f : A →ₐ[ℝ] B) (hf : Continuous f) :
    Continuous (f.mapMatrix (m:=Fin 2)) := by
  exact continuous_id.matrix_map hf

theorem map_algebraGenerator (f : A →ₐ[ℝ] B) (v e : A) :
    f.mapMatrix (algebraGenerator v e)=algebraGenerator (f v) (f e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AlgHom.mapMatrix_apply,algebraGenerator]

theorem map_algebraConstantTransfer (f : A →ₐ[ℝ] B) (hf : Continuous f) (v e : A) (t : ℝ) :
    f.mapMatrix (algebraConstantTransfer v e t)=algebraConstantTransfer (f v) (f e) t := by
  rw [algebraConstantTransfer,NormedSpace.map_exp f.mapMatrix (continuous_mapMatrix f hf),
    map_smul,map_algebraGenerator]
  rfl

@[expose] def algebraEndpointTransfer (v : ℕ → A) (e : A) : ℕ → AlgebraMat A
  | 0 => 1
  | n+1 => algebraConstantTransfer (v n) e 1*algebraEndpointTransfer v e n

@[expose] def algebraTransfer (v : ℕ → A) (e : A) (x : ℝ) : AlgebraMat A :=
  algebraConstantTransfer (v (Nat.floor x)) e (x-(Nat.floor x:ℝ))*
    algebraEndpointTransfer v e (Nat.floor x)

theorem map_algebraEndpointTransfer (f : A →ₐ[ℝ] B) (hf : Continuous f)
    (v : ℕ → A) (e : A) (n : ℕ) :
    f.mapMatrix (algebraEndpointTransfer v e n)=
      algebraEndpointTransfer (fun k => f (v k)) (f e) n := by
  induction n with
  | zero => simp [algebraEndpointTransfer]
  | succ n ih =>
    simp only [algebraEndpointTransfer,map_mul,map_algebraConstantTransfer f hf,ih]

theorem map_algebraTransfer (f : A →ₐ[ℝ] B) (hf : Continuous f)
    (v : ℕ → A) (e : A) (x : ℝ) :
    f.mapMatrix (algebraTransfer v e x)=algebraTransfer (fun k => f (v k)) (f e) x := by
  rw [algebraTransfer,map_mul,map_algebraConstantTransfer f hf,map_algebraEndpointTransfer f hf]
  rfl
end AlgebraTransfer

theorem algebraConstantTransfer_real (v E t : ℝ) :
    algebraConstantTransfer v E t=ContinuumTransfer.constantTransfer v E t := rfl

theorem algebraEndpointTransfer_real (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    algebraEndpointTransfer v E n=ContinuumTransfer.endpointTransfer v E n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [algebraEndpointTransfer,ContinuumTransfer.endpointTransfer_succ,
      algebraConstantTransfer_real,ih]

theorem algebraTransfer_real (v : ℕ → ℝ) (E x : ℝ) :
    algebraTransfer v E x=ContinuumTransfer.transfer v E x := by
  rw [algebraTransfer,algebraConstantTransfer_real,algebraEndpointTransfer_real]
  rfl

theorem algebraConstantTransfer_complex (v E : ℂ) (t : ℝ) :
    algebraConstantTransfer v E t=ContinuumTransfer.constantTransfer v E t := rfl

theorem algebraEndpointTransfer_complex (v : ℕ → ℂ) (E : ℂ) (n : ℕ) :
    algebraEndpointTransfer v E n=ContinuumTransfer.endpointTransfer v E n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [algebraEndpointTransfer,ContinuumTransfer.endpointTransfer_succ,
      algebraConstantTransfer_complex,ih]

theorem algebraTransfer_complex (v : ℕ → ℂ) (E : ℂ) (x : ℝ) :
    algebraTransfer v E x=ContinuumTransfer.transfer v E x := by
  rw [algebraTransfer,algebraConstantTransfer_complex,algebraEndpointTransfer_complex]
  rfl
end ACInstability.Spectral
