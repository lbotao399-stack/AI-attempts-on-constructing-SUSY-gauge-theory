import LocalBounds.EuclideanPeriod
import LocalBounds.AngularConstraints
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-! Compact angular covariance on the original tensor coefficients.
Spinors acquire a central sign after one turn. Tensor test forms
carry an ordinary circle action, so the sign on their even primitive
is derived from the same compact equation. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {d : B →ₗ[ℂ] E} {w : E} {F : B →ₗ[ℂ] V}

variable {n : ℕ} {X : B →ₗ[ℂ] (Fin n → V)}

def Compose.circularTensor (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (d : B →ₗ[ℂ] E) (w : E) (X : B →ₗ[ℂ] (Fin n → V)) : Prop :=
  ∃ (L : Circle →* (B ≃ₗᵢ[ℂ] B)) (R : Circle →* (E ≃ₗᵢ[ℂ] E)),
    (∀ r b, d (L r b) = R r (d b)) ∧ (∀ r, R r w = w) ∧
    ∀ t : ℝ, ∀ b k, complexLab poly hz (imagAngle t) (X b k) =
      Complex.exp (imagAngle t * 2) • X (L (Circle.exp t) b) k

theorem Compose.angle_two :
    Complex.exp (imagAngle (2*Real.pi) * 2) = 1 := by
  have e : imagAngle (2*Real.pi) = 2 * Real.pi * Complex.I := by
    rw [imagAngle,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm]
  rw [e,mul_two,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]

omit [FiniteDimensional ℂ B] in
theorem Compose.circular_center {poly : tensorOrbits A} {hz : direction z 0 = 1}
    (a : circularTensor poly hz d w X) (b : B) (k : Fin n) :
    A spinCenter (X b k) = X b k := by
  obtain ⟨L,R,_,_,e⟩ := a
  rw [← complex_lab_center poly hz,e,angle_two,one_smul,Circle.exp_two_pi,map_one]
  rfl

theorem Compose.unitary_adjoint (L : B ≃ₗᵢ[ℂ] B) (b : B) :
    LinearMap.adjoint L.toLinearEquiv.toLinearMap b = L.symm b := by
  apply ext_inner_right ℂ
  intro x
  rw [LinearMap.adjoint_inner_left]
  exact (congrArg (fun y => ⟪y,L x⟫_ℂ) (L.apply_symm_apply b)).symm.trans
    (L.inner_map_map (L.symm b) x)

def Compose.twistedForms (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (X : B →ₗ[ℂ] (Fin n → V)) (u : ℂ) : B →ₗ[ℂ] (Fin n → V) :=
  LinearMap.pi fun k => Complex.exp (u*(-2)) •
    ((complexLab poly hz u).comp ((LinearMap.proj k).comp X))

omit [FiniteDimensional ℂ B] in
theorem Compose.twisted_value (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (X : B →ₗ[ℂ] (Fin n → V)) (u : ℂ) (b : B) (k : Fin n) :
    twistedForms poly hz X u b k = Complex.exp (u*(-2)) • complexLab poly hz u (X b k) :=
  rfl

theorem Compose.twisted_entire (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (X : B →ₗ[ℂ] (Fin n → V)) : entireFields (twistedForms poly hz X) :=
  entire_operator _ fun b => entire_tuple _ fun k =>
    entire_mul (entire_exponent (-2)) (complex_lab_entire poly hz (X b k))

#print axioms XuGap.Compose.angle_two
#print axioms XuGap.Compose.circular_center
#print axioms XuGap.Compose.unitary_adjoint
#print axioms XuGap.Compose.twisted_value
#print axioms XuGap.Compose.twisted_entire
end XuGap
