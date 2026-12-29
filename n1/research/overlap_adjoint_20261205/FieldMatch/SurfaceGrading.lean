import FluxFields
import FluxIdentify
import LocalBounds.Affiliated

/-!
# The grading on the original polynomial algebra and its odd derivations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

open Continuum (Tests Fields hookTests)

variable {S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {Λ : Type*} {F : Fields m t Λ}

open Compose (localPoly)
variable {X Y T U P : Ops D}

theorem surface_square (e : Grading s) : e.parityOp * e.parityOp = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun e.square (x:H))

def reflectGrade (e : Grading s) : Ops D →ₐ[ℂ] Ops D where
  toFun X := e.parityOp * X * e.parityOp
  map_one' := by rw [mul_one,surface_square]
  map_zero' := by rw [mul_zero,zero_mul]
  map_add' _ _ := by rw [mul_add,add_mul]
  map_mul' X Y := by
    calc
      _ = e.parityOp * X * (e.parityOp * e.parityOp) * (Y * e.parityOp) := by
        rw [surface_square,mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  commutes' z := by
    rw [← Algebra.commutes z e.parityOp,mul_assoc,surface_square,mul_one]

theorem reflect_twice (e : Grading s) (X : Ops D) : reflectGrade e (reflectGrade e X) = X := by
  change e.parityOp * (e.parityOp * X * e.parityOp) * e.parityOp = _
  rw [← mul_assoc,← mul_assoc,surface_square,one_mul,mul_assoc,surface_square,mul_one]

theorem reflect_adjoint (e : Grading s) (X : Ops D) :
    reflectGrade e X.dagger = (reflectGrade e X).dagger := by
  change _ = (e.parityOp * X * e.parityOp).dagger
  rw [Ops.reverse,Ops.reverse,e.hermitian,← mul_assoc]
  rfl

theorem reflect_letter (F : Fields m t Λ) (i : Λ) (f : t.compact) :
    reflectGrade F.grade (F.generator i f) = Continuum.sign (F.parity i) • F.generator i f := by
  have k : F.grade.parityOp * F.generator i f =
      Continuum.sign (F.parity i) • (F.generator i f * F.grade.parityOp) :=
    Subtype.ext (F.homogeneous i f)
  change F.grade.parityOp * F.generator i f * F.grade.parityOp = _
  rw [k,smul_mul_assoc,mul_assoc,surface_square,mul_one]

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

def surfaceAction (σ : R →ₐ[ℂ] R) (T : R) : Module.End ℂ R :=
  LinearMap.mulLeft ℂ T - (LinearMap.mulRight ℂ T).comp σ.toLinearMap

theorem surface_apply (σ : R →ₐ[ℂ] R) (T X : R) :
    surfaceAction σ T X = T * X - σ X * T := rfl

theorem surface_product (σ : R →ₐ[ℂ] R) (T X Y : R) :
    surfaceAction σ T (X * Y) =
      surfaceAction σ T X * Y + σ X * surfaceAction σ T Y := by
  simp only [surface_apply,map_mul,sub_mul,mul_sub,mul_assoc]
  abel

theorem surface_jacobi {σ : R →ₐ[ℂ] R} (k : ∀ X, σ (σ X) = X)
    {T U : R} (a : σ T = -T) (b : σ U = -U) (X : R) :
    surfaceAction σ T (surfaceAction σ U X) + surfaceAction σ U (surfaceAction σ T X) =
      gradedAction (T * U + U * T) false X := by
  simp only [surface_apply,map_sub,map_mul,k,a,b,gradedAction_even]
  noncomm_ring

end

#print axioms XuGap.EnergyUnits.surface_square
#print axioms XuGap.EnergyUnits.reflect_twice
#print axioms XuGap.EnergyUnits.reflect_adjoint
#print axioms XuGap.EnergyUnits.reflect_letter
#print axioms XuGap.EnergyUnits.surface_apply
#print axioms XuGap.EnergyUnits.surface_product
#print axioms XuGap.EnergyUnits.surface_jacobi

end EnergyUnits
end XuGap
