import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
open Matrix Complex
open scoped Matrix

noncomputable section
namespace ActualMagneticHardTwoLite

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

-- Exact lexical matrices i * Paper.pauli 0 and i * Paper.pauli 1.
def Ω₁ : M := !![0,I; I,0]
def Ω₂ : M := !![0,1; -1,0]

theorem omegaOneInv : (-Ω₁)*Ω₁=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ω₁,Matrix.mul_apply,Fin.sum_univ_two,I_mul_I]

theorem omegaTwoInv : (-Ω₂)*Ω₂=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ω₂,Matrix.mul_apply,Fin.sum_univ_two]

theorem exactInverseSeamCross : (-Ω₁)*Ω₂=-(Ω₂*(-Ω₁)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ω₁,Ω₂,Matrix.mul_apply,Fin.sum_univ_two]

/-- Literal one-plane doubly-seam-crossing SU2 plaquette word:
the two inverse/forward twists are interchanged once, not projected
to adjoint before applying the fundamental trace. -/
theorem actualMagneticCorner (u1 u2 u3inv u4inv : M) :
    u1*Ω₁*u2*(-Ω₁)*Ω₂*u3inv*(-Ω₂)*u4inv =
      -(u1*Ω₁*u2*Ω₂*(-Ω₁)*u3inv*(-Ω₂)*u4inv) := by
  calc
    _ = (u1*Ω₁*u2)*((-Ω₁)*Ω₂)*(u3inv*(-Ω₂)*u4inv) := by
      noncomm_ring
    _ = (u1*Ω₁*u2)*(-(Ω₂*(-Ω₁)))*(u3inv*(-Ω₂)*u4inv) := by
      rw [exactInverseSeamCross]
    _ = _ := by noncomm_ring

/-- Literal hard path with one seam on the odd-start first link.
u₂ is in the fundamental stored chart; its lifted value is Ω u₂ Ωi.
The MID periodic representative equals product of periodic fine links. -/
theorem actualMagneticHardCross (u1 u2 Ω Ωi : M) (h : Ωi*Ω=1) :
    (u1*Ω*u2*Ωi)*Ω=(u1*Ω)*u2 := by
  calc
    _ = (u1*Ω*u2)*(Ωi*Ω) := by noncomm_ring
    _ = _ := by rw [h,mul_one]

/-- The literal lifted input differential in stored link coordinates. -/
theorem actualMagneticHardCrossTangent (u1 u2 Ω Ωi a1 a2 : M)
    (h : Ωi*Ω=1) :
    (a1*u1*Ω*u2*Ωi+u1*Ω*a2*u2*Ωi)*Ω=
      a1*(u1*Ω*u2)+(u1*Ω)*a2*u2 := by
  calc
    _ = (a1*u1*Ω*u2+u1*Ω*a2*u2)*(Ωi*Ω) := by noncomm_ring
    _ = _ := by rw [h,mul_one]; noncomm_ring

end ActualMagneticHardTwoLite
#print axioms ActualMagneticHardTwoLite.omegaOneInv
#print axioms ActualMagneticHardTwoLite.omegaTwoInv
#print axioms ActualMagneticHardTwoLite.exactInverseSeamCross
#print axioms ActualMagneticHardTwoLite.actualMagneticCorner
#print axioms ActualMagneticHardTwoLite.actualMagneticHardCross
#print axioms ActualMagneticHardTwoLite.actualMagneticHardCrossTangent

