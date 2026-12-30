import Step08ActualOverlapReflection
import Mathlib.LinearAlgebra.Matrix.Permutation
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

def reflectPermutationMatrix (cut : Lattice N) (μ : Fin 4) : FieldOp N :=
  (reflectComponentPerm cut μ).permMatrix ℂ

theorem reflectComponentPerm_inv (cut : Lattice N) (μ : Fin 4) :
    (reflectComponentPerm cut μ)⁻¹=reflectComponentPerm cut μ := by
  apply Equiv.ext; intro p
  rfl

theorem reflectPermutationMatrix_transpose (cut : Lattice N) (μ : Fin 4) :
    (reflectPermutationMatrix cut μ)ᵀ=reflectPermutationMatrix cut μ := by
  unfold reflectPermutationMatrix
  rw [transpose_permMatrix,reflectComponentPerm_inv]

theorem reflectPermutationMatrix_conj (cut : Lattice N) (μ : Fin 4) (A : FieldOp N) :
    reflectPermutationMatrix cut μ*A*reflectPermutationMatrix cut μ=reflectSitePull cut μ A := by
  unfold reflectPermutationMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext p q
  rfl

theorem reflectPermutationMatrix_square (cut : Lattice N) (μ : Fin 4) :
    reflectPermutationMatrix cut μ*reflectPermutationMatrix cut μ=1 := by
  have h := reflectPermutationMatrix_conj cut μ (1 : FieldOp N)
  rw [mul_one,map_one] at h
  exact h

theorem reflectPermutationMatrix_charge (cut : Lattice N) (μ : Fin 4) :
    (reflectPermutationMatrix cut μ)ᵀ*onSpin chargeConj*reflectPermutationMatrix cut μ=onSpin chargeConj := by
  rw [reflectPermutationMatrix_transpose,reflectPermutationMatrix_conj,reflectSitePull_spin]

theorem reflectPermutationMatrix_det (cut : Lattice N) (μ : Fin 4) :
    det (reflectPermutationMatrix cut μ)=1 := by
  have hp := pfaffian_congr (pairs N) (onSpin chargeConj) (reflectPermutationMatrix cut μ)
  rw [reflectPermutationMatrix_charge] at hp
  have hz : (det (reflectPermutationMatrix cut μ)-1)*pfaffian (pairs N) (onSpin chargeConj)=0 := by
    linear_combination -hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right charge_ne)

/-- The inverse frame on the actual field components; the chosen linear
reflection acts by its inverse on the operator and by congruence on sources. -/
def reflectionSourceFrame (cut : Lattice N) (μ : Fin 4) : FieldOp N :=
    reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ)

theorem reflectionSourceFrame_det (cut : Lattice N) (μ : Fin 4) :
    det (reflectionSourceFrame cut μ)=1 := by
  unfold reflectionSourceFrame
  have hs : det (onSpin (N:=N) (reflectionSpin μ))=1 := (actual_spin_reflection_orientation N μ).2.2
  rw [det_mul,reflectPermutationMatrix_det,hs,mul_one]

theorem reflectionSourceFrame_charge (cut : Lattice N) (μ : Fin 4) :
    (reflectionSourceFrame cut μ)ᵀ*onSpin chargeConj*reflectionSourceFrame cut μ=onSpin chargeConj := by
  unfold reflectionSourceFrame
  have hs : (onSpin (N:=N) (reflectionSpin μ))ᵀ*onSpin chargeConj*onSpin (reflectionSpin μ)=
      onSpin chargeConj := (actual_spin_reflection_orientation N μ).2.1
  rw [transpose_mul]
  calc
    _ = (onSpin (reflectionSpin μ))ᵀ*
        ((reflectPermutationMatrix cut μ)ᵀ*onSpin chargeConj*reflectPermutationMatrix cut μ)*
        onSpin (reflectionSpin μ) := by noncomm_ring
    _ = _ := by rw [reflectPermutationMatrix_charge,hs]

theorem reflection_charge_operator_congr (cut : Lattice N) (μ : Fin 4) (A : FieldOp N) :
    onSpin chargeConj*actualLinearReflection cut μ A =
      (reflectionSourceFrame cut μ)ᵀ*(onSpin chargeConj*A)*reflectionSourceFrame cut μ := by
  let S := onSpin (N:=N) (reflectionSpin μ)
  let P := reflectPermutationMatrix cut μ
  let C : FieldOp N := onSpin chargeConj
  have hS2 : S*S=1 := (actual_spin_reflection_orientation N μ).1
  have hSC : Sᵀ*C*S=C := (actual_spin_reflection_orientation N μ).2.1
  have hP2 : P*P=1 := reflectPermutationMatrix_square cut μ
  have hPC : Pᵀ*C*P=C := reflectPermutationMatrix_charge cut μ
  have hCS : C*S=Sᵀ*C := by
    calc
      _ = (Sᵀ*C*S)*S := by rw [hSC]
      _ = _ := by rw [mul_assoc,hS2,mul_one]
  have hCP : C*P=Pᵀ*C := by
    calc
      _ = (Pᵀ*C*P)*P := by rw [hPC]
      _ = _ := by rw [mul_assoc,hP2,mul_one]
  rw [actualLinearReflection_apply,← reflectPermutationMatrix_conj]
  change C*(S*(P*A*P)*S)=(P*S)ᵀ*(C*A)*(P*S)
  rw [transpose_mul]
  calc
    _ = (C*S)*P*A*P*S := by noncomm_ring
    _ = (Sᵀ*C)*P*A*P*S := by rw [hCS]
    _ = Sᵀ*(C*P)*A*P*S := by noncomm_ring
    _ = Sᵀ*(Pᵀ*C)*A*P*S := by rw [hCP]
    _ = _ := by noncomm_ring

/-- Same actual normalized finite Pfaffian, on the same held gauge field
reflection, with the full transformed matrix source. -/
theorem actual_reflection_gluinoIntegral (cut : Lattice N) (μ : Fin 4)
    (U : GaugeField N) (hU : Regular U) (m : ℝ) (J : FieldOp N) :
    gluinoIntegral cut (reflectGauge cut μ U) m
      ((reflectionSourceFrame cut μ)ᵀ*J*reflectionSourceFrame cut μ) =
      gluinoIntegral cut U m J := by
  have hM : actualLinearReflection cut μ (massive cut U m)=massive cut (reflectGauge cut μ U) m := by
    unfold massive
    rw [map_add,map_smul,map_one,map_smul,actualOverlap_reflection cut μ U hU]
  unfold gluinoIntegral
  rw [← hM,reflection_charge_operator_congr]
  have e : (reflectionSourceFrame cut μ)ᵀ*(onSpin chargeConj*massive cut U m)*reflectionSourceFrame cut μ +
      (reflectionSourceFrame cut μ)ᵀ*J*reflectionSourceFrame cut μ =
      (reflectionSourceFrame cut μ)ᵀ*(onSpin chargeConj*massive cut U m+J)*reflectionSourceFrame cut μ := by
    noncomm_ring
  rw [e,pfaffian_congr,reflectionSourceFrame_det,one_mul]

#print axioms reflectPermutationMatrix_charge
#print axioms reflectPermutationMatrix_det
#print axioms reflectionSourceFrame_det
#print axioms reflectionSourceFrame_charge
#print axioms reflection_charge_operator_congr
#print axioms actual_reflection_gluinoIntegral
end
end Paper
