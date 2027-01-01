import ThermalWords.Transport

/-! Right commutators of a linear fermion with a quadratic, with the sign fixed before any vacuum reading. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}

def bracket (X : A) : A →ₗ[ℂ] A where
  toFun T := X * T - T * X
  map_add' T S := by rw [mul_add,add_mul,add_sub_add_comm]
  map_smul' c T := by simp [smul_mul_assoc,mul_smul_comm,smul_sub]

theorem bracket_two (X Y Z : A) :
    bracket X (Y*Z) = ac X Y * Z - Y * ac X Z := by
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk,ac]
  noncomm_ring

theorem remove_two (h : Filled F occupation) (i j k : Slot n) :
    bracket (F.removal i) (F.creation j * F.removal k) =
      if i = j then F.removal k else 0 := by
  have d := ac_letter h (false,i) (true,j)
  have e := ac_letter h (false,i) (false,k)
  rw [bracket_two]
  simpa [letter,contraction,ite_smul,ite_mul] using
    congrArg₂ (fun X Y => X * F.removal k - F.creation j * Y) d e

theorem create_two (h : Filled F occupation) (i j k : Slot n) :
    bracket (F.creation i) (F.creation j * F.removal k) =
      -(if i = k then F.creation j else 0) := by
  have d := ac_letter h (true,i) (true,j)
  have e := ac_letter h (true,i) (false,k)
  rw [bracket_two]
  simpa [letter,contraction,ite_smul,mul_ite] using
    congrArg₂ (fun X Y => X * F.removal k - F.creation j * Y) d e

theorem remove_quantize (h : Filled F occupation) (H : Op n) (i : Slot n) :
    bracket (F.removal i) (quantize F H) = rows H F.removal i := by
  simp [quantize,map_sum,remove_two F h,ite_smul,rows]

theorem create_quantize (h : Filled F occupation) (H : Op n) (i : Slot n) :
    bracket (F.creation i) (quantize F H) = -rows Hᵀ F.creation i := by
  simp [quantize,map_sum,create_two F h,ite_smul,rows,Finset.sum_neg_distrib]

#print axioms ThermalWords.bracket
#print axioms ThermalWords.bracket_two
#print axioms ThermalWords.remove_two
#print axioms ThermalWords.create_two
#print axioms ThermalWords.remove_quantize
#print axioms ThermalWords.create_quantize

end ThermalWords
end
