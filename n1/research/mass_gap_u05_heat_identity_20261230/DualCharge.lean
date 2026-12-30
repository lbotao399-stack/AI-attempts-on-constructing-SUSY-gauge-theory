import PairedWords.WickOrder
import XuGap.ActualU2SpinReality

/-! The duals to the scaled letters use the actual charge and the component killing the bra. -/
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
open XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
variable [NeZero n] {r : ℂ}

theorem orthogonal_charge (i j : Slot n) :
    (∑ a, charge j a * charge i a) = if i = j then 1 else 0 := by
  have t : charge (n := n) * chargeᵀ = 1 := by
    rw [charge_transpose,charge_eq,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,
      Matrix.mul_neg,neg_neg,Matrix.mul_assoc,← Matrix.mul_assoc chir,chir_J_commute,
      Matrix.mul_assoc,actual_chir_sq,mul_one,J_square,neg_neg]
  have h := congrArg (fun m : Op n => m j i) t
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,eq_comm] using h

def mixed (r : ℂ) (i : Slot n) := r • col F false i + r⁻¹ • surplus F i

def dual (r : ℂ) (j : Slot n) := ∑ a, charge j a • r⁻¹ • surplus F a

omit [NeZero n] in
theorem ac_XY (h : Filled F occupation) (i j : Slot n) :
    ac (col F false i) (surplus F j) = charge i j • (1:A) := by
  have e := ac_contact F h i j
  have u := ac_col F h false i j
  unfold ac at *
  rw [surplus,mul_sub,sub_mul]
  rw [sub_add_sub_comm,e,u,sub_zero]
  rfl

theorem ac_YY (h : Filled F occupation) (i j : Slot n) :
    ac (surplus F i) (surplus F j) = 0 := by
  have a := ac_col F h true i j
  have b := ac_col F h false i j
  have c := ac_contact F h i j
  have d := ac_contact F h j i
  have t : charge j i = -charge i j := by
    simpa using congrArg (fun m : Op n => m i j) (charge_transpose (n := n))
  simp only [ac,LatticeDag.Ordered.contact,t,neg_smul] at *
  simp only [surplus,mul_sub,sub_mul]
  linear_combination (norm := abel) a+b-c-d

#print axioms ThermalWords.orthogonal_charge
#print axioms ThermalWords.mixed
#print axioms ThermalWords.dual
#print axioms ThermalWords.ac_XY
#print axioms ThermalWords.ac_YY

end ThermalWords
end
