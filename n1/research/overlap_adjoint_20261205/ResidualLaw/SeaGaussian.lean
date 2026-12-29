import ResidualLaw.SeaProjector
import XuGap.CenteredEquation
import XuGap.CrossedKernel

/-! Physical Gaussian contraction with arbitrary remaining exterior
test. The raw term retains the full unit contact, and the centered
term contains exactly one factor of 1-m. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_covariance (m : ℝ) : Op n := sea_K U m * (-charge)

def sea_raw (m : ℝ) : Op n := (massive U m)⁻¹ * (-charge)

include h hm hm1 in
theorem sea_raw_inverse : sea_raw U m * majoranaMatrix U m = 1 := by
  rw [sea_raw,majoranaMatrix,← mul_assoc,mul_assoc _ (-charge) charge,
    charge_inverse,mul_one,(sea_inverse_pair β U h hm hm1).1]

include h hm hm1 in
theorem sea_contact :
    sea_raw U m = -charge + ((1-m:ℝ):ℂ) • sea_covariance U m := by
  rw [sea_raw,sea_centered_inverse β U h hm hm1,add_mul,one_mul,smul_mul_assoc,sea_covariance]

include h hm hm1 in
theorem sea_raw_read (x : Test (Slot n)) (a : Bra (Slot n)) :
    fieldKet U m (raw x a) = fieldKet U m (remove (x ᵥ* sea_raw U m) a) := by
  have e := field_contract (m:=m) h (x ᵥ* sea_raw U m) a
  rwa [Matrix.vecMul_vecMul,sea_raw_inverse β U h hm hm1,Matrix.vecMul_one] at e

include h hm hm1 in
theorem sea_center_read (x : Test (Slot n)) (a : Bra (Slot n)) :
    fieldKet U m (centered charge x a) =
      ((1-m:ℝ):ℂ) * fieldKet U m (remove (x ᵥ* sea_covariance U m) a) := by
  have aux : x ᵥ* (((1-m:ℝ):ℂ) • sea_covariance U m) =
      ((1-m:ℝ):ℂ) • (x ᵥ* sea_covariance U m) := by
    funext i
    exact dotProduct_smul ((1-m:ℝ):ℂ) x (fun j => sea_covariance U m j i)
  rw [centered_apply,map_add,sea_raw_read β U h hm hm1,sea_contact β U h hm hm1,
    Matrix.vecMul_add,Matrix.vecMul_neg,aux,map_add,map_neg,map_smul,
    LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,map_add,map_neg,
    map_smul,smul_eq_mul]
  ring

include h hm hm1 in
theorem sea_center_pair (x y : Test (Slot n)) :
    fieldKet U m (centered charge x (centered charge y 1)) =
      ((1-m:ℝ):ℂ) * ((x ᵥ* sea_covariance U m) ⬝ᵥ y) * vacuum U m := by
  rw [sea_center_read β U h hm hm1,remove_centered,remove_empty,map_zero,sub_zero,
    map_smul,field_empty,smul_eq_mul,mul_assoc]

include h hm hm1 in
theorem sea_raw_pair (x y : Test (Slot n)) :
    fieldKet U m (raw x (raw y 1)) =
      ((x ᵥ* sea_raw U m) ⬝ᵥ y) * vacuum U m := by
  rw [sea_raw_read β U h hm hm1,remove_raw,remove_empty,map_zero,sub_zero,
    map_smul,field_empty,smul_eq_mul]

#print axioms XuGap.sea_covariance
#print axioms XuGap.sea_raw
#print axioms XuGap.sea_raw_inverse
#print axioms XuGap.sea_contact
#print axioms XuGap.sea_raw_read
#print axioms XuGap.sea_center_read
#print axioms XuGap.sea_center_pair
#print axioms XuGap.sea_raw_pair
end XuGap
