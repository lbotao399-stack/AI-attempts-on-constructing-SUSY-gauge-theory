import XuGap.BareCharacteristic
import XuGap.UnitSource

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The two original auxiliary integrals are inverse exterior products
-/

variable {n : ℕ} [NeZero n]

theorem plus_product (e : Even n) :
    times (contact n) unitSource = (gaussian charge).comp tilt := by
  have h := normalized_source (K := charge) (plus_auxiliary e) auxiliary_shear
  rw [← h,times_mul,auxiliary_cancel,times_one]

theorem minus_product (e : Even n) :
    times (auxiliary n) unitSource = (gaussian (-charge)).comp tilt := by
  have t : Shear (contact n) (fun f => -(f ᵥ* -charge)) := by
    simp only [Matrix.vecMul_neg,neg_neg]
    exact contact_shear
  have g : Auxiliary (- -charge) (gaussian (-charge (n := n))) := by
    rw [neg_neg]
    exact minus_auxiliary e
  have h := normalized_source g t
  rw [← h,times_mul,contact_cancel,times_one]

theorem plus_inverse (e : Even n) :
    times (auxiliary n) ((gaussian charge).comp tilt) = unitSource :=
  normalized_source (plus_auxiliary e) auxiliary_shear

theorem minus_inverse (e : Even n) :
    times (contact n) ((gaussian (-charge)).comp tilt) = unitSource := by
  rw [← minus_product e,times_mul,auxiliary_cancel,times_one]

#print axioms XuGap.OriginalMeasure.Occupied.plus_product
#print axioms XuGap.OriginalMeasure.Occupied.minus_product
#print axioms XuGap.OriginalMeasure.Occupied.plus_inverse
#print axioms XuGap.OriginalMeasure.Occupied.minus_inverse

end XuGap.OriginalMeasure.Occupied
