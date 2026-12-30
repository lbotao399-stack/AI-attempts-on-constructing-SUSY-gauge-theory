import WilsonPatch.ColorBlock

/-!
# Unitary covariance of the original infinite sign series on the whole link space
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


def conjugateColor (g : Sites n) : Op n ≃ₐ[ℂ] Op n where
  toFun A := colorBlock g * A * star (colorBlock g)
  invFun A := star (colorBlock g) * A * colorBlock g
  left_inv A := by
    dsimp only
    rw [←mul_assoc,←mul_assoc,color_left,one_mul,mul_assoc,color_left,mul_one]
  right_inv A := by
    dsimp only
    rw [←mul_assoc,←mul_assoc,color_right,one_mul,mul_assoc,color_right,mul_one]
  map_add' A B := by rw [mul_add,add_mul]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [←mul_assoc (star (colorBlock g)),color_left,one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,mul_one,color_right]

theorem conjugate_star (g : Sites n) (T : Op n) :
    conjugateColor g (star T) = star (conjugateColor g T) := by
  change colorBlock g * star T * star (colorBlock g) =
    star (colorBlock g * T * star (colorBlock g))
  rw [Matrix.star_mul,star_star,Matrix.star_mul,mul_assoc]

theorem conjugate_spin (g : Sites n) (T : SpinM) :
    conjugateColor g (liftSpin T) = liftSpin T := by
  change colorBlock g * liftSpin T * star (colorBlock g) = _
  rw [color_spin,mul_assoc,color_right,mul_one]

theorem conjugate_series (g : Sites n) (f : ℕ → Op n) :
    conjugateColor g (∑' i, f i) = ∑' i, conjugateColor g (f i) :=
  (conjugateColor g).toLinearEquiv.toContinuousLinearEquiv.map_tsum (f:=f)

theorem conjugate_one (g : Sites n) : conjugateColor g 1 = 1 := by
  change colorBlock g * 1 * star (colorBlock g) = 1
  rw [mul_one,color_right]

theorem conjugate_power (g : Sites n) (T : Op n) (k : ℕ) :
    conjugateColor g (T^k) = (conjugateColor g T)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,conjugate_one]
  | succ k ih => rw [pow_succ,pow_succ,map_mul,ih]

theorem conjugate_polarity (g : Sites n) (T : Op n) :
    conjugateColor g (polarity T) = polarity (conjugateColor g T) := by
  have e : conjugateColor g (slack T) = slack (conjugateColor g T) := by
    rw [slack,map_sub,conjugate_one,map_smul,conjugate_power,slack]
  rw [polarity,map_mul,map_smul,conjugate_series,polarity]
  congr 1
  exact tsum_congr fun k => by rw [map_smul,conjugate_power,e]

#print axioms XuGap.MagneticGrid.WilsonPatch.conjugateColor
#print axioms XuGap.MagneticGrid.WilsonPatch.conjugate_star
#print axioms XuGap.MagneticGrid.WilsonPatch.conjugate_spin
#print axioms XuGap.MagneticGrid.WilsonPatch.conjugate_series
#print axioms XuGap.MagneticGrid.WilsonPatch.conjugate_one
#print axioms XuGap.MagneticGrid.WilsonPatch.conjugate_power
#print axioms XuGap.MagneticGrid.WilsonPatch.conjugate_polarity

end XuGap.MagneticGrid.WilsonPatch
