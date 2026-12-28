import XuGap.FlatClifford
import XuGap.FreeShifts

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The left and right flat polar factors share the same power series
-/

open XuGap.ActualU1WilsonFrameU01

variable {n : ℕ} [NeZero n]

theorem gamma_left (U : Config n) : chir * wilsonH U = wilsonX U := by
  rw [wilsonH,← mul_assoc,chir_sq,one_mul]

theorem gamma_right (U : Config n) : wilsonH U * chir = star (wilsonX U) := by
  have t : star (wilsonX U) * chir = wilsonH U := (actualWilsonFrame U).star_H0
  rw [← t,mul_assoc,chir_sq,mul_one]

theorem chir_square_commute :
    Commute (chir (n := n)) ((wilsonH 1)^2) := by
  let F := actualWilsonFrame (1:Config n)
  have c : Commute (wilsonX (1:Config n)) (star (wilsonX 1)) :=
    flat_normal F (fun i j => flat_commute i j)
  have t : wilsonX (1:Config n) * chir = chir * star (wilsonX 1) := by
    rw [← gamma_right,← mul_assoc,gamma_left]
  show chir * (wilsonH (1:Config n))^2 = (wilsonH 1)^2 * chir
  rw [pow_two,← mul_assoc,gamma_left,mul_assoc (wilsonH _),gamma_right,wilsonH,
    ← mul_assoc,t,mul_assoc,← c.eq,mul_assoc]

def radial (U : Config n) : Op n :=
  (1/16:ℂ) • ∑' k : ℕ, (signCoeff k : ℂ) • (slack (wilsonH U))^k

theorem radial_commute : Commute (chir (n := n)) (radial 1) := by
  have c : Commute (chir (n := n)) (slack (wilsonH 1)) :=
    (Commute.one_right _).sub_right (chir_square_commute.smul_right _)
  exact (Commute.tsum_right _ (fun k : ℕ => (c.pow_right k).smul_right
    (signCoeff k:ℂ))).smul_right _

theorem radial_factor (U : Config n) :
    polarity (wilsonH U) = wilsonH U * radial U := by
  rw [polarity,radial,Algebra.smul_mul_assoc,Algebra.mul_smul_comm]

theorem polar_left (U : Config n) :
    chir * polarity (wilsonH U) = wilsonX U * radial U := by
  rw [radial_factor,← mul_assoc,gamma_left]

theorem polar_right :
    polarity (wilsonH (1:Config n)) * chir = star (wilsonX 1) * radial 1 := by
  rw [radial_factor,mul_assoc,← radial_commute.eq,← mul_assoc,gamma_right]

#print axioms XuGap.OriginalMeasure.gamma_left
#print axioms XuGap.OriginalMeasure.gamma_right
#print axioms XuGap.OriginalMeasure.chir_square_commute
#print axioms XuGap.OriginalMeasure.radial_commute
#print axioms XuGap.OriginalMeasure.radial_factor
#print axioms XuGap.OriginalMeasure.polar_left
#print axioms XuGap.OriginalMeasure.polar_right

end XuGap.OriginalMeasure
