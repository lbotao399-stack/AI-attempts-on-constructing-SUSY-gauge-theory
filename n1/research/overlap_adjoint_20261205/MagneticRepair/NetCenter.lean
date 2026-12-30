import CoverSeam
import SphereCover

/-!
# The native projective sign in the fundamental SU(2) distance
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

theorem link_inj : Function.Injective unitaryLink := by
  intro u v h
  exact Subtype.ext (Subtype.ext (congrArg Units.val h))

theorem special_minus : SU centralMinus := by
  change (-(1:Mat))ᴴ * -(1:Mat) = 1 ∧ Matrix.det (-(1:Mat)) = 1
  simp [Matrix.det_fin_two]

def sign (z : ZMod 2) : SU2 := if z = 0 then 1 else special centralMinus special_minus

theorem sign_zero : sign 0 = 1 := if_pos rfl
theorem sign_one : sign 1 = special centralMinus special_minus := if_neg one_ne_zero

theorem sign_one_link : unitaryLink (sign 1) = centralMinus := by rw [sign_one,special_unit]

theorem link_one : unitaryLink 1 = 1 := Units.ext rfl

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  have h : sign 1 * sign 1 = 1 := by
    apply link_inj
    rw [unitary_product,sign_one_link,link_one,←pow_two,centralMinus_sq]
  fin_cases a <;> fin_cases b
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · exact h.symm

theorem twice (z : ZMod 2) : z+z=0 := by fin_cases z <;> decide

theorem sign_self (z : ZMod 2) : sign z * sign z = 1 := by rw [←sign_add,twice,sign_zero]

theorem sign_inv (z : ZMod 2) : (sign z)⁻¹ = sign z := inv_eq_of_mul_eq_one_right (sign_self z)

theorem sign_central (z : ZMod 2) (u : SU2) : sign z * u = u * sign z := by
  apply link_inj
  have h : z=0 ∨ z=1 := (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) z
  rcases h with rfl|rfl
  · rw [sign_zero,one_mul,mul_one]
  rw [unitary_product,unitary_product,sign_one_link,centralMinus_central]

def chord (u v : SU2) : ℝ := ‖fundamental u - fundamental v‖

theorem chord_symm (u v : SU2) : chord u v = chord v u := norm_sub_rev _ _

theorem chord_triangle (u v w : SU2) : chord u w ≤ chord u v + chord v w :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem chord_antipodal (u : SU2) : chord u (sign 1 * u) = 2 := by
  have h : fundamental (sign 1) = -(1:Mat) := by rw [sign_one]; rfl
  have t : fundamental u - -fundamental u = (2:ℂ) • fundamental u := by
    rw [sub_neg_eq_add,two_smul]
  rw [chord,fund_mul,h,neg_mul,one_mul,t,norm_smul,fund_norm_one,mul_one]
  norm_num

theorem distinguish (a b : ZMod 2) {x y : SU2} {r : ℝ} (small : r < 1)
    (p : chord x (sign a * y) ≤ r) (q : chord x (sign b * y) ≤ r) : a = b := by
  by_contra h
  have k : b = 1+a := (by decide : ∀ i j : ZMod 2, i ≠ j → j=1+i) a b h
  rw [k,sign_add,mul_assoc] at q
  have t := chord_triangle (sign a*y) x (sign 1*(sign a*y))
  rw [chord_antipodal,chord_symm _ x] at t
  linarith

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.link_inj
#print axioms XuGap.MagneticGrid.FixedNet.special_minus
#print axioms XuGap.MagneticGrid.FixedNet.sign_zero
#print axioms XuGap.MagneticGrid.FixedNet.sign_one
#print axioms XuGap.MagneticGrid.FixedNet.sign_one_link
#print axioms XuGap.MagneticGrid.FixedNet.link_one
#print axioms XuGap.MagneticGrid.FixedNet.sign_add
#print axioms XuGap.MagneticGrid.FixedNet.twice
#print axioms XuGap.MagneticGrid.FixedNet.sign_self
#print axioms XuGap.MagneticGrid.FixedNet.sign_inv
#print axioms XuGap.MagneticGrid.FixedNet.sign_central
#print axioms XuGap.MagneticGrid.FixedNet.chord_symm
#print axioms XuGap.MagneticGrid.FixedNet.chord_triangle
#print axioms XuGap.MagneticGrid.FixedNet.chord_antipodal
#print axioms XuGap.MagneticGrid.FixedNet.distinguish
