import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite shift, common-cell, tensor, and multiplier identities only.
    No theorem below asserts a Wilson measure limit or estimates an interacting three-point function. -/
namespace D06AxialMarkedTorque151

def pm (mm m z p pp : ℚ) : ℚ :=
  (8/15)*z - (3/10)*(m+p) + (1/30)*(mm+pp)

def d6 (mmm mm m p pp ppp : ℚ) : ℚ :=
  (3/4)*(p-m) - (3/20)*(pp-mm) + (1/60)*(ppp-mmm)

theorem native_sixth_local_bond (mmm mm m z p pp ppp bL bR gL gR : ℚ)
    (left : bL = (m+z)/2-gL) (right : bR = (z+p)/2-gR) :
    d6 mmm mm m p pp ppp =
      bR - bL +
      ((gR + (pm mm m z p pp + pm m z p pp ppp)/2) -
       (gL + (pm mmm mm m z p + pm mm m z p pp)/2)) := by
  rw [left,right]
  unfold d6 pm
  ring

theorem correction_affine_null (v w : ℚ) :
    pm (v-2*w) (v-w) v (v+w) (v+2*w) = 0 := by unfold pm; ring

theorem cell_forward (em e ep : ℚ) :
    (ep-em)/2 = (ep+e)/2-(e+em)/2 := by ring

theorem full_shear (di dj s e : ℚ) :
    di*(s+e)-dj*(s-e)=(di-dj)*s+(di+dj)*e := by ring

theorem seam_difference (ai aj b : ℚ) :
    (1-b*ai)-(1-b*aj)=b*(aj-ai) := by ring

theorem two_mode_symbol (c : ℚ) :
    1-(2/3)*(1-c)^2=(4/3)*c-(1/3)*(2*c^2-1) := by ring

theorem two_mode_orders :
    (4/3:ℚ) - (1/6:ℚ)*2 = 1 ∧
    (4/3:ℚ) - (1/6:ℚ)*2^3 = 0 ∧
    (4/3:ℚ) - (1/6:ℚ)*2^5 = -4 := by norm_num

theorem physical_prices :
    (1:ℚ) - 2*(1/2)*2 = -1 ∧
    (1:ℚ) - 2*(1/2)*1 = 0 ∧
    (7:ℚ)/2 - 2*4*(1/2) = -1/2 := by norm_num

theorem signed_replacement (vi vj ei ej viD vjD bulk gi gj : ℚ)
  (actual : ei*viD+ej*vjD = bulk+ei*gi+ej*gj) :
  vi*viD+vj*vjD -(bulk+ei*gi+ej*gj) = (vi-ei)*viD+(vj-ej)*vjD := by
  rw [← actual]
  ring

#print axioms native_sixth_local_bond
#print axioms correction_affine_null
#print axioms cell_forward
#print axioms full_shear
#print axioms seam_difference
#print axioms two_mode_symbol
#print axioms two_mode_orders
#print axioms physical_prices
#print axioms signed_replacement

end D06AxialMarkedTorque151
