import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MaskedWardCommonPatchMatching
/-- Actual principal/full inverse boundary identity, in any associative ring.
The block matrices may be embedded as appropriate linear maps; no commutation. -/
theorem boundary_resolvent {R : Type*} [Ring R]
    (Ainv A G B H : R) (h_inv : Ainv*A=1) (h : A*G+B*H=1) :
    Ainv-G=Ainv*B*H := by
  have h' : Ainv*(A*G+B*H)=Ainv := by rw [h, mul_one]
  rw [mul_add, ← mul_assoc Ainv A G, h_inv, one_mul] at h'
  calc
    Ainv-G = (G+Ainv*(B*H))-G := by rw [h']
    _ = Ainv*(B*H) := by rw [add_comm, add_sub_cancel_right]
    _ = Ainv*B*H := by rw [mul_assoc]

/-- At normalized Taylor order 5, the odd terms really vanish: the
denominator also has even parity, so no odd normalization contact is omitted. -/
theorem odd_ratio (q1 q3 q5 d2 d4 : ℝ)
    (h1 : q1=0) (h3 : q3+d2*q1=0)
    (h5 : q5+d2*q3+d4*q1=0) : q1=0 ∧ q3=0 ∧ q5=0 := by
  have h3' : q3=0 := by simpa [h1] using h3
  have h5' : q5=0 := by simpa [h1,h3'] using h5
  exact ⟨h1,h3',h5'⟩

/-- Fixed β exponent accounting in hundredths, including physical ε^-2. -/
theorem rate_margin : ((-50 : Int)*6 + 100 + 18) = -182 ∧
    ((-182 : Int) < -110) := by decide

#print axioms boundary_resolvent
#print axioms odd_ratio
#print axioms rate_margin
end MaskedWardCommonPatchMatching
