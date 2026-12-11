import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06HodgeStatic142
section RingCheck
variable {R : Type*} [Ring R]

/-- Dropping the high-frequency block Z retains all other couplings.
No commutation / selfadjointness hypotheses. -/
theorem freezeResolvent (B Z F S : R) (hf : F*(B+Z)=1) (hs : B*S=1) :
    F-S = -(F*Z*S) := by
  calc
    F-S = F*(B*S)-(F*(B+Z))*S := by rw [hf,hs,mul_one,one_mul]
    _ = -(F*Z*S) := by noncomm_ring

/-- The high row of an inverse equation is solved without removing the hop. -/
theorem highBacksolve (c d g x y v : R) (hg : g*d=1)
    (hy : c*x+d*y=v) : y = g*(v-c*x) := by
  rw [←hy,add_sub_cancel_left,←mul_assoc,hg,one_mul]

/-- Algebraic Schur low row, with the genuine dressed source. -/
theorem dressedLowRow (a b c g x y u v : R) (h : a*x+b*y=u)
    (hy : y=g*(v-c*x)) : (a-b*g*c)*x=u-b*g*v := by
  rw [←h,hy]
  noncomm_ring

/-- Direct high contact plus left/right dressed low pairing; noncommuting and
without identifying the two dressed endpoints at complex frequency. -/
theorem dressedPair (U V c g x v : R) :
    U*x+V*(g*(v-c*x)) = V*g*v+(U-V*g*c)*x := by
  noncomm_ring

/-- A frequency-independent high contact cancels between the two clocks. -/
theorem contactDrop (ct p q : R) : (ct+p)-(ct+q)=p-q := by
  noncomm_ring
end RingCheck

/-- Square inverse Cauchy radius versus contour-frequency integral. -/
theorem contourPrice (a A T m k : ℝ) (hT : T ≠ 0) (hk : k ≠ 0) :
    a^2*(A*T)^2*(m/(T*k))=a^2*A^2*T*m/k := by
  field_simp

theorem uniformPower (eps : ℚ) (he : 0<eps) :
    -4-(-4+eps)<(0:ℚ) := by linarith

theorem selectedPower (eta : ℚ) (he : 0<eta) :
    (4:ℚ)-2-15/48+15/16-21/8-2*eta = -2*eta ∧ -2*eta<0 := by
  constructor <;> linarith

#print axioms freezeResolvent
#print axioms highBacksolve
#print axioms dressedLowRow
#print axioms dressedPair
#print axioms contactDrop
#print axioms contourPrice
#print axioms uniformPower
#print axioms selectedPower
end D06HodgeStatic142
