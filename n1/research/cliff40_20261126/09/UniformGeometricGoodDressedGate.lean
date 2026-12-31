import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace UniformGeometricGoodDressedGate

/-- Exact contracted Hessian inverse under an invertible tree change. -/
theorem contracted_congruence {R : Type*} [Ring R]
    (LF LH J JT Ji JTi CF CH LFT LHT : R)
    (hL : LF=LH*J) (hLt : LFT=JT*LHT)
    (hC : CF=Ji*CH*JTi) (hJ : J*Ji=1) (hJT : JTi*JT=1) :
    LF*CF*LFT=LH*CH*LHT := by
  rw [hL,hLt,hC]
  calc
    LH*J*(Ji*CH*JTi)*(JT*LHT) =
        LH*(J*Ji)*CH*(JTi*JT)*LHT := by noncomm_ring
    _ = _ := by rw [hJ,hJT]; simp

/-- Exact ordered resolvent identity in the finite source-slot algebra. -/
theorem slot_resolvent {R : Type*} [Ring R] (A B X Y : R)
    (hX : X*A=1) (hY : B*Y=1) :
    X-Y= -X*(A-B)*Y := by
  symm
  calc
    -X*(A-B)*Y = -(X*A)*Y+X*(B*Y) := by noncomm_ring
    _ = X-Y := by rw [hX,hY]; noncomm_ring

theorem inverse_product_diff {R : Type*} [Ring R] (B1 B0 P1 P0 : R) :
    B1*P1-B0*P0=B1*(P1-P0)+(B1-B0)*P0 := by noncomm_ring

theorem regression_difference {R : Type*} [Ring R]
    (U1 U0 A1 A0 B1 B0 C1 C0 : R) :
    (U1-A1*B1*C1)-(U0-A0*B0*C0)=
      U1-U0-((A1-A0)*B1*C1+A0*(B1-B0)*C1+A0*B0*(C1-C0)) := by
  noncomm_ring

theorem strict_margin (q0 qt qgood d : ℝ) (_hd : 0 < d)
    (h0 : q0 ≤ 1-d) (ht : qt ≤ q0+d/4) (hw : qgood ≤ qt+d/4) :
    qgood ≤ 1-d/2 := by linarith

theorem conditional_not_monotone :
    (7:ℚ)/10 < 1 ∧ 1 < (14:ℚ)/10 := by norm_num

#print axioms contracted_congruence
#print axioms slot_resolvent
#print axioms inverse_product_diff
#print axioms regression_difference
#print axioms strict_margin
#print axioms conditional_not_monotone

end UniformGeometricGoodDressedGate
