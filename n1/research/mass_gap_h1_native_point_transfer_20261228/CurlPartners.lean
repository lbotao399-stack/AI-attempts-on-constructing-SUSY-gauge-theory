import D4Bridge.TwoScaleFlux

/-! The two curl equations with both dotted preimages retained, including the derivative of the conjugate anomaly. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] (R : RotationFields V)
def partnerD (i : Fin 2) : V :=
  -R.p i (R.q' R.Xstar) - (1/2:ℂ) • R.Q 0 (R.Q 1 (R.q' (R.j i)))

def partnerP (i : Fin 2) : V := -R.Q i R.B

theorem d_with_partner (i : Fin 2) :
    R.d 1 (R.A i 0) - R.d 0 (R.A i 1) = R.p i R.v₀ + R.q (partnerD R i) := by
  rw [RotationFields.A, RotationFields.A, R.q_commutator, R.qq_j,
    map_smul, map_smul, R.Qp, R.Qp, R.anomaly_twice,
    map_add, map_neg, ← R.qp]
  simp only [partnerD,map_sub,map_neg,map_smul, R.qp]
  module

theorem p_with_partner (i : Fin 2) :
    R.p 1 (R.A 0 i) - R.p 0 (R.A 1 i) = (2:ℂ) • R.d i R.B + R.q (partnerP R i) := by
  rw [RotationFields.A, RotationFields.A, ← R.Qp, ← R.Qp, ← map_sub,
    R.special,partnerP,map_neg]
  linear_combination (norm := module) R.qQ i R.B

#print axioms XuGap.NativeSchwartz.partnerD
#print axioms XuGap.NativeSchwartz.partnerP
#print axioms XuGap.NativeSchwartz.d_with_partner
#print axioms XuGap.NativeSchwartz.p_with_partner
end XuGap.NativeSchwartz
