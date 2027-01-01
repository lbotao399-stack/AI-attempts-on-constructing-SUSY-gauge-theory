import AffineLinks.Ends
import WilsonCompare.Increment

/-! Bi-invariance and the two exact endpoint identities. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable (u v w : SU2)

theorem identify (h : fundamental u = fundamental v) : u = v :=
  Subtype.ext (Subtype.ext h)

theorem gap_zero : gap u u = 0 := by simp [gap]

theorem gap_triangle : gap u w ≤ gap u v + gap v w :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem keep_left : gap (w*u) (w*v) = gap u v := by
  rw [gap,fund_mul,fund_mul,← mul_sub,unit_mul _ _ (fund_unitaryL w)]
  rfl

theorem keep_right : gap (u*w) (v*w) = gap u v := by
  rw [gap,fund_mul,fund_mul,← sub_mul,rect_unit _ _ (fund_unitaryL w)]
  rfl

theorem point_zero : point u v 0 = u := by
  apply identify
  have h : loss u v 0 < 1 := by simp [loss]
  rw [radial_formula u v 0 h]
  simp [radius,loss,segment,blend]

theorem point_one : point u v 1 = v := by
  apply identify
  have h : loss u v 1 < 1 := by simp [loss]
  rw [radial_formula u v 1 h]
  simp [radius,loss,segment,blend]

end AffineLinks

#print axioms AffineLinks.identify
#print axioms AffineLinks.gap_zero
#print axioms AffineLinks.gap_triangle
#print axioms AffineLinks.keep_left
#print axioms AffineLinks.keep_right
#print axioms AffineLinks.point_zero
#print axioms AffineLinks.point_one
