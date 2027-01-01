import AffineLinks.Metric

/-! Transport the two upper paths to the same lower endpoints. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

def carry (u v w : SU2) := u*v*w⁻¹

theorem carry_matrix (u v w : SU2) :
    fundamental (carry u v w) = fundamental u * fundamental v * star (fundamental w) := by
  rw [carry,fund_mul,fund_mul,fund_inv]

theorem cross (u v w b : SU2) : gap b (carry u v w) = gap (u*v) (b*w) := by
  rw [gap_symm,← keep_right _ _ w,carry,inv_mul_cancel_right]

theorem join (u v w z m : SU2) : carry u v w * carry w z m = carry u (v*z) m := by
  unfold carry
  group

theorem carry_gap (u a b w : SU2) :
    gap (carry u a w) (carry u b w) = gap a b := by
  rw [carry,carry,keep_right,keep_left]

theorem boundary (u v w z a b c d : SU2) :
    gap (carry u a w * carry w b v) (carry u c z * carry z d v) = gap (a*b) (c*d) := by
  rw [join,join,carry_gap]

end AffineLinks

#print axioms AffineLinks.carry_matrix
#print axioms AffineLinks.cross
#print axioms AffineLinks.join
#print axioms AffineLinks.carry_gap
#print axioms AffineLinks.boundary
