import WilsonCompare.Helicity

/-! Two unitary extensions of the compressed backward shift. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I : Type} [Fintype I] [DecidableEq I]
variable (W : WilsonFrame I) (i : Fin 4)

def backward := plus W i * star (W.T i)

theorem backward_sq : star (backward W i)*backward W i = plus W i := by
  rw [backward, star_mul,star_star,plus_star,mul_assoc,← mul_assoc (plus W i),
    plus_sq,← mul_assoc,← (plus_move W i).eq,mul_assoc,W.shiftR,mul_one]

theorem backward_minus : star (backward W i) * minus W i = 0 := by
  rw [backward,star_mul,plus_star,mul_assoc,plus_minus,mul_zero]

theorem minus_backward : minus W i * backward W i = 0 := by
  rw [backward,← mul_assoc,minus_plus,zero_mul]

theorem left_branch :
    star (backward W i - minus W i) * (backward W i - minus W i) = 1 := by
  rw [star_sub,minus_star,sub_mul,mul_sub,mul_sub,backward_sq,minus_sq,
    backward_minus,minus_backward,sub_zero,zero_sub,sub_neg_eq_add,minus,add_sub_cancel]

theorem right_branch :
    star (backward W i + minus W i) * (backward W i + minus W i) = 1 := by
  rw [star_add,minus_star,add_mul,mul_add,mul_add,backward_sq,minus_sq,
    backward_minus,minus_backward,add_zero,zero_add,minus,add_sub_cancel]

end WilsonCompare

#print axioms WilsonCompare.backward_sq
#print axioms WilsonCompare.backward_minus
#print axioms WilsonCompare.minus_backward
#print axioms WilsonCompare.left_branch
#print axioms WilsonCompare.right_branch
