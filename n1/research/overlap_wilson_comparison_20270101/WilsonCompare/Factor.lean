import WilsonCompare.Branches

/-! Exchange the two spin components before taking norms. No rank restriction on U. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℂ} {K : Matrix J J ℂ} {U : Matrix J I ℂ}
variable {W : WilsonFrame I} {V : WilsonFrame J} {i : Fin 4}

theorem plus_natural (g : V.gamma i * U = U * W.gamma i) :
    plus V i * U = U * plus W i := by
  rw [plus, plus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,g]

theorem minus_natural (g : plus V i * U = U * plus W i) :
    minus V i * U = U * minus W i := by
  rw [minus,minus, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,g]

theorem plus_error (g : plus V i * U = U * plus W i) :
    plus V i * (V.T i * U - U * W.T i) = (V.T i * U - U * W.T i) * plus W i := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,(plus_move V i).eq,
    Matrix.mul_assoc,g,← Matrix.mul_assoc (plus V i),g,Matrix.mul_assoc U,
    (plus_move W i).eq,Matrix.mul_assoc,Matrix.mul_assoc]

theorem backward_plus : backward W i * plus W i = backward W i := by
  rw [backward, mul_assoc, ← (plus_back W i).eq, ← mul_assoc, plus_sq]

theorem back_zero : backward W i * minus W i = 0 := by
  rw [backward,mul_assoc, ← (minus_back W i).eq, ← mul_assoc, plus_minus,zero_mul]

theorem separate (g : plus V i * U = U * plus W i) :
    (backward V i - minus V i) * U * (backward W i + minus W i) =
    plus V i * (star (V.T i) * U * star (W.T i)) - minus V i * U := by
  rw [Matrix.mul_assoc, Matrix.mul_add, show backward W i = plus W i * star (W.T i) from rfl, ← Matrix.mul_assoc U, ← g,
    ← minus_natural g, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (plus V i),Matrix.sub_mul,backward_plus,minus_plus,
    Matrix.sub_mul _ _ (minus V i * U), ← Matrix.mul_assoc _ (minus V i),
    back_zero,Matrix.zero_mul, ← Matrix.mul_assoc (minus V i),minus_sq,
    sub_zero,zero_sub, ← sub_eq_add_neg,backward,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc]

end WilsonCompare

#print axioms WilsonCompare.plus_natural
#print axioms WilsonCompare.minus_natural
#print axioms WilsonCompare.plus_error
#print axioms WilsonCompare.backward_plus
#print axioms WilsonCompare.back_zero
#print axioms WilsonCompare.separate
