import TwistedVacuum.CompletelyPositive
import TwistedVacuum.Euler

/-! One explicit quadratic correction gives an exact sum of paired channels. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I Z : Type} [Fintype I]
variable [DecidableEq I] {J : Type} [Fintype J]


def generator (A : Z → Mat I) (D : J → Z → Mat I) (x y : Z) : Map I :=
  both (A x) 1 + both 1 (A y) + ∑ j, both (D j x) (D j y)

def layer (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ) (x y : Z) : Map I :=
  corrected (generator A D x y) (both (A x) (A y)) n

theorem completed_pair (A B X : Mat I) (r : ℝ) :
    both (1 + r • A) (1 + r • B) X =
      X + r • ((both A 1 X + both 1 B X) + r • both A B X) := by
  simp only [both_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,smul_add]
  abel

theorem layer_value (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ) (x y : Z) (X : Mat I) :
    let r := (n : ℝ)⁻¹
    layer A D n x y X = both (1 + r • A x) (1 + r • A y) X +
      r • ∑ j, both (D j x) (D j y) X := by
  dsimp only
  rw [completed_pair]
  simp only [layer,corrected,generator,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_add]
  abel

theorem preserves (A : Z → Mat I) (D : J → Z → Mat I) (n : ℕ)
    {U : Z → Z → Mat I} (h : Squares U) :
    Squares (fun x y => layer A D n x y (U x y)) := by
  have p := h.both (fun x => 1 + (n : ℝ)⁻¹ • A x)
  have q := squares_sum Finset.univ (fun j x y => both (D j x) (D j y) (U x y))
    (fun j => h.both (D j))
  simp_rw [layer_value]
  exact p.add (q.scale (by positivity))

theorem iterated (A : Z → Mat I) (D : J → Z → Mat I) (n m : ℕ)
    {U : Z → Z → Mat I} (h : Squares U) :
    Squares (fun x y => (layer A D n x y ^ m) (U x y)) := by
  induction m with
  | zero => simpa only [pow_zero,ContinuousLinearMap.one_apply] using h
  | succ m ih =>
    simp only [pow_succ',ContinuousLinearMap.mul_apply]
    exact preserves A D n ih

#print axioms TwistedVacuum.generator
#print axioms TwistedVacuum.layer
#print axioms TwistedVacuum.completed_pair
#print axioms TwistedVacuum.layer_value
#print axioms TwistedVacuum.preserves
#print axioms TwistedVacuum.iterated

end TwistedVacuum
end
