import TwistedVacuum.Flow

/-! The entry signs stay fixed and the exit signs act on the common channel labels. -/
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


def twistFactor (s : ℝ) (b : Bool) : ℝ := if b then s else 1

def liftOp (A : Z → Mat I) (x : Bool × Z) : Mat I := A x.2

def lifted (D : J → Z → Mat I) (s : J → ℝ) (j : J) (x : Bool × Z) : Mat I :=
  twistFactor (s j) x.1 • D j x.2

def signed (A : Z → Mat I) (D : J → Z → Mat I) (s : J → ℝ) (x y : Z) : Map I :=
  both (A x) 1 + both 1 (A y) + ∑ j, s j • both (D j x) (D j y)

omit [DecidableEq I] in
theorem both_scale (a b : ℝ) (P Q : Mat I) :
    both (a • P) (b • Q) = (a * b) • both P Q := by
  ext1 X
  simp only [both_apply,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,ContinuousLinearMap.smul_apply,smul_smul,mul_comm b a]

omit [DecidableEq I] in
theorem lift_coefficient (c d : Bool) (P Q : Mat I) {t : ℝ} (h : t * t = 1) :
    both (twistFactor t c • P) (twistFactor t d • Q) =
      if c = d then both P Q else t • both P Q := by
  rw [both_scale]
  cases c <;> cases d <;> simp [twistFactor,h]

theorem lift_generator (A : Z → Mat I) (D : J → Z → Mat I) (s : J → ℝ)
    (h : ∀ j, s j * s j = 1) (x y : Bool × Z) :
    generator (liftOp A) (lifted D s) x y =
      if x.1 = y.1 then generator A D x.2 y.2 else signed A D s x.2 y.2 := by
  unfold generator signed liftOp lifted
  by_cases e : x.1 = y.1
  · simp only [lift_coefficient _ _ _ _ (h _),if_pos e]
  · simp only [lift_coefficient _ _ _ _ (h _),if_neg e]

#print axioms TwistedVacuum.twistFactor
#print axioms TwistedVacuum.liftOp
#print axioms TwistedVacuum.lifted
#print axioms TwistedVacuum.signed
#print axioms TwistedVacuum.both_scale
#print axioms TwistedVacuum.lift_coefficient
#print axioms TwistedVacuum.lift_generator

end TwistedVacuum
end
