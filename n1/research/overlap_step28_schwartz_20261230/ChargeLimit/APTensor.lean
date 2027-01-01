import ChargeLimit.APDiagonal

/-! Color separation for spin blocks without a change of spin basis. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

def prod (S : Spin) (M : Color) : Block := S ⊗ₖ M
def spin (S : Spin) := prod S 1

variable (A B : Spin) (X Y : Color)

lemma prod_mul : prod A X * prod B Y = prod (A * B) (X * Y) :=
  (mul_kronecker_mul A B X Y).symm

lemma prod_add : prod (A+B) X = prod A X + prod B X := add_kronecker _ _ _
lemma prod_scale (r : ℝ) : prod (r • A) X = r • prod A X := smul_kronecker _ _ _
lemma prod_smul (r : ℂ) : prod (r • A) X = r • prod A X := smul_kronecker _ _ _
lemma prod_trace : (prod A X).trace = A.trace * X.trace := trace_kronecker _ _

lemma prod_neg : prod (-A) X = -prod A X := by
  simpa using prod_scale A X (-1)

lemma prod_sub : prod (A-B) X = prod A X - prod B X := by
  rw [sub_eq_add_neg,sub_eq_add_neg,prod_add,prod_neg]

lemma spin_one : spin 1 = 1 := one_kronecker_one
lemma spin_mul : spin A * spin B = spin (A * B) := by
  rw [spin,spin,prod_mul,Matrix.one_mul,spin]

lemma spin_left : spin A * prod B X = prod (A * B) X := by
  rw [spin,prod_mul,Matrix.one_mul]

lemma spin_right : prod A X * spin B = prod (A * B) X := by
  rw [spin,prod_mul,Matrix.mul_one]

end ChargeLimit.Screening
