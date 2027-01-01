import ChargeLimit.APVertices

/-! The diagonal second polar coefficient, including two insertions at distinct hops. -/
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
open Dispersion (mass sine symbol energy)
variable {z w : Phase}
variable {B C X Y F G : FieldOp N}

def two (z w : Phase) (P Q : Block) :=
  (2 * Dispersion.radius z)⁻¹ •
    (grade P * grade Q - crossing z w P * crossing w z Q)

lemma Equations.second_eq (e : Equations cut B C X Y F G) (p : Lattice N) :
    slice cut Y p p =
      Screening.crossing (frequency p) (frequency p) (slice cut C p p) +
      ∑ q, two (frequency p) (frequency q) (slice cut B p q) (slice cut B q p) := by
  have he := congrArg (fun M => slice cut M p p) e.second
  simp only [s_add,(r_diag cut).left_mul,(r_diag cut).right_mul,
    (h_diag cut).left_mul,(h_diag cut).right_mul,(grade_diag cut).left_mul,
    smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,
    s_mul cut X X,s_mul cut (grading N * B) (grading N * B),e.crossing] at he
  have hp := (Propagator.circle p).pos
  unfold two
  rw [Screening.crossing,← two_mul,← Finset.smul_sum,← smul_add,
    eq_inv_smul_iff₀ (by positivity),two_mul,add_smul,Finset.sum_sub_distrib]
  unfold grade
  rw [← add_sub_assoc,eq_sub_iff_add_eq]
  convert he using 1 <;> abel

end ChargeLimit.Screening
