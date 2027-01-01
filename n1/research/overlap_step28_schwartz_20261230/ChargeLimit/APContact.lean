import ChargeLimit.APSecond

/-! Diagonal quadratic overlap vertex. Both orders of the polar product are fixed. -/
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

def contact (z w : Phase) (P Q : Block) :=
  (2 * Dispersion.radius z)⁻¹ •
    (-(((2:ℝ) • vertex z w P) * crossing w z Q) - spin (v z) * two z w P Q)

lemma Equations.contact_eq (e : Equations cut B C X Y F G) (p : Lattice N) :
    slice cut G p p =
      Screening.vertex (frequency p) (frequency p) (slice cut C p p) +
      ∑ q, Screening.contact (frequency p) (frequency q) (slice cut B p q) (slice cut B q p) := by
  have he := congrArg (fun M => slice cut M p p) e.contact
  simp only [s_add,(r_diag cut).right_mul,(v_diag cut).left_mul,s_scale,
    s_mul cut F X,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,Matrix.mul_one,smul_smul,
    e.second_eq,e.crossing,e.vertex_eq,Matrix.mul_add,Matrix.mul_sum] at he
  have hp := (Propagator.circle p).pos
  unfold Screening.contact
  rw [Screening.vertex,← Finset.smul_sum,← smul_add,eq_inv_smul_iff₀ (by positivity),
    Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  simp only [smul_mul_assoc]
  nth_rw 1 [← he]
  abel

end ChargeLimit.Screening
