import ChargeLimit.APResponse

/-! Complex bilinearity of the two-insertion terms and linearity of the seagull. -/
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

variable (z w : Phase) (P Q : Block) (a b : ℂ)

lemma grade_smul : grade (a • P) = a • grade P := mul_smul_comm _ _ _

lemma crossing_smul : crossing z w (a • P) = a • crossing z w P := by
  rw [crossing,crossing,grade_smul,smul_mul_assoc,mul_smul_comm,← smul_add,smul_comm]

lemma vertex_smul : vertex z w (a • P) = a • vertex z w P := by
  rw [vertex,vertex,crossing_smul,mul_smul_comm,← smul_sub,smul_comm]

lemma two_smul : two z w (a • P) (b • Q) = (a*b) • two z w P Q := by
  simp only [two,grade_smul,crossing_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← smul_sub,smul_comm,mul_comm b]

lemma contact_smul : contact z w (a • P) (b • Q) = (a*b) • contact z w P Q := by
  rw [contact,vertex_smul,crossing_smul,two_smul,smul_comm (2:ℝ) a,
    smul_mul_assoc,mul_smul_comm,smul_smul,← smul_neg,mul_smul_comm,← smul_sub,smul_comm]
  rfl

lemma twoHop_smul : twoHop z w (a • P) (b • Q) = a*b * twoHop z w P Q := by
  simp only [twoHop,contact_smul,vertex_smul,mul_smul_comm,smul_mul_assoc,
    smul_smul,trace_smul,smul_eq_mul]
  ring

lemma oneHop_add : oneHop z (P + Q) = oneHop z P + oneHop z Q := by
  have hh : crossing z z (P+Q) = crossing z z P + crossing z z Q := by
    simp only [crossing,grade,Matrix.mul_add,Matrix.add_mul,smul_add]
    abel
  have he : vertex z z (P+Q) = vertex z z P + vertex z z Q := by
    rw [vertex,hh,Matrix.mul_add,add_sub_add_comm,smul_add]
    rfl
  rw [oneHop,he,Matrix.mul_add,trace_add,add_div]
  rfl

end ChargeLimit.Screening
