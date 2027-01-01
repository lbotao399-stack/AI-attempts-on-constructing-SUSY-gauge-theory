import ChargeLimit.IRCliff

/-! The signed four-gamma trace for the actual Pauli frame. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis axis_dot axis_norm)

lemma sandwich (i : Fin 4) (v : Space) :
    dirac (axis i) * dirac v * dirac (axis i) =
      dirac v + (-2 * v i : ℝ) • dirac (axis i) := by
  have he := cliff (axis i) v
  rw [real_inner_comm,axis_dot] at he
  rw [eq_sub_of_add_eq he,Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul,mul_assoc,
    dirac_square,axis_norm,one_pow,mul_smul_comm,Matrix.mul_one,neg_smul,one_smul,
    sub_neg_eq_add,add_comm]

lemma triple (i : Fin 4) (v : Space) :
    gamma i * dirac v * gamma i = -(dirac v + (-2 * v i : ℝ) • dirac (axis i)) := by
  rw [← sandwich,dirac_axis,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    Complex.I_mul_I,neg_smul,one_smul,neg_neg]

lemma trace_four (i : Fin 4) (u v : Space) :
    (dirac u * gamma i * (dirac v * gamma i)).trace =
      4 * ((↑⟪u,v⟫_ℝ : ℂ) - 2 * (u i : ℂ) * (v i : ℂ)) := by
  rw [mul_assoc,← mul_assoc (gamma i),triple,mul_neg,Matrix.mul_add,mul_smul_comm,
    trace_neg,trace_add,trace_smul,dirac_trace,dirac_trace,axis_dot,Complex.real_smul]
  push_cast
  ring

end ChargeLimit.Infrared
