import ChargeLimit.IRScale
import ChargeLimit.IRStrike

/-! The exact rescaled bubble and the Majorana and color factors at the origin. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Screening (L strike)

lemma vertex_one (i : Fin 4) : first i 1 1 = (1/2:ℝ) • prod (gamma i) L := by
  rw [first,Screening.vertex,cross_zero,Matrix.mul_zero,sub_zero,strike_one,at_one.2.2.1]
  simp [one_div]

lemma line (u : Space) (i : Fin 4) :
    spin (scaled 0 u) * first i 1 1 =
      (-(1/‖u‖^2):ℝ) • prod (dirac u * gamma i) L := by
  rw [scaled_zero,vertex_one,spin_scale,smul_mul_assoc,mul_smul_comm,
    Screening.spin_left,smul_smul]
  rw [show -(2/‖u‖^2)*(1/2:ℝ) = -(1/‖u‖^2) by ring]
  rfl

def homogeneous (i : Fin 4) (u v : Space) :=
  -2 * (2 * u i * v i - ⟪u,v⟫_ℝ) / (‖u‖^2 * ‖v‖^2)

lemma continuum (i : Fin 4) (u v : Space) :
    expression i 0 u v = (homogeneous i u v : ℂ) := by
  simp only [expression,z_zero,Complex.ofReal_zero,zero_mul,zero_div,zero_sub,line,
    smul_mul_assoc,mul_smul_comm,Screening.prod_mul,trace_smul,Screening.prod_trace,
    Screening.L_trace,trace_four,Complex.real_smul,homogeneous]
  push_cast
  ring

theorem at_zero (i : Fin 4) (u v : Space) : reduced i 0 u v = homogeneous i u v := by
  rw [reduced,continuum,Complex.ofReal_re]

end ChargeLimit.Infrared
