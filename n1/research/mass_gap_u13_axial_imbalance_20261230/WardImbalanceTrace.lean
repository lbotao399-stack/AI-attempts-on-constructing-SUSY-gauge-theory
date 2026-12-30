import XuGap.WardImbalancePencil
import XuGap.OverlapIndex

/-!
# The exact signed index in the determinant ratio
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

open scoped Matrix.L2OpNorm
open NormedSpace XuGap.WardDefect

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (hu : gaugeDensity r.beta U ≠ 0)

include hu

theorem index_trace :
    (chir (n := r.geometry.n)).trace + (opposite U).trace =
      2 * (indexValue r U:ℂ) := by
  rw [← Matrix.trace_add,both_grades,Matrix.trace_smul,smul_eq_mul,axial_index r U hu]

theorem ratio_det (m : ℝ) (z : ℂ) :
    (pencil U (m*Complex.exp z) (m*Complex.exp (-z))).det =
      Complex.exp (z * (indexValue r U:ℂ)) * (massive U m).det := by
  have hs : star (opposite U) = opposite U := by
    rw [opposite,star_neg,polarity_star r.beta U hu]
  rw [shift U hu,Matrix.det_mul,Matrix.det_mul,hermitian_exp_det _ chir_star,
    hermitian_exp_det _ hs,mul_right_comm,← Complex.exp_add,← mul_add,index_trace r U hu,
    show z/2*(2*(indexValue r U:ℂ)) = z*(indexValue r U:ℂ) by ring]

#print axioms XuGap.WardImbalance.index_trace
#print axioms XuGap.WardImbalance.ratio_det

end XuGap.WardImbalance
