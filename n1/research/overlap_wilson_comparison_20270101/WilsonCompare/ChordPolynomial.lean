import WilsonCompare.Colours

/-! Minimal polynomial estimate for the squared adjoint defect. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
namespace WilsonCompare

theorem real_colour (u : SU2) :
    adMatrix u * adMatrix u + star (adMatrix u) * star (adMatrix u) +
      (((traceReal (fundamental u))^2 + (traceReal (fundamental u))^2 : ℝ):ℂ) • (1:Mat3) =
    (((traceReal (fundamental u))^2 : ℝ):ℂ) • (adMatrix u + star (adMatrix u)) +
      ((1:Mat3)+1) := by
  rw [← adjoint_inverse,← adjoint_mul,← adjoint_mul]
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,adMatrix]
  have e := congrArg (fun x : ℝ => (x:ℂ)) (coefficient_two u a b)
  simpa only [Complex.ofReal_add,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero] using e

def defect (A : Mat3) : Mat3 := star (A-1) * (A-1)

theorem defect_eq {A : Mat3} (p : star A * A = 1) :
    defect A = (1+1) - (A + star A) := by
  rw [defect,star_sub,star_one,sub_mul,mul_sub,mul_sub,p,mul_one,one_mul,one_mul]
  abel

theorem defect_quadratic (u : SU2) :
    defect (adMatrix u) * defect (adMatrix u) =
      (((4-(traceReal (fundamental u))^2 : ℝ):ℂ)) • defect (adMatrix u) := by
  have q := real_colour u
  rw [defect_eq (adjoint_unitaryL u)]
  simp only [sub_mul,mul_sub,add_mul,mul_add,adjoint_unitaryL,adjoint_unitaryR]
  rw [show adMatrix u*adMatrix u = _ from eq_sub_of_add_eq (eq_sub_of_add_eq q)]
  simp only [one_mul,mul_one,add_mul,mul_add,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_pow]
  module

end WilsonCompare

#print axioms WilsonCompare.real_colour
#print axioms WilsonCompare.defect_eq
#print axioms WilsonCompare.defect_quadratic
