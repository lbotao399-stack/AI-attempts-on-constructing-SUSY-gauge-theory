import XuGap.AxialSymmetry

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Ginsparg–Wilson relation and the ordered massive breaking term
-/

variable {n : ℕ} [NeZero n] (U : Config n)

theorem split_chir : axialQ U = chir - hermD U := by
  rw [axialQ,hermD,mul_sub,mul_one]

theorem massive_split (m : ℝ) :
    chir * massive U m = hermD U + (m:ℂ) • axialQ U := by
  rw [hermitian_form,← hermD_formula,split_chir,Complex.ofReal_sub,Complex.ofReal_one]
  module

variable (β : ℝ) (ha : gaugeDensity β U ≠ 0)
include ha

theorem hermitian_GW :
    chir * hermD U + hermD U * chir = hermD U * hermD U + hermD U * hermD U := by
  have h := (actual_axial U β ha).anti
  rw [split_chir,mul_sub,sub_mul] at h
  rw [add_comm (chir * hermD U),← sub_add_cancel (hermD U * chir) (hermD U * hermD U),h]
  abel

theorem ginsparg_wilson :
    chir * overlap U + overlap U * chir = overlap U * chir * overlap U +
      overlap U * chir * overlap U := by
  have h := congrArg (fun M : Op n => chir * M) (hermitian_GW U β ha)
  have e : chir * hermD U = overlap U := by rw [hermD,← mul_assoc,chir_sq,one_mul]
  dsimp only at h
  rw [mul_add,mul_add,← mul_assoc chir (hermD U),e,
    ← mul_assoc chir (hermD U),e,hermD,
    ← mul_assoc (overlap U) chir] at h
  exact h

theorem mass_breaking (m : ℝ) :
    (axialQ U)ᵀ * majoranaMatrix U m + majoranaMatrix U m * axialQ U =
      (2 * (m:ℂ)) • (charge * (1-overlap U) * chir * (1-overlap U)) := by
  have b : -liftSpin spinJ * axialQ U = charge * (1-overlap U) := by
    rw [axialQ,← mul_assoc,← charge_factor]
  rw [majorana_factor,massive_split,← mul_assoc,
    transpose_J _ (axial_star U β ha) (axial_fixed U β ha),
    mul_assoc,mul_assoc,← mul_add,mul_add (axialQ U),add_mul,(actual_axial U β ha).anti,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc]
  have d : charge * (1-overlap U) * chir * (1-overlap U) =
      -liftSpin spinJ * (axialQ U * axialQ U) := by
    rw [← mul_assoc (-liftSpin spinJ), b, mul_assoc _ chir]
    rfl
  simp only [d,mul_add,mul_neg,Algebra.mul_smul_comm]
  module

#print axioms XuGap.OriginalMeasure.split_chir
#print axioms XuGap.OriginalMeasure.massive_split
#print axioms XuGap.OriginalMeasure.hermitian_GW
#print axioms XuGap.OriginalMeasure.ginsparg_wilson
#print axioms XuGap.OriginalMeasure.mass_breaking

end XuGap.OriginalMeasure
