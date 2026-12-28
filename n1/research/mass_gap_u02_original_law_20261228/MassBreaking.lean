import XuGap.AxialGenerator

/-!
# The exact massive breaking matrix in the half-overlap convention
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalAxial_mass_unit (h : originalActive r U) :
    (originalAxial r U)ᵀ * charge + charge * originalAxial r U =
      (2:ℂ) • (charge * (1-r.actualD U) * chir * (1-r.actualD U)) := by
  have he := congrArg (fun M => charge * M) (original_ginsparg_wilson h)
  dsimp only at he
  rw [mul_zero] at he
  rw [originalAxial_dual h,originalAxial,two_smul]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ he
  simp only [mul_add,mul_sub,sub_mul,mul_one,one_mul,Matrix.mul_assoc]
  abel

theorem original_mass_split (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) (m : ℝ) :
    ActualFiniteSU2OverlapU01.majoranaMatrix U m =
      (m:ℂ) • charge + ((1-m:ℝ):ℂ) • actualU1Form r U := by
  change _ = (m:ℂ) • charge + ((1-m:ℝ):ℂ) • (charge * r.actualD U)
  rw [ActualFiniteSU2OverlapU01.majoranaMatrix,massive,fixed_massless_literal,mul_add,
    Matrix.mul_smul,Matrix.mul_smul,mul_one]

theorem originalAxial_massive (h : originalActive r U) (m : ℝ) :
    (originalAxial r U)ᵀ * ActualFiniteSU2OverlapU01.majoranaMatrix U m +
      ActualFiniteSU2OverlapU01.majoranaMatrix U m * originalAxial r U =
      (2*(m:ℂ)) • (charge * (1-r.actualD U) * chir * (1-r.actualD U)) := by
  rw [original_mass_split r,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,add_add_add_comm,← smul_add,← smul_add,
    originalAxial_symmetry h,smul_zero,add_zero,originalAxial_mass_unit h,smul_smul,mul_comm]

end XuGap

#print axioms XuGap.originalAxial_mass_unit
#print axioms XuGap.original_mass_split
#print axioms XuGap.originalAxial_massive
