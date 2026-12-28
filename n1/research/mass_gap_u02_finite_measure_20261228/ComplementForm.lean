import XuGap.KernelScaling
import XuGap.MassBreaking
import XuGap.PhysicalCongruence

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Raising just the overlap zero modes to unit mass
-/

variable {n : ℕ} [NeZero n] {U : Config n} {P : Op n}

theorem ZeroProjection.chir_commute (p : ZeroProjection (hermD U) P) (a : Axial (hermD U) (axialQ U)) :
    P * chir = chir * P := by
  have h := (p.axial_commute a).eq
  rw [split_chir,mul_sub,sub_mul,p.left,p.right,sub_zero,sub_zero] at h
  exact h

theorem ZeroProjection.overlap_left (p : ZeroProjection (hermD U) P)
    (a : Axial (hermD U) (axialQ U)) : P * overlap U = 0 := by
  have e : chir * hermD U = overlap U := by rw [hermD,← mul_assoc,chir_sq,one_mul]
  rw [← e,← mul_assoc,p.chir_commute a,mul_assoc,p.left,mul_zero]

theorem ZeroProjection.overlap_right (p : ZeroProjection (hermD U) P) : overlap U * P = 0 := by
  have e : chir * hermD U = overlap U := by rw [hermD,← mul_assoc,chir_sq,one_mul]
  rw [← e,mul_assoc,p.right,mul_zero]

theorem ZeroProjection.charge_sym (p : ZeroProjection (hermD U) P) (β : ℝ)
    (ha : gaugeDensity β U ≠ 0) : Pᵀ * charge = charge * P := by
  have a := actual_axial U β ha
  have hf := fixed_mass β U masslessTuning ha
  rw [massive_zero,← hermD] at hf
  rw [charge_factor,← mul_assoc,p.transpose _ (transpose_J _ a.herm hf),
    mul_assoc,p.chir_commute a,← mul_assoc]

theorem ZeroProjection.raised_unit (p : ZeroProjection (hermD U) P)
    (a : Axial (hermD U) (axialQ U)) : IsUnit (overlap U + P) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,h⟩
  have z := congrArg (fun x => P *ᵥ x) h
  simp only [Matrix.mulVec_mulVec,mul_add,p.overlap_left a,p.idempotent,
    zero_add,Matrix.mulVec_zero] at z
  rw [Matrix.add_mulVec,z,add_zero] at h
  have v0 : hermD U *ᵥ v = 0 := by
    rw [hermD,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
  exact hv ((p.fixed v v0).symm.trans z)

def raised (U : Config n) (P : Op n) (m : ℝ) := massive U m + (1-(m:ℂ)) • P

theorem ZeroProjection.raised_left (p : ZeroProjection (hermD U) P)
    (a : Axial (hermD U) (axialQ U)) (m : ℝ) : P * raised U P m = P := by
  simp only [raised,massive,mul_add,Algebra.mul_smul_comm,mul_one,p.overlap_left a,
    p.idempotent,smul_zero]
  module

theorem ZeroProjection.raised_right (p : ZeroProjection (hermD U) P) (m : ℝ) :
    raised U P m * P = P := by
  simp only [raised,massive,add_mul,Algebra.smul_mul_assoc,one_mul,p.overlap_right,
    p.idempotent,smul_zero]
  module

#print axioms XuGap.OriginalMeasure.ZeroProjection.chir_commute
#print axioms XuGap.OriginalMeasure.ZeroProjection.overlap_left
#print axioms XuGap.OriginalMeasure.ZeroProjection.overlap_right
#print axioms XuGap.OriginalMeasure.ZeroProjection.charge_sym
#print axioms XuGap.OriginalMeasure.ZeroProjection.raised_unit
#print axioms XuGap.OriginalMeasure.ZeroProjection.raised_left
#print axioms XuGap.OriginalMeasure.ZeroProjection.raised_right

end XuGap.OriginalMeasure
