import XuGap.AtomEnergy

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Opposite chirality on the propagating line, equal chirality on contacts
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β s : ℝ}

theorem chir_inverse (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    chir * inverseAtom U s = star (inverseAtom U s) * chir := by
  have a : chir * star (overlap U) = overlap U * chir := by
    rw [overlap_adjoint ha,← mul_assoc,recover_overlap]
  rw [adjoint_inverse ha,inverseAtom,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    ← mul_assoc,← atom_chir ha,mul_assoc,a,mul_assoc]

theorem chir_centered (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    chir * centeredAtom U s = -(centeredAtom U s * chir) := by
  have t : chir * centeredAtom U s = star (centeredAtom U s) * chir := by
    rw [centeredAtom,mul_sub,star_sub,sub_mul,atom_adjoint ha,chir_inverse ha,atom_chir ha]
  rw [t,centered_adjoint ha hs,neg_mul]

theorem chir_line (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    chir * lineAtom U s = -(lineAtom U s * chir) := by
  rw [lineAtom,← mul_assoc,chir_centered ha hs,neg_mul,mul_assoc,mul_neg,charge_grading,
    mul_assoc,neg_mul]

theorem chir_contact (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    chir * contactAtom U s = contactAtom U s * chir := by
  rw [contactAtom,← mul_assoc,← atom_chir ha,mul_assoc,mul_neg,charge_grading,
    mul_assoc,neg_mul]

omit [NeZero n] in
theorem chir_bilinear (x y : Test (Slot n)) (A : Op n) :
    (x ᵥ* A) ⬝ᵥ (y ᵥ* chir) = (x ᵥ* (A * chir)) ⬝ᵥ y := by
  have t : y ᵥ* chir = chir *ᵥ y := by rw [← Matrix.vecMul_transpose,grading_transpose]
  rw [t,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem line_opposite (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0)
    {x y : Test (Slot n)} {c : ℂ} (hc : c ≠ 0) (hx : x ᵥ* chir = c • x)
    (hy : y ᵥ* chir = c • y) : (x ᵥ* lineAtom U s) ⬝ᵥ y = 0 := by
  have h : (x ᵥ* chir ᵥ* lineAtom U s) ⬝ᵥ y = -((x ᵥ* lineAtom U s) ⬝ᵥ (y ᵥ* chir)) := by
    rw [Matrix.vecMul_vecMul,chir_line ha hs,Matrix.vecMul_neg,neg_dotProduct,chir_bilinear]
  rw [hx,hy,Matrix.vecMul_smul,smul_dotProduct,dotProduct_smul] at h
  have z := eq_neg_iff_add_eq_zero.mp h
  rw [← add_smul,← two_mul] at z
  exact (smul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) hc)

theorem contact_same (ha : gaugeDensity β U ≠ 0) (s : ℝ)
    {x y : Test (Slot n)} {c : ℂ} (hc : c ≠ 0) (hx : x ᵥ* chir = c • x)
    (hy : y ᵥ* chir = (-c) • y) : (x ᵥ* contactAtom U s) ⬝ᵥ y = 0 := by
  have h : (x ᵥ* chir ᵥ* contactAtom U s) ⬝ᵥ y = (x ᵥ* contactAtom U s) ⬝ᵥ (y ᵥ* chir) := by
    rw [Matrix.vecMul_vecMul,chir_contact ha,chir_bilinear]
  rw [hx,hy,Matrix.vecMul_smul,smul_dotProduct,dotProduct_smul,neg_smul] at h
  have z := eq_neg_iff_add_eq_zero.mp h
  rw [← add_smul,← two_mul] at z
  exact (smul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) hc)

#print axioms XuGap.OriginalMeasure.Occupied.chir_inverse
#print axioms XuGap.OriginalMeasure.Occupied.chir_centered
#print axioms XuGap.OriginalMeasure.Occupied.chir_line
#print axioms XuGap.OriginalMeasure.Occupied.chir_contact
#print axioms XuGap.OriginalMeasure.Occupied.chir_bilinear
#print axioms XuGap.OriginalMeasure.Occupied.line_opposite
#print axioms XuGap.OriginalMeasure.Occupied.contact_same

end XuGap.OriginalMeasure.Occupied
