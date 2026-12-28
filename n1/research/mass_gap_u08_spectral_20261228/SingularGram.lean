import XuGap.ComplementForm

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The actual squared singular operator

On the support of the original gauge density, the Hermitian
half-overlap square is both Gram matrices. The equalities use the
two original reflections, including the half in D.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

def singularGram (U : Config n) := hermD U * hermD U

theorem recover_overlap (U : Config n) : chir * hermD U = overlap U := by
  rw [hermD,← mul_assoc,chir_sq,one_mul]

theorem singular_chir (ha : gaugeDensity β U ≠ 0) :
    singularGram U * chir = chir * singularGram U := by
  have a := (actual_axial U β ha).anti
  have q : hermD U * hermD U * axialQ U = axialQ U * (hermD U * hermD U) := by
    rw [mul_assoc,a,mul_neg,← mul_assoc,a,neg_mul,neg_neg,mul_assoc]
  rw [split_chir,mul_sub,sub_mul,mul_assoc (hermD U) (hermD U) (hermD U)] at q
  exact sub_left_inj.mp q

theorem singular_comm (ha : gaugeDensity β U ≠ 0) :
    singularGram U * overlap U = overlap U * singularGram U := by
  rw [← recover_overlap U,← mul_assoc,singular_chir ha,mul_assoc,mul_assoc]
  exact congrArg (chir * ·) (mul_assoc _ _ _)

theorem overlap_adjoint (ha : gaugeDensity β U ≠ 0) :
    star (overlap U) = hermD U * chir := by
  rw [← recover_overlap U,star_mul,(actual_axial U β ha).herm,chir_star]

theorem singular_left (ha : gaugeDensity β U ≠ 0) :
    star (overlap U) * overlap U = singularGram U := by
  rw [overlap_adjoint ha,mul_assoc,← hermD,singularGram]

theorem singular_right (ha : gaugeDensity β U ≠ 0) :
    overlap U * star (overlap U) = singularGram U := by
  rw [overlap_adjoint ha,← recover_overlap U,← mul_assoc,mul_assoc chir,← singularGram,
    ← singular_chir ha,mul_assoc,chir_sq,mul_one]

theorem singular_star (ha : gaugeDensity β U ≠ 0) :
    star (singularGram U) = singularGram U := by
  rw [singularGram,star_mul,(actual_axial U β ha).herm]

theorem singular_sum (ha : gaugeDensity β U ≠ 0) :
    overlap U + star (overlap U) = singularGram U + singularGram U := by
  rw [overlap_adjoint ha,← recover_overlap U]
  exact hermitian_GW U β ha

theorem singular_charge (ha : gaugeDensity β U ≠ 0) :
    (singularGram U)ᵀ * charge = charge * singularGram U := by
  have hf := fixed_mass β U masslessTuning ha
  rw [massive_zero,← hermD] at hf
  have t := transpose_J _ (actual_axial U β ha).herm hf
  have g : (singularGram U)ᵀ * -liftSpin spinJ = -liftSpin spinJ * singularGram U := by
    rw [singularGram,Matrix.transpose_mul,mul_assoc,t,← mul_assoc,t,mul_assoc]
  rw [charge_factor,← mul_assoc,g,mul_assoc,singular_chir ha,mul_assoc]

#print axioms XuGap.OriginalMeasure.Occupied.recover_overlap
#print axioms XuGap.OriginalMeasure.Occupied.singular_chir
#print axioms XuGap.OriginalMeasure.Occupied.singular_comm
#print axioms XuGap.OriginalMeasure.Occupied.overlap_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.singular_left
#print axioms XuGap.OriginalMeasure.Occupied.singular_right
#print axioms XuGap.OriginalMeasure.Occupied.singular_star
#print axioms XuGap.OriginalMeasure.Occupied.singular_sum
#print axioms XuGap.OriginalMeasure.Occupied.singular_charge

end XuGap.OriginalMeasure.Occupied
