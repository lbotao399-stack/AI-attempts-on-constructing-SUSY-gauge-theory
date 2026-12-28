import XuGap.ProjectedInverse

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The exact multiplier on a centered positive height

At squared height s the squared gain is 1/s − 1, including the
disappearance at s = 1.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β s : ℝ}

theorem adjoint_inverse (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    star (inverseAtom U s) = (s:ℂ)⁻¹ • (atom U s * overlap U) := by
  rw [inverseAtom,star_smul,star_mul,star_star,atom_adjoint ha,atom_overlap ha,
    Complex.star_def,map_inv₀,Complex.conj_ofReal]

theorem inverse_gram (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    inverseAtom U s * star (inverseAtom U s) = (s:ℂ)⁻¹ • atom U s := by
  rw [adjoint_inverse ha,Algebra.mul_smul_comm,← mul_assoc,inverse_project ha,inverse_exact ha hs]

theorem inverse_sum (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    inverseAtom U s + star (inverseAtom U s) = atom U s + atom U s := by
  rw [adjoint_inverse ha,inverseAtom,← smul_add,← mul_add,add_comm (star (overlap U)),
    singular_sum ha,mul_add,(atom_fibre ha s).left,smul_add,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hs)]

theorem centered_adjoint (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    star (centeredAtom U s) = -centeredAtom U s := by
  have a := inverse_sum ha hs
  rw [centeredAtom,star_sub,atom_adjoint ha,neg_sub,sub_eq_sub_iff_add_eq_add]
  exact (add_comm _ _).trans a

theorem centered_gram (ha : gaugeDensity β U ≠ 0) (hs : s ≠ 0) :
    centeredAtom U s * star (centeredAtom U s) = (s:ℂ)⁻¹ • atom U s - atom U s := by
  have h : atom U s * star (inverseAtom U s) = star (inverseAtom U s) := by
    simpa only [star_mul,atom_adjoint ha] using congrArg star (inverse_project ha s)
  rw [centeredAtom,star_sub,atom_adjoint ha,sub_mul,mul_sub,mul_sub,inverse_gram ha hs,
    inverse_project ha,h,(atom_fibre ha s).sq]
  have a := inverse_sum ha hs
  rw [show star (inverseAtom U s) = atom U s + atom U s - inverseAtom U s by
    rw [← a,add_sub_cancel_left]]
  abel

#print axioms XuGap.OriginalMeasure.Occupied.adjoint_inverse
#print axioms XuGap.OriginalMeasure.Occupied.inverse_gram
#print axioms XuGap.OriginalMeasure.Occupied.inverse_sum
#print axioms XuGap.OriginalMeasure.Occupied.centered_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.centered_gram

end XuGap.OriginalMeasure.Occupied
