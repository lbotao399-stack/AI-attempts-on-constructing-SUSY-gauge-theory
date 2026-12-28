import XuGap.FlatPolar
import XuGap.FlatKernel
import XuGap.VacuumSign

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# No massless flat zero mode in the original half-overlap
-/

open Matrix

theorem minus_one_star {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hu : star A * A = 1)
    (v : I → ℂ) (h : A *ᵥ v = -v) :
    star A *ᵥ v = -v := by
  have k := congrArg (fun w => star A *ᵥ w) h
  simp only [mulVec_mulVec,hu,one_mulVec,mulVec_neg] at k
  simpa only [neg_neg] using congrArg Neg.neg k.symm

variable {n : ℕ} [NeZero n] (β : ℝ) (e : Even n) (ha : gaugeDensity β (1:Config n) ≠ 0)
include e ha

theorem free_overlap_kernel (v : Slot n → ℂ) (hv : overlap 1 *ᵥ v = 0) : v = 0 := by
  rw [overlap,smul_mulVec_assoc,smul_eq_zero] at hv
  have h := hv.resolve_left (by norm_num)
  rw [add_mulVec,one_mulVec,← neg_eq_iff_add_eq_zero] at h
  have h' := minus_one_star _ (unitary_factor β 1 ha) v h.symm
  rw [Matrix.star_mul,chir_star,polarity_star β _ ha,polar_right,← mulVec_mulVec] at h'
  rw [polar_left,← mulVec_mulVec] at h
  have t := flat_kernel e (radial 1 *ᵥ v) (h.symm.trans h'.symm)
  rw [t,mulVec_zero,neg_eq_zero] at h
  exact h

theorem free_overlap_unit : IsUnit (overlap (1:Config n)) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,h⟩
  exact hv (free_overlap_kernel β e ha v h)

theorem free_massless_positive : 0 < (vacuum (1:Config n) masslessTuning).re := by
  have hz : vacuum (1:Config n) masslessTuning ≠ 0 := by
    rw [vacuum_detects_unit β _ _ e ha,massive_zero]
    exact free_overlap_unit β e ha
  apply lt_of_le_of_ne (vacuum_nonnegative β 1 e ha _ (le_refl 0))
  intro t
  apply hz
  unfold masslessTuning
  rw [← Complex.conj_eq_iff_re.mp (vacuum_real β _ _ e ha),← t,Complex.ofReal_zero]

#print axioms XuGap.OriginalMeasure.minus_one_star
#print axioms XuGap.OriginalMeasure.free_overlap_kernel
#print axioms XuGap.OriginalMeasure.free_overlap_unit
#print axioms XuGap.OriginalMeasure.free_massless_positive

end XuGap.OriginalMeasure
