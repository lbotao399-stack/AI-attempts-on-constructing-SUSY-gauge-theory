import XuGap.WardTaperLetter

/-!
# Comparison of two undivided ordered Pfaffians with all contact pairs
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n]
attribute [local instance] slot_nonzero

def profilePf (a : Slot n → ℝ) (U : Config n) :=
  pfaffianOrdered (slotCount n) (orderedMatrix (deform U a))

variable {a h : Slot n → ℝ} {U V : Config n} {β : ℝ}

theorem profile_sq (hu : gaugeDensity β U ≠ 0) (ha : paired a) :
    profilePf a U ^ 2 = (deform U a).det := by
  have hs : Skew (orderedMatrix (deform U a)) := by
    intro i j
    exact congrFun (congrFun (deform_skew hu ha) ((slotOrder n).symm i)) ((slotOrder n).symm j)
  rw [profilePf,XuGap.WardGram.pfaffian_square _ (slot_even _) hs,order_det]

theorem profile_norm (hu : gaugeDensity β U ≠ 0) (ha : paired a) :
    ‖profilePf a U‖ = native a U := by
  rw [native,amplitude,← Real.sqrt_sq (norm_nonneg (profilePf a U)),← norm_pow,
    profile_sq hu ha,deform_det,norm_mul,charge_norm,one_mul]

theorem profile_compare (hu : gaugeDensity β U ≠ 0) (hv : gaugeDensity β V ≠ 0)
    (ha : paired a) (hp : paired h) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) :
    ‖profilePf a U‖ ≤ Real.exp (expense (relative a h (overlap U-overlap V)) (diag h) / 4) *
      ‖profilePf (advance a h) V‖ := by
  rw [profile_norm hu ha,profile_norm hv (paired_advance ha hp)]
  exact native_signed hv a0 a1 hh

theorem profile_quadratic (hu : gaugeDensity β U ≠ 0) (hv : gaugeDensity β V ≠ 0)
    (ha : paired a) (hp : paired h) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) :
    ‖profilePf a U‖ ≤
      Real.exp (((∑ i, h i^2) + 3 * XuGap.WardGram.energy
        (relative a h (overlap U-overlap V))) / 4) * ‖profilePf (advance a h) V‖ := by
  rw [profile_norm hu ha,profile_norm hv (paired_advance ha hp)]
  exact native_unsigned hv a0 a1 hh h1

#print axioms XuGap.WardTaper.profilePf
#print axioms XuGap.WardTaper.profile_sq
#print axioms XuGap.WardTaper.profile_norm
#print axioms XuGap.WardTaper.profile_compare
#print axioms XuGap.WardTaper.profile_quadratic

end XuGap.WardTaper
