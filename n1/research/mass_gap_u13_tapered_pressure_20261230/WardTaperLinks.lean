import XuGap.WardTaperSchur
import XuGap.WardTaperUniform

/-!
# Actual Pfaffian cost from individual displaced links
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ} {U V : Config n}
variable {E : Type*} [Fintype E] {J : Slot n → E → ℝ} {C : ℝ}
  {d : E → ℝ} {a h : Slot n → ℝ}

def kernelCost (a h : Slot n → ℝ) (J : Slot n → E → ℝ) (d : E → ℝ) (C : ℝ) :=
  ((∑ i, h i ^ 2) + 3 * (C * ∑ e, (d e * column J (fun i => (1-a i)/h i) e) ^ 2)) / 4

theorem profile_links (hu : gaugeDensity β U ≠ 0) (hv : gaugeDensity β V ≠ 0)
    (ha : paired a) (hp : paired h) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1)
    (hj : ∀ i e, 0 ≤ J i e) (hc : ∀ i j, ∑ e, J i e * J j e ≤ C)
    (hx : ∀ i j, ‖(overlap U-overlap V) i j‖ ≤ ∑ e, J i e * J j e * d e) :
    ‖profilePf a U‖ ≤ Real.exp (kernelCost a h J d C) * ‖profilePf (advance a h) V‖ := by
  refine (profile_quadratic hu hv ha hp a0 a1 hh h1).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  unfold kernelCost
  exact div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (weighted_relative hj hc hx a1 hh) (by norm_num : (0:ℝ) ≤ 3)) _) (by norm_num)

#print axioms XuGap.WardTaper.kernelCost
#print axioms XuGap.WardTaper.profile_links

end XuGap.WardTaper
