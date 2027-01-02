import CanonicalBlocks.Branch
import CanonicalBlocks.Prefix
import CanonicalBlocks.Cost

/-! Each surviving branch pays its actual degree. The original output has one common weight, including the scalar contact branches. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open GroupedPaths
variable {F S : Type} [DecidableEq F] (j : F × Bool ↪ S)
    (p : List S) (hp : p.Nodup) (awayFrom : ∀ i ∈ p, ∀ t, i ≠ j t)
    (w : List (F × Bool))
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851

variable {Y : Type} [LinearOrder Y] [Fintype Y]
    [DecidableEq S] (a : Matrix S Y ℂ) (c d : Matrix S S ℂ)
    (K : comparison c d j) (pref : ∀ z ∈ p, ∀ t, c z t = d z t)

include K pref in
theorem weighted_read {h : ℝ} (hh : 0 < h) (y : Finset Y) :
    (h:ℂ)^y.card *
      actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c (p ++ w.map j) y =
    ∑ i : branch w, multiplier j p w h i *
      wordRead a d (branchKey j p hp awayFrom w i) h y := by
  rw [prefix_read K p pref w,positional_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multiplier,mul_assoc,branchKey,weighted_word _ _ _ _ _ hh,mul_left_comm]
  rfl

omit [DecidableEq S] in
theorem weighted_mass {h : ℝ} (hh : 0 ≤ h) (r : ℝ) :
    (∑ i : branch w, ‖multiplier j p w h i‖ * r^(surviving j p w i).length) =
      (h*r)^p.length * mass (h*r) (reduce w) := by
  rw [mass,positional_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multiplier_norm j p w hh,retained_length,price,mul_assoc,← mul_pow,pow_add,mul_left_comm]

omit [DecidableEq S] in
theorem sharp_weight {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (∑ i : branch w, ‖multiplier j p w h i‖ * r^(surviving j p w i).length) ≤
      (h*r)^p.length * (max 1 (Real.sqrt ((h*r)^2+1/2)))^w.length := by
  rw [weighted_mass j p w hh]
  exact mul_le_mul_of_nonneg_left (sharp_cost (mul_nonneg hh hr) w)
    (pow_nonneg (mul_nonneg hh hr) _)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.weighted_read
#print axioms XuGap.CanonicalBlocks.weighted_mass
#print axioms XuGap.CanonicalBlocks.sharp_weight
