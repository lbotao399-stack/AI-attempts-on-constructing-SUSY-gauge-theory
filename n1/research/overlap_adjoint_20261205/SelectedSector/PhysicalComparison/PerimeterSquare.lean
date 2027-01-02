import PhysicalComparison.Perimeter

/-! Apply the exact physical occurrence count to the square, keeping the four terms before any coincident-key identification. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01
open PatchGap (Plaquette)
open FrameComparison (boundary)
variable {m : ℕ} [NeZero m]

theorem doubled (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]

theorem around_sq (v : Link m → ℝ) (q : Plaquette m) :
    perimeter v q ^ 2 ≤ 4 * perimeter (fun e => v e ^ 2) q := by
  unfold perimeter boundary
  refine (doubled _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (doubled _ _) (doubled _ _))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_)
  ring

theorem noise_sq (v : Link m → ℝ) :
    ∑ q, perimeter v q ^ 2 ≤ 24 * ∑ e, v e ^ 2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun q _ => around_sq v q)).trans ?_
  rw [← Finset.mul_sum,counted]
  exact le_of_eq (by ring)

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.doubled
#print axioms XuGap.PhysicalComparison.around_sq
#print axioms XuGap.PhysicalComparison.noise_sq
