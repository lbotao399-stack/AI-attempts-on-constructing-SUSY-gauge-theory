import RatioSupport.Numeric

/-! The prescribed site need not be the projection of a live coordinate. Sum all fine links and colors, then restrict to the injection. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 PhysicalWindows
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index) {α : ℝ} (ha : 0 < α)

include ha in
theorem torus (l : ℕ) [NeZero l] (x : Site m) :
    ∑ j : Coordinate (l*m), Real.exp (-α*nativeSupDist x (cell l m o j)) ≤ total l α := by
  let d := fun j => nativeSupDist x (cell l m o j)
  have s := (moment_sum ha 4).sum_le_tsum (Finset.univ.image d) (fun _ _ => by positivity)
  rw [shells (l := l) o x (fun b => Real.exp (-α*b))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s (show 0 ≤ 16*((l:ℝ)^4*4*3) by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_bound o x b) (Real.exp_nonneg _)

include ha in
theorem injection {I : Type} [Fintype I] (x : Site m) (loc : I ↪ Coordinate (l*m)) :
    ∑ i, Real.exp (-α*nativeSupDist x (cell l m o (loc i))) ≤ total l α := by
  let f := fun i => Real.exp (-α*nativeSupDist x (cell l m o i))
  have w : (∑ j ∈ Finset.univ.map loc, f j) ≤ ∑ j, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.exp_nonneg _)
  rw [Finset.sum_map] at w
  exact w.trans (torus o ha l x)

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.torus
#print axioms XuGap.RatioSupport.injection
