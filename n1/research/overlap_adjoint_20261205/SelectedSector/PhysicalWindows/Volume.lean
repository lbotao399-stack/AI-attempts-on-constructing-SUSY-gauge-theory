import PhysicalWindows.Moments

/-! The exponential sum required by the column estimates is bounded on every admitted period at the same positive exponent. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

variable {α : ℝ} (ha : 0 < α)

theorem shell_bound (x : Site m) (b : ℕ) :
    ((shell l m o x b).card : ℝ) ≤ 16*((l:ℝ)^4*4*3) * ((b:ℝ)+1)^4 := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (shell_size (l := l) o x b)
  push_cast at h
  have p : (2*(b:ℝ)+1)^4 ≤ (2*((b:ℝ)+1))^4 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  refine h.trans ((mul_le_mul_of_nonneg_right p (by positivity)).trans_eq ?_)
  ring

include ha in
theorem volume (i : Coordinate (l*m)) :
    ∑ j, Real.exp (-α*distance l m o i j) ≤ total l α := by
  let x := cell l m o i
  let d := fun j => nativeSupDist x (cell l m o j)
  have s := (moment_sum ha 4).sum_le_tsum (Finset.univ.image d) (fun _ _ => by positivity)
  unfold distance
  rw [shells (l := l) o x (fun b => Real.exp (-α*b))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s (show 0 ≤ 16*((l:ℝ)^4*4*3) by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_bound o x b) (Real.exp_nonneg _)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.shell_bound
#print axioms XuGap.PhysicalWindows.volume
