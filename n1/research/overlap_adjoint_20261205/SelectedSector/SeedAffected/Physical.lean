import SeedAffected.Routes

/-! Bound the actual physical fine, noise and coarse components by the corresponding absolute reads, with the comparison required only on the output rows that occur. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualPhysicalRowsBuild851 ActualOwnerMismatchDefectPrice851
  ActualPhysicalCarryPrice851 ActualNativeReserveFromCarry851 SeedReserves
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d r L σ box : ℝ} {J : ℕ} {region : Finset C}
variable (R : Boxes X region box J) (N : Native X f W δ r)
variable (D : Data X R)
variable [DecidableEq F] [DecidableEq B] [DecidableEq C]

omit [Fintype B] [Fintype K] [DecidableEq B] [DecidableEq C] in
theorem physical_fine (i : CC C) :
    read (fromFine X) (fun p => |X.eval.fine p|) i ≤
      read (chain (fromFine X) (faces X.ell X.cd)) (rf X) i := by
  rw [read_chain]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (face_read X.ell X.fineGroup p) (abs_nonneg _)

omit [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem physical_noise (i : CC C) :
    read (fromNoise X) (fun p => |X.eval.noise p|) i ≤
      read (chain (fromNoise X) (direct (Real.sqrt X.κ))) (rn X) i := by
  rw [read_chain]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (noise_read X.noiseGroup p) (abs_nonneg _)

omit [DecidableEq F] [DecidableEq B] [Fintype B] [Fintype K] in
theorem physical_coarse (i : CC C) :
    price X N*|X.eval.coarse i| + shell X*rc X i.1 ≤ read (via X N) (rc X) i := by
  unfold via
  rw [read_add,read_scale,direct_read]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (face_read X.ellc X.coarseGroup i) (price_nonneg X N)) _

omit [DecidableEq F] [DecidableEq B] in
include D in
theorem comparison (i : CC C) (access : ∀ j, via X N i j ≠ 0 → j ∈ region) :
    read (via X N) (rc X) i ≤
      read (chain (via X N) (restrict region R.fine)) (rf X) i +
        read (chain (via X N) (restrict region R.noise)) (rn X) i := by
  rw [read_chain,read_chain]
  unfold read
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases e : via X N i j = 0
  · simp [e]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((via_bounds X R N D).entry i j)
  have h := access j e
  simpa only [rc,restrict,h,if_true] using R.comparison j h

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.physical_fine
#print axioms XuGap.SeedAffected.physical_noise
#print axioms XuGap.SeedAffected.physical_coarse
#print axioms XuGap.SeedAffected.comparison
