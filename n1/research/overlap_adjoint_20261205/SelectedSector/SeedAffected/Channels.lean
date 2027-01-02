import SeedAffected.Data

/-! Split the true M input coordinates before using either bound. The box kernels retain their different fine and noise entry prices. -/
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

def fromFine (i : CC C) (p : FC F) := |X.M (.inl p) i|
def fromNoise (i : CC C) (p : BC B) := |X.M (.inr p) i|

theorem fine_channel : Bounds (fromFine X) D.total N.Bfine := by
  refine ⟨D.pos,N.fine,fun _ _ => abs_nonneg _,?_,fun p => N.fineRows p.1 p.2.1 p.2.2⟩
  intro i
  have e := D.input i
  rw [Fintype.sum_sum_type] at e
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)) e

theorem noise_channel : Bounds (fromNoise X) D.total N.Bnoise := by
  refine ⟨D.pos,N.noise,fun _ _ => abs_nonneg _,?_,fun p => N.noiseRows p.1 p.2⟩
  intro i
  have e := D.input i
  rw [Fintype.sum_sum_type] at e
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)) e

theorem fine_boxes [DecidableEq C] :
    Bounds (restrict region R.fine) box (J*D.fine) :=
  restricted D.boxes D.boxFine R.positive
    (fun q h => le_trans (le_add_of_nonneg_right (Finset.sum_nonneg
      (fun j _ => R.nonneg q j))) (R.cap q h)) D.fineEntry R.reusedF

theorem noise_boxes [DecidableEq C] :
    Bounds (restrict region R.noise) box (J*D.noise) :=
  restricted D.boxes D.boxNoise R.nonneg
    (fun q h => le_trans (le_add_of_nonneg_left (Finset.sum_nonneg
      (fun j _ => R.positive q j))) (R.cap q h)) D.noiseEntry R.reusedB

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.fromFine
#print axioms XuGap.SeedAffected.fromNoise
#print axioms XuGap.SeedAffected.fine_channel
#print axioms XuGap.SeedAffected.noise_channel
#print axioms XuGap.SeedAffected.fine_boxes
#print axioms XuGap.SeedAffected.noise_boxes
