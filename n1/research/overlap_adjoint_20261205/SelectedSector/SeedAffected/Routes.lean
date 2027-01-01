import SeedAffected.Channels

/-! The coarse channel combines the transported vector with one sixth of the linear coarse price per doubled color. The same comparisons serve both terms. -/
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

def via (i : CC C) (j : C) :=
  price X N*faces X.ellc X.cdc i j + direct (shell X) i j

def fine (i : CC C) (j : F) :=
  price X N*chain (fromFine X) (faces X.ell X.cd) i j +
    chain (via X N) (restrict region R.fine) i j

def bond (i : CC C) (j : B) :=
  price X N*chain (fromNoise X) (direct (Real.sqrt X.κ)) i j +
    chain (via X N) (restrict region R.noise) i j

def coarseRow := price X N*(Real.sqrt X.cdc+D.coarse) + shell X
def coarseCol := price X N*(3*(Real.sqrt X.cdc+D.coarse)) + 6*shell X

def fineRow := price X N*(D.total*(Real.sqrt X.cd+N.Cpath)) + coarseRow X R N D*box
def fineCol := price X N*(N.Bfine*(3*(Real.sqrt X.cd+N.Cpath))) + coarseCol X R N D*(J*D.fine)
def bondRow := price X N*(D.total*Real.sqrt X.κ) + coarseRow X R N D*box
def bondCol := price X N*(N.Bnoise*(3*Real.sqrt X.κ)) + coarseCol X R N D*(J*D.noise)

omit [DecidableEq B] [DecidableEq F] in
theorem via_bounds : Bounds (via X N) (coarseRow X R N D) (coarseCol X R N D) := by
  have h := direct_bounds (I := C) (T := Fin 2 × Fin 3) (shell_nonneg X)
  norm_num [Fintype.card_prod] at h
  exact combine (scale (face_bounds X.ellc D.cap D.row D.col) (price_nonneg X N)) h

omit [DecidableEq B] in
theorem fine_bounds : Bounds (fine X R N) (fineRow X R N D) (fineCol X R N D) :=
  combine (scale (compose (fine_channel X R N D)
    (face_bounds X.ell N.finePath N.row N.col)) (price_nonneg X N))
    (compose (via_bounds X R N D) (fine_boxes X R D))

omit [DecidableEq F] in
theorem bond_bounds : Bounds (bond X R N) (bondRow X R N D) (bondCol X R N D) := by
  have h := direct_bounds (I := B) (T := Fin 3) (Real.sqrt_nonneg X.κ)
  norm_num at h
  exact combine (scale (compose (noise_channel X R N D) h) (price_nonneg X N))
    (compose (via_bounds X R N D) (noise_boxes X R D))

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.via
#print axioms XuGap.SeedAffected.fine
#print axioms XuGap.SeedAffected.bond
#print axioms XuGap.SeedAffected.coarseRow
#print axioms XuGap.SeedAffected.coarseCol
#print axioms XuGap.SeedAffected.fineRow
#print axioms XuGap.SeedAffected.fineCol
#print axioms XuGap.SeedAffected.bondRow
#print axioms XuGap.SeedAffected.bondCol
#print axioms XuGap.SeedAffected.via_bounds
#print axioms XuGap.SeedAffected.fine_bounds
#print axioms XuGap.SeedAffected.bond_bounds
