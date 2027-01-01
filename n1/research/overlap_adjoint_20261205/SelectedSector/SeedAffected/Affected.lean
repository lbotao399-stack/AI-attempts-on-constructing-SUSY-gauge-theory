import SeedAffected.Doubled

/-! The joint affected-row estimate retains the pre-L fine column price and the separate noise column price. -/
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
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C)

structure Covered : Prop where
  access : ∀ q ∈ Ac, Access X N q region
  fine : Assigned (doubled Ac) Af (fine X R N) (rf X) X.t
  noise : Assigned (doubled Ac) Ab (bond X R N) (rn X) (2*(W*X.t))

theorem cost (h : SeedAnnulus.Caps X L) (ht : X.t ≤ 1)
    (hw : 0 < W) (cover : Covered X R N Af Ab Ac)
    (hf : fineCol X R N D ≤ b) (hn : bondCol X R N D ≤ d) :
    lossOwner X Ac δ ≤ charge X Af Ab W b d + perAnchor X R N D L*X.t^2*Ac.card := by
  have e := anchors X R N D Ac (δ := δ) h ht cover.access
  have ht' := h.time.le
  have y := charge_rows (x := rf X) (fine_bounds X R N D) ht'
    (fun _ => Real.sqrt_nonneg _) cover.fine
  have z := charge_rows (x := rn X) (bond_bounds X R N D) (by positivity)
    (fun _ => Real.sqrt_nonneg _) cover.noise
  have yp := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ mass Af (rf X) X.t from Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have zp := mul_le_mul_of_nonneg_right hn
    (show 0 ≤ mass Ab (rn X) (2*(W*X.t)) from Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  unfold routed at e
  rw [Finset.sum_add_distrib] at e
  rw [cardinal] at y z
  unfold charge perAnchor
  linarith only [e,mul_le_mul_of_nonneg_left (add_le_add y z) ht',
    mul_le_mul_of_nonneg_left (add_le_add yp zp) ht']

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.Covered
#print axioms XuGap.SeedAffected.cost
