import SeedReserves.Cover

/-! The physical comparison (10.5) is used at its actual coarse index. The weights keep multiplicity of repeated noise reads on small tori. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualNativeOwnerRawReserve851 ActualNativeNoiseReserve851 ActualOwnerFineAbsorption851
  ActualCompleteFineReserve851 ActualFailedSelectorWitnessPrice851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n := n) (m := m) (F := F) (B := B) (C := C) (K := K))
    {f W δ u c a b d : ℝ}
variable (Af : Finset F) (Ab : Finset B) (Ac : Finset C) {box : ℝ} {J : ℕ}

structure Boxes (region : Finset C) (box : ℝ) (J : ℕ) where
  fine : C → F → ℝ
  noise : C → B → ℝ
  positive : ∀ q i, 0 ≤ fine q i
  nonneg : ∀ q i, 0 ≤ noise q i
  cap : ∀ q ∈ region, (∑ i, fine q i) + (∑ j, noise q j) ≤ box
  comparison : ∀ q ∈ region,
    rc X q ≤ (∑ i, fine q i*rf X i) + (∑ i, noise q i*rn X i)
  reusedF : ∀ i, (region.filter (fun q => fine q i ≠ 0)).card ≤ J
  reusedB : ∀ i, (region.filter (fun q => noise q i ≠ 0)).card ≤ J

variable {region : Finset C} (R : Boxes X region box J)

theorem rows {I : Type} [Fintype I] {w v : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≠ 0 → v i ≤ u) :
    (∑ i, w i*v i) ≤ (∑ i, w i)*u := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases e : w i = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_left (h i e) (hw i)

omit [Fintype C] [Fintype K] in
theorem witness (hu : 0 ≤ u) (hδ : box*u ≤ δ) {q : C} (hq : q ∈ region)
    (h : δ < rc X q) :
    (∃ i, R.fine q i ≠ 0 ∧ u < rf X i) ∨ (∃ j, R.noise q j ≠ 0 ∧ u < rn X j) := by
  by_contra! e
  have h₁ := rows (R.positive q) e.1
  have h₂ := rows (R.nonneg q) e.2
  have h₃ := mul_le_mul_of_nonneg_right (R.cap q hq) hu
  rw [add_mul] at h₃
  exact h.not_ge ((R.comparison q hq).trans ((add_le_add h₁ h₂).trans (h₃.trans hδ)))

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.Boxes
#print axioms XuGap.SeedReserves.rows
#print axioms XuGap.SeedReserves.witness
