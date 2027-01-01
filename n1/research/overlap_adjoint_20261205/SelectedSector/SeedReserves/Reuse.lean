import SeedReserves.Boxes

/-! Third-range coarse rows are witnessed by genuine very large inputs in the assigned component. Summing over the input fibers charges their comparison-box overlap only once. -/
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
variable {region : Finset C} (R : Boxes X region box J)

structure Contains (u : ℝ) : Prop where
  coarse : Ac ⊆ region
  fine : ∀ q ∈ Ac, ∀ i, R.fine q i ≠ 0 → u < rf X i → i ∈ Af
  noise : ∀ q ∈ Ac, ∀ j, R.noise q j ≠ 0 → u < rn X j → j ∈ Ab

omit [Fintype C] [Fintype K] in
theorem third (hu : 0 ≤ u) (hδ : box*u ≤ δ) (links : Contains X Af Ab Ac R u) :
    (above Ac (rc X) δ).card ≤ J*many X Af Ab u := by
  classical
  let f := fun i => region.filter (fun q => R.fine q i ≠ 0)
  let b := fun j => region.filter (fun q => R.noise q j ≠ 0)
  have inc : above Ac (rc X) δ ⊆
      (above Af (rf X) u).biUnion f ∪ (above Ab (rn X) u).biUnion b := by
    intro q hq
    obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
    have hr := links.coarse hq
    rcases witness X R hu hδ hr h with ⟨i,hi,he⟩|⟨j,hj,he⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_filter.mpr ⟨links.fine q hq i hi he,he⟩,Finset.mem_filter.mpr ⟨hr,hi⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_filter.mpr ⟨links.noise q hq j hj he,he⟩,Finset.mem_filter.mpr ⟨hr,hj⟩⟩)
  rw [many,Nat.mul_add]
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (union fun i _ => R.reusedF i) (union fun j _ => R.reusedB j)))

omit [Fintype C] [Fintype K] in
theorem flags (hu : 0 ≤ u) (hδ : box*u ≤ δ) (links : Contains X Af Ab Ac R u) :
    (above Ac (rc X) X.tc).card ≤ (between Ac (rc X) X.tc δ).card + J*many X Af Ab u := by
  classical
  have inc : above Ac (rc X) X.tc ⊆ between Ac (rc X) X.tc δ ∪ above Ac (rc X) δ := by
    intro i hi
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hi
    rcases le_or_gt (rc X i) δ with hd|hd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,h',hd⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hd⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (third X Af Ab Ac R hu hδ links) _))

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.Contains
#print axioms XuGap.SeedReserves.third
#print axioms XuGap.SeedReserves.flags
