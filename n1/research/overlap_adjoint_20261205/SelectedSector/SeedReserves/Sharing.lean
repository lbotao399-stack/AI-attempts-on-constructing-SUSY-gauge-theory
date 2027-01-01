import SeedReserves.Reuse

/-! Map each original typed seed into the assigned physical rows. A coarse plaquette can witness at most its four actual incident sites. -/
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
variable {P N Y I : Type} [DecidableEq Y] (seeds : Finset I)

structure Witnesses (P N Y : Type) (f W : ℝ) where
  name : I → P ⊕ N ⊕ Y
  label : Set.InjOn name seeds
  fine : F → P
  bond : B → N
  flag : C → Finset Y
  corners : ∀ q, (flag q).card ≤ 4
  paid : ∀ i ∈ seeds, (∃ p ∈ Af, f*X.t ≤ rf X p ∧ name i = .inl (fine p)) ∨
    (∃ j ∈ Ab, W*X.t ≤ rn X j ∧ name i = .inr (.inl (bond j))) ∨
    ∃ q ∈ Ac, X.tc < rc X q ∧ ∃ y ∈ flag q, name i = .inr (.inr y)

omit [Fintype C] [Fintype K] in
theorem sharing (A : Witnesses X Af Ab Ac seeds P N Y f W)
    (hu : 0 ≤ u) (hδ : box*u ≤ δ) (links : Contains X Af Ab Ac R u) :
    seeds.card ≤ count X Af Ab Ac f W δ + 4*J*many X Af Ab u := by
  have e := cover A.name seeds A.label A.fine A.bond A.flag
    (paid Af (rf X) (f*X.t)) (paid Ab (rn X) (W*X.t)) (above Ac (rc X) X.tc)
    (by
      intro i hi
      rcases A.paid i hi with ⟨p,hp,hv,h⟩|⟨b,hb,hv,h⟩|⟨q,hq,hv,h⟩
      · exact Or.inl ⟨p,Finset.mem_filter.mpr ⟨hp,hv⟩,h⟩
      · exact Or.inr (Or.inl ⟨b,Finset.mem_filter.mpr ⟨hb,hv⟩,h⟩)
      exact Or.inr (Or.inr ⟨q,Finset.mem_filter.mpr ⟨hq,hv⟩,h⟩)) A.corners
  refine e.trans ?_
  rw [count,mul_assoc 4 J,add_assoc _ (4 * _),← mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (flags X Af Ab Ac R hu hδ links)) _

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.Witnesses
#print axioms XuGap.SeedReserves.sharing
