import CanonicalBlocks.Family
import CanonicalBlocks.Recovery

/-! Keeping the original carrier list suffices for the location of every surviving slot. No new support predicate after a deletion is needed. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths SignedRows RetainedPaths
open OccupiedCover ActualStoredFaceSelectorPrice851 ActualNativeFaceSelectorBall851
variable {F Ω I : Type} [Fintype F] [DecidableEq F] {N m a : ℕ} [NeZero m]
    {h r η ηr ηf : ℝ}
    (xs : I → Raw F (Site m)) (e : Fin N ≃ ActualSlots F)
    (c : Ω → I → ℂ) (root : I → Site m) (old : I → Finset (Site m))
    (site : F → Site m) (valid : ∀ i, (xs i).valid site)

variable (X : F → ActualFiniteSU2OverlapU01.Site m)
    (ready : ∀ i, (xs i).valid (anchor ∘ X))
    (pre : ∀ i, located (anchor ∘ slotSite X) (xs i).incoming)
    (cover : ∀ i, ∀ v ∈ (xs i).fixed, v ⊆ old i)

omit [Fintype F] [NeZero m] in
include ready pre cover in
theorem keys_at (t : branches xs) (j : Fin (degree xs t)) :
    anchor ((slotSite X ∘ e) (keys xs e t j)) ∈ old t.1 := by
  obtain ⟨v,read,regions,loc⟩ := (xs t.1).regions (anchor ∘ X) (ready t.1)
    (anchor ∘ slotSite X) (pre t.1) (mode_anchor X) t.2
  let key := (xs t.1).key t.2
  have h : key j ∈ v.flatMap Prod.fst := by
    rw [← read]
    exact List.mem_map_of_mem (List.mem_finRange j)
  obtain ⟨b,hb,hi⟩ := List.mem_flatMap.mp h
  have hc := cover t.1 b.2 (by rw [← regions]; exact List.mem_map_of_mem hb)
  have eq : e (keys xs e t j) = key j := target e key j
  rw [Function.comp_apply,eq]
  exact hc ((loc b hb).2 _ hi)

omit [Fintype F] [NeZero m] in
theorem coefficient_measurable [MeasurableSpace Ω] (h : ℝ)
    (hc : ∀ i, Measurable (fun z => c z i)) (t : branches xs) :
    Measurable (fun z => coefficient xs c h z t) :=
  (hc t.1).mul measurable_const

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.keys_at
#print axioms XuGap.CanonicalBlocks.coefficient_measurable
