import SeedBudget.Numerics

/-! All typed fine and noise seeds and all actual output flags. Coincident locations are retained in the count even when their incident-site images coincide. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}

abbrev Seeds (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m)) :=
  ↥fine ⊕ ↥block ⊕ ↥(bad V δ)

def corners (l m : ℕ) [NeZero l] [NeZero m] (p : Plaquette (l*m)) :=
  (incident p.1 p.2.1.1 p.2.1.2).image (fun x => anchor (cell l m (center l) x))

def sites (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m)) :
    Seeds l V δ fine block → Finset (ActualNativeFaceSelectorBall851.Site m)
  | .inl p => corners l m p.val
  | .inr (.inl b) => locations (.inr b.val)
  | .inr (.inr x) => {x.val}

theorem seed_count : Fintype.card (Seeds l V δ fine block) =
    fine.card + (block.card + (bad V δ).card) := by
  simp only [Seeds,Fintype.card_sum,Fintype.card_coe]

theorem four (s : Seeds l V δ fine block) :
    (sites l V δ fine block s).card ≤ 4 := by
  rcases s with p | b | x
  · exact Finset.card_image_le.trans Finset.card_le_four
  · exact Finset.card_le_two.trans (by decide)
  simp [sites]

theorem location_iff (x : ActualNativeFaceSelectorBall851.Site m) :
    x ∈ TreeSlice.locations l V δ fine block ↔
      ∃ i, x ∈ sites l V δ fine block i := by
  simp only [TreeSlice.locations,Finset.mem_union,Finset.mem_biUnion]
  constructor
  · rintro ((hx|⟨p,hp,hx⟩)|⟨b,hb,hx⟩)
    · exact ⟨.inr (.inr ⟨x,hx⟩),Finset.mem_singleton_self _⟩
    · exact ⟨.inl ⟨p,hp⟩,hx⟩
    exact ⟨.inr (.inl ⟨b,hb⟩),hx⟩
  rintro ⟨p|b|y,hx⟩
  · exact .inl (.inr ⟨p.val,p.property,hx⟩)
  · exact .inr ⟨b.val,b.property,hx⟩
  have e : x = y.val := Finset.mem_singleton.mp hx
  exact .inl (.inl (e.symm ▸ y.property))

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Seeds
#print axioms XuGap.SeedBudget.corners
#print axioms XuGap.SeedBudget.sites
#print axioms XuGap.SeedBudget.seed_count
#print axioms XuGap.SeedBudget.four
#print axioms XuGap.SeedBudget.location_iff
