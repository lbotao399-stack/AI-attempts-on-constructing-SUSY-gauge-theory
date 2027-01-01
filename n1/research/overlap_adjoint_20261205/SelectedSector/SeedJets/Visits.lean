import SeedJets.Required

/-! Locate the imposed tests relative to the fixed sector, not to a newly recomputed flag geometry at moving output fields. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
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
open Filter Topology WickJets
open FrozenLog (Profile)
open ActualNativeCurvatureChord851 (chord)
variable (χ : Profile) {c D W : ℝ} {A : Config (l*m)} {Q : Config m}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {U : Config m}

def near (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ) (fine : Finset (Plaquette (l*m)))
    (block : Finset (Link m)) (r : ℝ) (s : Finset (ActualNativeFaceSelectorBall851.Site m)) :=
  ∃ x ∈ s, ∃ y ∈ TreeSlice.locations l V δ fine block, dist x y ≤ r

def visits (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ) (fine : Finset (Plaquette (l*m)))
    (block : Finset (Link m)) (reg : Finset (Link (l*m))) (r : ℝ) (i : Profiles l m reg) :=
  near l V δ fine block ((kind i).radius*r) (stencils l m reg i)

theorem selected_fine (hr : 0 ≤ r) (p : Plaquette (l*m)) (hp : p ∈ fine) :
    visits l V δ fine block reg r (.inl p) := by
  have hx : anchor (cell l m (AxialCopies.center l) p.1) ∈ corners l m p :=
    Finset.mem_image_of_mem _ (by simp [incident])
  refine ⟨_,hx,_,TreeSlice.fine_base hp,?_⟩
  rw [dist_self]
  change 0 ≤ 300*r
  positivity

theorem selected_noise (hr : 0 ≤ r) (b : Link m) (hb : b ∈ block) :
    visits l V δ fine block reg r (.inr (.inl b)) := by
  refine ⟨anchor b.1,Finset.mem_insert_self _ _,_,TreeSlice.block_base hb,?_⟩
  rw [dist_self]
  change 0 ≤ 300*r
  positivity

theorem nearby (i : Profiles l m reg) :
    visits l V δ fine block reg r i ↔
      i ∈ originalFullMandatoryAll851 (sites l V δ fine block) r kind (stencils l m reg) := by
  classical
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨s,hs⟩ := (location_iff _).mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,x,hx,y,hs,h⟩
  intro e
  obtain ⟨s,x,hx,y,hy,h⟩ := (Finset.mem_filter.mp e).2
  exact ⟨x,hx,y,(location_iff _).mpr ⟨s,hy⟩,h⟩

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.near
#print axioms XuGap.SeedJets.visits
#print axioms XuGap.SeedJets.selected_fine
#print axioms XuGap.SeedJets.selected_noise
#print axioms XuGap.SeedJets.nearby
