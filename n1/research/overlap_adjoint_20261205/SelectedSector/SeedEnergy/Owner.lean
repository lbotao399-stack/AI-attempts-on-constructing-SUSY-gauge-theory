import SeedAffected.Actual

/-! An actual inner assignment checks a site up to distance two radii away. Any seed found there belongs to this same 20r connected component. -/
namespace XuGap.SeedEnergy
noncomputable section
open scoped BigOperators

open SeedBudget NativeSchwartz ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (nativeSupDist faceDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V U Q : Config m} {δ r t D W c : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)} {A₀ : Config (l*m)}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualInnerOwnerRefinement851 ActualOwnerEnergyBinding851
variable {o : ActualInnerComponent (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 3 ≤ r)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)

local notation "S" => sites l V δ fine block
variable (hx : actualInnerMask (sites l V δ fine block) r o x = true)

include hx hr in
theorem observed {y : ActualNativeFaceSelectorBall851.Site m} (h : dist x y ≤ 2*r)
    (P : Finset (ActualNativeFaceSelectorBall851.Site m)) (hy : y ∈ P) :
    SeedJets.near l V δ fine block (300*r) P := by
  obtain ⟨i,_,z,hz,hd⟩ := (actualInnerMaskMem _ _ _ _).mp hx
  exact ⟨y,hy,z,(location_iff z).mpr ⟨i,hz⟩,(dist_triangle _ x _).trans
    (by rw [dist_comm y x]; linarith only [h,hd,hr])⟩

include hx hr in
theorem join {j : Seeds l V δ fine block} {y : ActualNativeFaceSelectorBall851.Site m}
    (hy : y ∈ S j) (hd : dist x y ≤ 2*r) : actualInnerOwner S r j = o := by
  obtain ⟨i,hi,z,hz,h⟩ := (actualInnerMaskMem _ _ _ _).mp hx
  by_cases he : j = i
  · exact he.symm ▸ hi
  refine Eq.trans ?_ hi
  apply SimpleGraph.ConnectedComponent.eq.mpr
  apply SimpleGraph.Adj.reachable
  exact ⟨he,y,hy,z,hz,(dist_triangle _ x _).trans
    (by rw [dist_comm y x]; linarith only [hd,h,hr])⟩

theorem place {I : Type} [Fintype I] (f : I → ActualNativeFaceSelectorBall851.Site m)
    (p : I) {j : Seeds l V δ fine block} (hj : actualInnerOwner S r j = o)
    {y : ActualNativeFaceSelectorBall851.Site m} (hy : y ∈ S j) (hd : dist (f p) y ≤ 2*r) :
    p ∈ rawOwned (actualInnerMask S r o) f :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (actualInnerMaskMem _ _ _ _).mpr ⟨j,hj,y,hy,hd⟩⟩

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.observed
#print axioms XuGap.SeedEnergy.join
#print axioms XuGap.SeedEnergy.place
