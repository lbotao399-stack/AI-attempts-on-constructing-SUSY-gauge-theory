import TreeSlice.Differentiated

/-! Keep the two physical label sets and the strict output flags separate. Only the metric test uses the union of the incident sites. -/
namespace XuGap.TreeSlice
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open PatchGap (word letters letter gauge transport)
open AxialCopies (distance distance_one triangle left_iso right_iso)
open Filter Topology
open scoped Matrix.Norms.Operator
variable {n : ℕ} [NeZero n] {x y : Site n} {p q : List Step}
    {g : Site n → SU2} {U : Config n} {δ : ℝ}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (Paths source center cell cell_advance crosses bond copied axial lowerCorner face)
variable {l m : ℕ} [NeZero l] [NeZero m] {R : ℕ}
    {tree : Finset (Link (l*m))} {e : Link (l*m)} (a : Paths l m tree)
    {A : Config (l*m)} {V : Config m}

open FrozenLog (Profile)
open PatchGap (Plaquette)
open AxialCopies (incident bad)
variable (χ : Profile) {Q : Config m} {t D W r : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}

open OccupiedCover (distance_add distance_reverse distance_self)
open PhysicalWindows (liveLinks parents)
variable {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {B M : ℕ} {f : Link (l*m)}

def locations (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m)) :=
  bad V δ ∪
    (fine.biUnion fun p => (incident p.1 p.2.1.1 p.2.1.2).image
      (fun x => anchor (cell l m (center l) x))) ∪
    (block.biUnion fun b => {anchor b.1,anchor (advance b.1 b.2)})

theorem flags : bad V δ ⊆ locations l V δ fine block :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem fine_base {p : Plaquette (l*m)} (h : p ∈ fine) :
    anchor (cell l m (center l) p.1) ∈ locations l V δ fine block := by
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨p,h,Finset.mem_image_of_mem _ (by simp [incident])⟩

theorem block_base {b : Link m} (h : b ∈ block) : anchor b.1 ∈ locations l V δ fine block :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,h,by simp⟩)

theorem separate (live : e ∈ liveLinks l m (center l) seeds tree r)
    {p : Site m} (near : (nativeSupDist (anchor (cell l m (center l) e.1)) (anchor p) : ℝ)
      ≤ 10*r) : anchor p ∉ seeds := by
  intro h
  have t := (PhysicalWindows.endpoints live h).1
  rw [← AxialCopies.cell_at] at t
  exact t.not_ge near

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.locations
#print axioms XuGap.TreeSlice.flags
#print axioms XuGap.TreeSlice.fine_base
#print axioms XuGap.TreeSlice.block_base
#print axioms XuGap.TreeSlice.separate
