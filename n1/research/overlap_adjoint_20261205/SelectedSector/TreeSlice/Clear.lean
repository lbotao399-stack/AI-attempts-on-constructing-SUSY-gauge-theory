import TreeSlice.Seeds

/-! If a link lies within the numerical range of one active link, its entire comparison box excludes the large fine plaquettes and its physical crossing bond excludes large noise. -/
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

variable (live : e ∈ liveLinks l m (center l) seeds tree r)
    (sub : locations l V δ fine block ⊆ seeds)
    (margin : (↑(M+B):ℝ) ≤ 10*r)
    (read : nativeSupDist (anchor (cell l m (center l) e.1))
      (anchor (cell l m (center l) f.1)) ≤ M)

theorem near_box (odd : l = 2*(l/2)+1) (size : l/2 + 9*R ≤ B*l)
    {p : Plaquette (l*m)} (h : p ∈ box (source l m f.1) R) :
    nativeSupDist (anchor (cell l m (center l) f.1))
      (anchor (cell l m (center l) p.1)) ≤ B := by
  rw [AxialCopies.cell_at,AxialCopies.cell_at]
  exact OccupiedCover.parent_distance _ (((distance_add _ _ _).trans (Nat.add_le_add
    ((distance_reverse _ _).trans (AxialCopies.root_distance odd f.1))
    (Finset.mem_filter.mp h).2)).trans size)

include live sub margin read in
theorem clear_fine (odd : l = 2*(l/2)+1) (size : l/2 + 9*R ≤ B*l)
    {p : Plaquette (l*m)} (h : p ∈ box (source l m f.1) R) : p ∉ fine := by
  have k := (distance_add _ _ _).trans (Nat.add_le_add read (near_box odd size h))
  exact fun hp => separate live ((Nat.cast_le.mpr k).trans margin) (sub (fine_base hp))

include live sub margin read in
theorem clear_noise : bond l m f ∉ block := by
  have k := read.trans (Nat.le_add_right M B)
  exact fun hp => separate live ((Nat.cast_le.mpr k).trans margin) (sub (block_base hp))

end
end XuGap.TreeSlice
#print axioms XuGap.TreeSlice.near_box
#print axioms XuGap.TreeSlice.clear_fine
#print axioms XuGap.TreeSlice.clear_noise
