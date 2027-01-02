import PhysicalComparison.Projection

/-! Every base in the joint lifted box projects to coarse distance at most J+5 from the designated lower-left root. All comparisons use the native torus distance. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 NativeSchwartz
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeCurvatureChord851 (chord)
open AxialSupply (Box site lift curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open AxialCopies (cell center)
open ActualRepairCompatiblePair851 (fineCenter)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m]
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := SeedBudget.torus m

variable (J : ℕ)
local notation "r" => ((J+3)*l)
local notation "p" => (2*r+1+2*l)

omit [NeZero l] [NeZero m] in
theorem extent (x : Box p) (i : Fin 4) : |lift r x i| ≤ (((J+5)*l:ℕ):ℤ) := by
  have t := (x i).isLt
  rw [lift,abs_le]
  rw [show (J+5)*l = (J+3)*l + 2*l by ring]
  omega

theorem radius (odd : l = 2*(l/2)+1) (hl : 0 < l) (y : Site m) (x : Box p) :
    dist (anchor y)
      (anchor (cell l m (center l) (site r (fineCenter l hl (n:=l*m) rfl y) x))) ≤
      ((J+5:ℕ):ℝ) := by
  rw [LiteralPatch.centers]
  have a := OccupiedCover.distance_le (projected r (AxialCopies.root l y) x) (extent J x)
  have c := OccupiedCover.parent_distance (center l) (b:=J+5) a
  rw [← AxialCopies.cell_at,← AxialCopies.cell_at,AxialCopies.root_cell odd] at c
  exact Nat.cast_le.mpr c

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.extent
#print axioms XuGap.PhysicalComparison.radius
