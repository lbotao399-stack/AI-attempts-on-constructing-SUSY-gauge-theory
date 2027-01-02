import AxialCopies.Clear

/-! A single coarse gauge held constant on the fine cells supplies the full nearby test for all coordinates at a live link. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

variable {V : Config m} {δ r : ℝ} {R B : ℕ}
    {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {tree : Finset (Link (l*m))} {e : Link (l*m)}
open scoped Matrix.Norms.Operator

def frame (l : ℕ) [NeZero l] (o : Index) (V : Config m) (x : Site (l*m)) (B : ℕ) :=
  extended l o (axial V (lowerCorner (cell l m o x) B))

theorem width (hd : 0 ≤ δ) (B : ℕ) : 0 ≤ 16*(B:ℝ)*δ := by positivity

theorem local_test (flags : bad V δ ⊆ seeds) (hd : 0 ≤ δ)
    (live : e ∈ PhysicalWindows.liveLinks l m o seeds tree r)
    (margin : (↑(9*B):ℝ) ≤ 10*r) (period : 2*B+1 < m)
    (range : R ≤ B*l) (c : Fin 3) :
    PatchGap.nearby (e,c) R (PatchGap.gauge (frame l o V e.1 B) (copied l o V)) (16*B*δ) := by
  intro z hz
  have h : nativeSupDist (anchor e.1) (anchor z.1.1) ≤ R := hz
  have k : nativeSupDist (anchor (cell l m o e.1)) (anchor (cell l m o z.1.1)) ≤ B := by
    rw [cell_at,cell_at]
    exact OccupiedCover.parent_distance o (h.trans range)
  rw [frame,copy_gauge,copied]
  split
  · exact coarse_gauge flags hd live (Or.inl rfl) margin period (f := (cell l m o z.1.1,z.1.2)) k
  rw [fund_one,sub_self,norm_zero]
  exact width hd B

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.frame
#print axioms XuGap.AxialCopies.width
#print axioms XuGap.AxialCopies.local_test
