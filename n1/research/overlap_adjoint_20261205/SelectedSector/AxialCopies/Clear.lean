import AxialCopies.Flags
import AxialCopies.Ball
import PatchGap.Nearby

/-! On either endpoint's cell, the actual flag test gives every coarse plaquette needed by the ordered axial gauge. The margin permits equality. -/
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

theorem clear_ball (flags : bad V δ ⊆ seeds) (hd : 0 ≤ δ)
    (far : ∀ z ∈ seeds, 10*r < (nativeSupDist (anchor (cell l m o x)) z : ℝ))
    (margin : (↑(9*B):ℝ) ≤ 10*r)
    (y : Site m) (hy : nativeSupDist (anchor (cell l m o x)) (anchor y) ≤ 9*B) :
    ∀ i j, chord (face V y i j) ≤ δ :=
  good hd (fun h => (not_lt_of_ge ((Nat.cast_le.mpr hy).trans margin)) (far _ (flags h)))

theorem coarse_gauge (flags : bad V δ ⊆ seeds) (hd : 0 ≤ δ)
    (live : e ∈ PhysicalWindows.liveLinks l m o seeds tree r)
    (endpt : x = e.1 ∨ x = advance e.1 e.2)
    (margin : (↑(9*B):ℝ) ≤ 10*r) (period : 2*B+1 < m)
    {f : Link m} (hf : nativeSupDist (anchor (cell l m o x)) (anchor f.1) ≤ B) :
    let g := axial V (lowerCorner (cell l m o x) B)
    ‖fundamental (PatchGap.gauge g V f)-1‖ ≤ 16*(B:ℝ)*δ := by
  refine ball_gauge V period hd (clear_ball flags hd ?_ margin) hf
  intro z hz
  rw [cell_at]
  rcases endpt with rfl|rfl
  · exact (PhysicalWindows.endpoints live hz).1
  exact (PhysicalWindows.endpoints live hz).2

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.clear_ball
#print axioms XuGap.AxialCopies.coarse_gauge
