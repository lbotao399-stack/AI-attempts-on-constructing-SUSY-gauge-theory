import AxialCopies.Bonds
import AxialCopies.Reverse

/-! All orientations of every selected noise parent have actual derivatives. The same fixed gauge contains the oriented coarse bond and the entire predictor. -/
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

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : Fin 3}

variable {k : ℝ} {s : Finset (Bond S T I)}
    (q : Admitted a d V seeds h F C R B s t δ r k)

variable {h' : H} {b : Link m}

variable (v : Bonds a F C R s)
    (he : e ∈ a.read.bond h' b) (live : e ∈ liveLinks l m (center l) seeds tree r)
open scoped Matrix.Norms.Operator

include q v he live in
theorem weak_base :
    let g := axial V (lowerCorner (cell l m (center l) e.1) B)
    ‖fundamental (PatchGap.gauge g V b) - 1‖ ≤ 16*(B:ℝ)*δ := by
  have u := read_bound q v he
  rw [v.start] at u
  have k := OccupiedCover.parent_distance (center l)
    (((distance_reverse _ _).trans u).trans
      (le_trans (by omega : 4*R ≤ 8*(2*R)+1) q.range))
  rw [← cell_at,← cell_at,root_cell q.odd] at k
  exact coarse_gauge q.flags q.nn live (Or.inl rfl) q.margin q.period k

include q v he live in
theorem bond_derivative (z : Coordinate (l*m)) :
    HasDerivAt (fun t => fundamental (predict (a.bond h' b)
      (PatchGap.vary (copied l (center l) V) z t)))
      (PatchGap.slope (predict (a.bond h' b)) (copied l (center l) V) z) 0 := by
  have w := bond_weak q v he live
  exact ((a.bond h' b).derivative _ _ _ (minimizing _ _) ((a.bond h' b).ready _ _ w)).1

include q v he live in
theorem oriented_derivative (z : Coordinate (l*m)) :
    HasDerivAt (fun t => fundamental (a.Q h' b (PatchGap.vary (copied l (center l) V) z t)))
      (PatchGap.slope (a.Q h' b) (copied l (center l) V) z) 0 := by
  have u := bond_derivative q v he live z
  let f := predict (a.bond h' b)
  by_cases j : a.forward h' b = true
  · have w : a.Q h' b = f := by funext U; simp only [Geometry.Q,j,orient,if_true,f]
    rw [w]; exact u
  have w : a.Q h' b = fun U => (f U)⁻¹ := by
    funext U
    simp only [Geometry.Q,orient,if_neg j,f]
  rw [w]
  have r := reverse_slope u
  exact r.differentiableAt.hasDerivAt

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.weak_base
#print axioms XuGap.AxialCopies.bond_derivative
#print axioms XuGap.AxialCopies.oriented_derivative
