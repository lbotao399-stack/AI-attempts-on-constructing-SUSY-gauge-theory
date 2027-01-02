import AxialCopies.Fine

/-! Apply the unchanged output threshold to the exact copied chord. A single factor of two converts to the row norm for the original skew-coordinate projection. -/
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

variable {p p' : Plaquette (l*m)} {M : ℕ}

open scoped Matrix.Norms.Operator
open PatchGap (projectionCost projection_nn proj_bound)

theorem coordinate_bound (g : SU2) (c : Fin 3) :
    |coord c (fundamental g)| ≤ projectionCost c * (2*chord g) := by
  have k := PatchGap.coord_star c 1
  rw [star_one] at k
  have u : coord c 1 = 0 := by linarith
  rw [← sub_zero (coord c _),← u,← map_sub]
  exact (proj_bound _ _).trans (mul_le_mul_of_nonneg_left (row_chord g) (projection_nn c))

theorem copied_good (hd : 0 ≤ δ) (h : anchor (cell l m o x) ∉ bad V δ) (i j : Fin 4) :
    chord (face (copied l o V) x i j) ≤ δ := by
  rw [copy_face]
  split
  · exact good hd h i j
  rw [unit_chord]; exact hd

include q in
theorem curvature (u : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    (he : e ∈ PatchGap.fineReads a.read h' p) (live : e ∈ liveLinks l m (center l) seeds tree r)
    (hp : p' = p ∨ p' ∈ a.target h' p) (c : Fin 3) :
    |(entries a d V).k h' p' c| ≤ projectionCost c * (2*δ) := by
  obtain ⟨g,v,w⟩ := (u.loops h' p').chord_eq (copied l (center l) V)
  have k : chord g ≤ δ := w.le.trans (copied_good q.nn (fine_good q u margin he live hp) _ _)
  simp only [entries,v]
  exact (coordinate_bound g c).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by norm_num)) (projection_nn c))

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.coordinate_bound
#print axioms XuGap.AxialCopies.copied_good
#print axioms XuGap.AxialCopies.curvature
