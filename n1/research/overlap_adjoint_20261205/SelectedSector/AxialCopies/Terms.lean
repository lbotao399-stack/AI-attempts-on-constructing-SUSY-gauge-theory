import AxialCopies.Channel
import AxialCopies.Copy

/-! Form the complete weighted rows directly on the copied field. The transported matrix uses the geometric truncation, and the noise constant uses the group mismatch in its own orientation. -/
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

variable (a : Geometry H l m S T J K I)

structure Terms (H : Type) (l m : ℕ) where
  channel : H → ℝ
  fine : H → ℝ
  noise : H → ℝ
  ell : H → Plaquette (l*m) → Fin 3 → Plaquette (l*m) → Fin 3 → ℝ
  v : H → Plaquette (l*m) → Fin 2 → Fin 3 → ℝ
  z : H → Link m → Fin 3 → ℝ

open scoped Matrix.Norms.Operator
variable (d : Terms H l m) (V : Config m)

def output (h : H) (b : Link m) : SU2 :=
  orient (a.forward h b) (V b) * (a.Q h b (copied l (center l) V))⁻¹

def entries : Data H (l*m) m where
  channel := d.channel
  fine := d.fine
  noise := d.noise
  k h p c := coord c (word (copied l (center l) V) (a.traversal h p))
  d h p c z := coord c (linear (copied l (center l) V) z (a.traversal h p))
  ell h p c q i := if q ∈ a.target h p then d.ell h p c q i else 0
  v := d.v
  bond h b c := coord c (fundamental (output a V h b))
  Q h b := PatchGap.rightRead (a.Q h b) (copied l (center l) V)
  z := d.z

omit [Fintype S] [Fintype T] in
theorem square_derivative (h : H) (p : Plaquette (l*m)) (c : Fin 3) (z : Coordinate (l*m)) :
    HasDerivAt (fun s => coord c (word (PatchGap.vary (copied l (center l) V) z s)
      (a.traversal h p))) (coord c (linear (copied l (center l) V) z (a.traversal h p))) 0 :=
  (coord c).hasFDerivAt.comp_hasDerivAt _ (PatchGap.word_deriv (copied l (center l) V) z (a.traversal h p))

theorem direct_value {h : H} (u : Positive a h) (p : Plaquette (l*m)) :
    (entries a d V).k h p = PatchGap.curvature (copied l (center l) V) (oriented p) := by
  funext c
  simp only [entries,u.traverse,PatchGap.word_square,PatchGap.curvature]

theorem direct_row {h : H} (u : Positive a h) (p : Plaquette (l*m)) :
    (entries a d V).d h p = PatchGap.dCurv (copied l (center l) V) (oriented p) := by
  funext c z
  simp only [entries,u.traverse,PatchGap.dCurv]

theorem noise_row {h : H} (u : Positive a h) (b : Link m) :
    (entries a d V).Q h b =
      PatchGap.rightRead (predict (a.bond h b)) (copied l (center l) V) := by
  have k : a.Q h b = predict (a.bond h b) := by
    funext U
    rw [Geometry.Q,orient,u.forward,if_pos rfl]
  simp only [entries,k]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.Terms
#print axioms XuGap.AxialCopies.output
#print axioms XuGap.AxialCopies.entries
#print axioms XuGap.AxialCopies.square_derivative
#print axioms XuGap.AxialCopies.direct_value
#print axioms XuGap.AxialCopies.direct_row
#print axioms XuGap.AxialCopies.noise_row
