import AxialCopies.Noise
import AxialCopies.Native

/-! Read the selected subtype directly. The numerical fine and noise estimates require no independently supplied live witness and no evaluated nonzero test. -/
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

open PhysicalWindows (parents)
open PatchGap (potential)
variable [Fintype H]

include q in
theorem selected_square (u : Squares a M) (margin : (↑(2*M+1):ℝ) ≤ 10*r)
    {j : Fin 2} {i : Fin 3}
    (selected : (h',Sum.inl (p,j,i)) ∈ parents (liveLinks l m (center l) seeds tree r) (potential a.read))
    (hp : p' = p ∨ p' ∈ a.target h' p) (c : Fin 3) :
    |(entries a d V).k h' p' c| ≤ PatchGap.projectionCost c * (2*δ) := by
  obtain ⟨e,he,live⟩ := PhysicalWindows.selected.mp selected
  exact curvature q u margin (h' := h') he live hp c

include q in
theorem selected_bond (v : Bonds a F C R s) {i : Fin 3}
    (selected : (h',Sum.inr (b,i)) ∈ parents (liveLinks l m (center l) seeds tree r) (potential a.read)) :
    (∀ c, |(entries a d V).bond h' b c| ≤ PatchGap.projectionCost c *
      (2*((conversion + meanCeiling s (max F C)*price (max F C)) * (16*B*δ)))) ∧
    (∀ z : Coordinate (l*m), HasDerivAt
      (fun t => fundamental (a.Q h' b (PatchGap.vary (copied l (center l) V) z t)))
      (PatchGap.slope (a.Q h' b) (copied l (center l) V) z) 0) ∧
    ∃ e ∈ liveLinks l m (center l) seeds tree r, e ∈ a.read.bond h' b ∧
      (a.bond h' b).WeakPatch (copied l (center l) V)
        (frame l (center l) V e.1 B) F C (16*B*δ) := by
  obtain ⟨e,he,live⟩ := PhysicalWindows.selected.mp selected
  change e ∈ a.read.bond h' b at he
  exact ⟨noise_bound q v he live,oriented_derivative q v he live,e,live,he,bond_weak q v he live⟩

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.selected_square
#print axioms XuGap.AxialCopies.selected_bond
