import PatchPaths.Mixed

/-! Identify the final active group of the actual ordered lift. The order acts on coordinate labels and leaves the physical stored link unchanged. -/
namespace XuGap.PatchPaths
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open Step17Source.Occupied.Marked (actualOldRawPatchUnit432 ActualOldRawPatchEdge432 ActualOldRawPatchFace432)
open AxialSupply (Box room up site lift rise stay axis_more axis_less reaches)
open Step17Source.Occupied.HardTwo (FrameOrder actualOrderedLiftRoute actualOrderedRelativeEndpoint)
open scoped Classical

theorem append_last (σ : FrameOrder) {v w : LiftVector} {j : Fin 4} {s : Step}
    (eq : ∀ i, i ≠ j → w (σ i) = v (σ i))
    (tail : ∀ i, j < i → v (σ i) = 0)
    (e : axisRoute (σ j) (w (σ j)) = axisRoute (σ j) (v (σ j)) ++ [s]) :
    actualOrderedLiftRoute σ w = actualOrderedLiftRoute σ v ++ [s] := by
  have zero : ∀ i, j < i → axisRoute (σ i) (v (σ i)) = [] := by
    intro i h
    rw [tail i h]
    rfl
  fin_cases j
  · change axisRoute (σ 0) (w (σ 0)) = axisRoute (σ 0) (v (σ 0)) ++ [s] at e
    rw [actualOrderedLiftRoute,actualOrderedLiftRoute,e,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide)]
    simp
  · change axisRoute (σ 1) (w (σ 1)) = axisRoute (σ 1) (v (σ 1)) ++ [s] at e
    rw [actualOrderedLiftRoute,actualOrderedLiftRoute,e,eq 0 (by decide),eq 2 (by decide),eq 3 (by decide),zero 2 (by decide),zero 3 (by decide)]
    simp [List.append_assoc]
  · change axisRoute (σ 2) (w (σ 2)) = axisRoute (σ 2) (v (σ 2)) ++ [s] at e
    rw [actualOrderedLiftRoute,actualOrderedLiftRoute,e,eq 0 (by decide),eq 1 (by decide),eq 3 (by decide),zero 3 (by decide)]
    simp [List.append_assoc]
  · change axisRoute (σ 3) (w (σ 3)) = axisRoute (σ 3) (v (σ 3)) ++ [s] at e
    rw [actualOrderedLiftRoute,actualOrderedLiftRoute,e,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)]
    simp only [List.append_assoc]

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.append_last
