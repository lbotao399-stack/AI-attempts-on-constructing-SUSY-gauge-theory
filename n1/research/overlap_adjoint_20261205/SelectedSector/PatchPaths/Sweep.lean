import PatchPaths.Costs

/-! Telescope from one mixed label to the next. Only the current line is charged, for either sign of its displacement. -/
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
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
variable (g : Box p → SU2) (σ : FrameOrder)
open AxialCopies (distance relative left_iso right_iso)

theorem traverse (a x : Box p) (j : Fin 4) :
    excess R b U g σ a (mixed σ (j.val+1) a x) ≤
      excess R b U g σ a (mixed σ j.val a x) +
      ∑ t, edge R b U g (update (mixed σ j.val a x) (σ j) t) (σ j) := by
  let y := mixed σ j.val a x
  let f := fun t => excess R b U g σ a (update y (σ j) t)
  let c := fun t => edge R b U g (update y (σ j) t) (σ j)
  have d (t : Fin p) (ht : t.val+1 < p) :
      |f (AxialSupply.increase t) - f t| ≤ c t := by
    have hv : room (update y (σ j) t) (σ j) := by simpa [room] using ht
    have tail (i : Fin 4) (hi : j < i) : update y (σ j) t (σ i) = a (σ i) := by
      rw [Function.update_of_ne (σ.injective.ne hi.ne')]
      exact later _ _ _ hi
    have eq : up (update y (σ j) t) (σ j) = update y (σ j) (AxialSupply.increase t) := by
      simp [up]
    have w := one R b U g σ hv tail
    rw [eq] at w
    exact w
  have out := AxialSupply.line f c (fun _ => edge_nonneg _ _ _ _ _ _) d (x (σ j)) (y (σ j))
  unfold f at out
  rw [Function.update_eq_self] at out
  rw [more]
  exact out

theorem sweep (a x : Box p) :
    excess R b U g σ a x ≤
      ∑ j : Fin 4, ∑ t, edge R b U g (update (mixed σ j.val a x) (σ j) t) (σ j) := by
  let f (k : ℕ) := excess R b U g σ a (mixed σ k a x)
  have eq : (∑ j : Fin 4, (f (j.val+1) - f j.val)) = excess R b U g σ a x := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k),Finset.sum_range_sub]
    simp [f,first,last,same]
  rw [← eq]
  refine Finset.sum_le_sum fun j _ => ?_
  exact sub_le_iff_le_add'.mpr (traverse R b U g σ a x j)

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.traverse
#print axioms XuGap.PatchPaths.sweep
