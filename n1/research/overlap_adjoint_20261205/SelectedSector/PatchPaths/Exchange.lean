import PatchPaths.Sweep

/-! The mixed start and the complementary endpoint determine the original pair of labels. Thus summing a function at a mixed start repeats each value precisely once per complementary label. -/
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

def exchange (σ : FrameOrder) (s : ℕ) (z : Box p × Box p) : Box p × Box p :=
  (mixed σ s z.1 z.2,mixed σ s z.2 z.1)

theorem undo (σ : FrameOrder) (s : ℕ) : Function.Involutive (exchange (p:=p) σ s) := by
  intro z
  apply Prod.ext <;> funext i <;>
    simp only [exchange,mixed] <;> split <;> rfl

theorem duplicate (σ : FrameOrder) (s : ℕ) (f : Box p → ℝ) :
    (∑ a : Box p, ∑ x, f (mixed σ s a x)) =
      (Fintype.card (Box p) : ℝ) * ∑ y, f y := by
  calc
    _ = ∑ y, ∑ _ : Box p, f y := by
      rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ((undo σ s).toPerm _) _ _ (fun _ => rfl)
    _ = _ := by simp [Finset.mul_sum]

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.exchange
#print axioms XuGap.PatchPaths.undo
#print axioms XuGap.PatchPaths.duplicate
