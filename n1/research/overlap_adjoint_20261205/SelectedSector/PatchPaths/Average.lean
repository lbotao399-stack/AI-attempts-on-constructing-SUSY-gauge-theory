import PatchPaths.Count

/-! Using the original uniform permutation law, the full pair bill is bounded with no extra order factor. -/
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

open FrameComparison (bill)

def pair (a x : Box p) (o : FrameOrder) := word R b U o a x

theorem averaged :
    (∑ a, bill (NativeTags.transport (pair R b U) g)
      (actualOldUniformReference432 FrameOrder) a) ≤
      (Fintype.card (Box p) : ℝ) * ((p:ℝ) * links R b U g) := by
  simp only [bill,NativeTags.transport,pair,relative]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun o _ =>
    mul_le_mul_of_nonneg_left (ordered R b U g o)
      (actualOldUniformReferenceNonneg432 FrameOrder o)) (le_of_eq ?_)
  rw [← Finset.sum_mul,NativeTags.uniform,one_mul]

theorem links_nonneg : 0 ≤ links R b U g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => edge_nonneg R b U g _ _

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.pair
#print axioms XuGap.PatchPaths.averaged
#print axioms XuGap.PatchPaths.links_nonneg
