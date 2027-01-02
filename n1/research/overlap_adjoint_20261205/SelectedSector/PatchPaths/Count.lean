import PatchPaths.Exchange

/-! A fixed direction in any order costs at most the side times the number of lifted labels per positive edge. The sum over directions charges the full link displacement once. -/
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

theorem group_total (j : Fin 4) :
    (∑ a : Box p, ∑ x : Box p, ∑ t,
      edge R b U g (update (mixed σ j.val a x) (σ j) t) (σ j)) =
    (Fintype.card (Box p) : ℝ) * ((p:ℝ) * ∑ y, edge R b U g y (σ j)) := by
  rw [duplicate σ j.val (fun y => ∑ t, edge R b U g (update y (σ j) t) (σ j)),
    AxialSupply.count_site (σ j) (fun y => edge R b U g y (σ j))]

theorem ordered :
    (∑ a, ∑ x, excess R b U g σ a x) ≤
      (Fintype.card (Box p) : ℝ) * ((p:ℝ) * links R b U g) := by
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ =>
    sweep R b U g σ a x).trans (le_of_eq ?_)
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [group_total]
  rw [← Finset.mul_sum,← Finset.mul_sum,Equiv.sum_comp σ (fun i => ∑ y, edge R b U g y i)]
  rw [Finset.sum_comm,links]

end
end XuGap.PatchPaths
#print axioms XuGap.PatchPaths.group_total
#print axioms XuGap.PatchPaths.ordered
