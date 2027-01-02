import FrameComparison.Connector

/-! The coarse plaquette is bounded by the physical noise boundary and the four connector averages. Reversed links use the original common predictor outcomes. -/
namespace XuGap.FrameComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeCurvatureChord851 (chord)
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851 (chordInv chordConj)
open AxialCopies (distance relative left_iso right_iso distance_one)
open scoped InnerProductSpace
open ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport)
open ActualNativeSignedRootedPredictor851
variable {n m : ℕ} [NeZero n]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable [Fintype Patch] [Fintype Order]
variable (U : Config n) (a : Site m → TagA)
variable [NeZero m] [Fintype TagB] [Fintype Box] [Nonempty Box]
    (b : Link m → TagB) (hδ : G.δQ ≤ 1)

open ActualU1GaugeAdmissionU01 (plaquetteGroup)

theorem output (V : Config m) (c : Site m → SU2) (x : Site m) (i j : Fin 4)
    (hp : 0 < G.δQ) :
    chord (plaquetteGroup V x i j) ≤
      boundary (fun e => chord (V e * (rawPredictor432 G U a b hδ e)⁻¹)) x i j +
      2 * boundary (connectorCost G U a c) x i j / G.δQ := by
  simp only [relative]
  refine (two_paths V (rawPredictor432 G U a b hδ) x i j).trans (add_le_add le_rfl ?_)
  rw [le_div_iff₀ hp,mul_comm]
  exact predictor G U a b hδ c x i j hp.le

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.output
