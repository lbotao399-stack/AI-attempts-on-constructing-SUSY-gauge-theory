import LiteralPatch.Invariant

/-! The whole shared-tag Wilson density transforms with the induced root action on the output. A transformation fixing the roots leaves this density unchanged at each fixed output. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualNativeSignedPathStokes948
open PatchGap (gauge)
open ActualNativeCurvatureChord851 (chord)
open ActualRepairPathCompatibility851 (chordConj)
open ActualFrameRowMinimizer851
open ActualPredictorTrueMean851
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
variable {n m : ℕ} [NeZero n]
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (D : Endpoints G)
variable (g : Site n → SU2) (U : Config n)
variable [Fintype Patch] [Fintype Order] [Nonempty Order]
variable [NeZero m] [Fintype TagB] [Fintype Box] [Nonempty Box]
variable (G₀ : Aligned G) (a : Site m → TagA) (e : Link m)
variable [Fintype TagA] [Fintype Edge] [Fintype Face]

variable (hδ : G.δQ ≤ 1) (β κ : ℝ)

omit [NeZero n] [Fintype Patch] [Fintype Order] [Nonempty Order] [Fintype TagB]
  [Fintype Box] [Nonempty Box] [Fintype TagA] [Fintype Edge] [Fintype Face] in
theorem simultaneous (f : Site m → SU2) (Q V : Config m) :
    BlockNoise.law β κ (gauge f Q) (gauge f V) = BlockNoise.law β κ Q V := by
  simp only [BlockNoise.law,BlockNoise.weight,PatchGap.gauge,chord_rotate]

include G₀ in
theorem forward (V : Config m) :
    BlockNoise.forward G hδ β κ (gauge g U) (gauge (induced G g) V) =
    BlockNoise.forward G hδ β κ U V := by
  unfold BlockNoise.forward
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [joint G g U G₀ a b hδ,selected G g U G₀ a b hδ,simultaneous]

include G₀ in
theorem fixed (r : ∀ y, g (G.site y (G.root y)) = 1) (V : Config m) :
    BlockNoise.forward G hδ β κ (gauge g U) V = BlockNoise.forward G hδ β κ U V := by
  have hv : gauge (induced G g) V = V := by
    funext e'
    simp [PatchGap.gauge,induced,r]
  simpa only [hv] using forward G g U G₀ hδ β κ V

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.simultaneous
#print axioms XuGap.LiteralPatch.forward
#print axioms XuGap.LiteralPatch.fixed
