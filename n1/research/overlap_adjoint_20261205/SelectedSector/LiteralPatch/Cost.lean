import LiteralPatch.Tests

/-! Carry the entire minimizing problem to the new array. Undo the change on a competitor before using the original global minimum. -/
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

def transform (y : Site m) (h : Patch → SU2) (i : Patch) :=
  induced G g y * h i * (g (G.site y i))⁻¹

omit [NeZero n] [Fintype Patch] [Fintype Order] [Nonempty Order] in
theorem onto (y : Site m) (h : Patch → SU2) :
    ∃ k, transform G g y k = h := by
  refine ⟨fun i => (induced G g y)⁻¹ * h i * g (G.site y i),?_⟩
  funext i
  unfold transform
  group

include D in
omit [Nonempty Order] in
theorem cost (y : Site m) (h : Patch → SU2) :
    totalCost (rawPair432 G (gauge g U) y) (actualOldUniformReference432 Order)
      (transform G g y h) =
    totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) h := by
  simp only [totalCost,pairCost,transform,pair G D g U,dressing]

include D in
theorem minimized (y : Site m) (good : rawSiteOK432 G U y) :
    rawRootedMin432 G (gauge g U) y = transform G g y (rawRootedMin432 G U y) := by
  symm
  apply NativeTags.raw_unique G D.toPaired _ _ ((test G D g U y).mpr good)
  · simp [transform,induced,rawRootedMinRoot432]
  · obtain ⟨k,hk⟩ := onto G g y (rawRootedMin432 G (gauge g U) y)
    rw [← hk,cost G D,cost G D]
    exact rawRootedMinCost432 G U y _

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.transform
#print axioms XuGap.LiteralPatch.onto
#print axioms XuGap.LiteralPatch.cost
#print axioms XuGap.LiteralPatch.minimized
