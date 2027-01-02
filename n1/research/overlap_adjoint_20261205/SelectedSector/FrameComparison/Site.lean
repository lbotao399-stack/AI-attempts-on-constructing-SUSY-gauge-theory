import FrameComparison.Change

/-! Specialize to the actual rooted minimizer on every finite paired path table. The comparison is against a field of lifted rotations on the same patch. -/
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
variable [Fintype Patch] [Fintype Order] [Nonempty Order]
variable (U : Config n) (a : Site m → TagA)

theorem site (R : NativeTags.Paired G) (y : Site m) (g : Patch → SU2)
    (hs : rawSiteOK432 G U y) :
    ∃ c : SU2, (Fintype.card Patch : ℝ) *
      (∑ i, distance (rawSelectedFrame432 G U a y i) (c * g i)) ≤
      4 * ∑ i, bill (NativeTags.transport (rawPair432 G U y) g)
        (actualOldUniformReference432 Order) i := by
  classical
  letI : Nonempty Patch := ⟨G.root y⟩
  obtain ⟨rev,rv⟩ := R.opposite
  simp only [rawSelectedFrame432,if_pos hs]
  apply aligned (rawPair432 G U y) (actualOldUniformReference432 Order) rev _
    (fun _ => rfl) _ (actualOldUniformReferenceNonneg432 Order) (NativeTags.uniform Order)
    (rawRootedMin432 G U y) (rawRootedMinCost432 G U y) g
  · intro i j o
    rw [rawPair432,rawPair432,rv,← R.reach y i j o,NativeTags.back]
  · intro i o
    rw [rawPair432,R.loop,signedTransport]

end
end XuGap.FrameComparison
#print axioms XuGap.FrameComparison.site
