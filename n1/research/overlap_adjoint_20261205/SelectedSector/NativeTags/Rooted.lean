import NativeTags.Route

/-! Identify the actual ordered path problem with the symmetric objective, including the root constraint, all tests and the uniform order law. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualNativeSignedPathStokes948 ActualNativeSignedRootedPredictor851
open ActualOldReverseRawTaggedPredictor432 ActualRepairReferenceMeasurable851
variable {n m : ℕ}
variable {Patch Order TagA TagB Box Edge Face : Type} {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable [NeZero n] [Fintype Patch] [Fintype Order] [Nonempty Order]
variable (R : Paired G)

include R in
theorem raw_unique (U : Config n) (y : Site m) (good : rawSiteOK432 G U y)
    (g : Patch → SU2) (hr : g (G.root y) = 1)
    (hg : totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) g ≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 Order)
        (rawRootedMin432 G U y)) : g = rawRootedMin432 G U y := by
  obtain ⟨rev,rv⟩ := R.opposite
  let σ := Classical.arbitrary Order
  apply unique (rawPair432 G U y) (actualOldUniformReference432 Order) rev _ (fun _ => rfl) _
    (actualOldUniformReferenceNonneg432 Order) (uniform Order)
    (rawRootedMin432 G U y) (rawRootedMinCost432 G U y)
    (fun i => rawRoot432 G U y i σ) G.δF (fun i j o => (good i j o σ).le) R.small g hg
    (G.root y) (hr.trans (rawRootedMinRoot432 G U y).symm)
  · intro i j o
    rw [rawPair432,rawPair432,rv,← R.reach y i j o,back]
  · intro i o
    rw [rawPair432,R.loop,signedTransport]

omit [Nonempty Order] in
theorem success (y : Site m) : IsOpen {U | rawSiteOK432 G U y} := by
  simp only [rawSiteOK432,Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun o => isOpen_iInter_of_finite fun σ => ?_
  apply isOpen_lt _ continuous_const
  apply chordContinuous.comp
  exact ((along _ _).mul (along _ _)).mul (along _ _).inv

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.raw_unique
#print axioms XuGap.NativeTags.success
