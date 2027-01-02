import NativeTags.Connector

/-! Measurability of the original predictor, including equality in the bond test and zero averages. Normalization is used only on the good set. -/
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
variable [NeZero m] [Fintype TagB] [Fintype Box]
variable (a : Site m → TagA)

variable (b : Link m → TagB) (hδ : G.δQ ≤ 1)

omit [Nonempty Order] in
theorem read (U : Config n) (e : Link m) :
    qvec (rawPredictor432 G U a b hδ e) =
    @ite QSpace (rawBondOK432 G U a e) (Classical.propDecidable _)
      (normalizedVector (rawBondAverage432 G U a e)) (qvec (rawConnector432 G U a e (b e))) := by
  classical
  unfold rawPredictor432 rawSelectedBond432
  split <;> simp_all only [normalizedGroupRead]

include R in
theorem predictor : Measurable fun U => rawPredictor432 G U a b hδ := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  apply coordinates.measurable_comp_iff.mp
  simp only [Function.comp_def,read,normalizedVector]
  exact Measurable.ite (bond_test G R a e)
    ((average G R a e).norm.inv.smul (average G R a e))
    (coordinates.measurable.comp (connector G R a e _))

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.read
#print axioms XuGap.NativeTags.predictor
