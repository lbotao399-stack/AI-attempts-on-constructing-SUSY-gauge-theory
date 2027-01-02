import NativeTags.Rooted

/-! Project the closed graph of rooted minimizers inside the successful input set. The original fallback is continuous independently, so the branch switch is Borel even at equality. -/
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

omit [Nonempty Order] in
theorem cost_continuous {X : Type} [TopologicalSpace X] (U : X → Config n)
    (V : X → Patch → SU2) (u : Continuous U) (v : Continuous V) (y : Site m) :
    Continuous fun x => totalCost (rawPair432 G (U x) y)
      (actualOldUniformReference432 Order) (V x) := by
  unfold totalCost pairCost rawPair432
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun o _ => continuous_const.mul (Continuous.pow ?_ _)
  apply chordContinuous.comp
  exact (((continuous_apply i).comp v).mul ((along _ _).comp u)).mul
    ((continuous_apply j).comp v).inv

include R in
theorem rooted (y : Site m) :
    ContinuousOn (fun U => rawRootedMin432 G U y) {U | rawSiteOK432 G U y} := by
  rw [continuousOn_iff_continuous_restrict]
  let T := {U | rawSiteOK432 G U y}
  apply minimize {h : Patch → SU2 | h (G.root y) = 1}
    (fun U : T => totalCost (rawPair432 G U.val y) (actualOldUniformReference432 Order))
  · exact isClosed_eq (continuous_apply _) continuous_const
  · exact cost_continuous G _ _ (continuous_subtype_val.comp continuous_fst) continuous_snd y
  · exact fun x => rawRootedMinRoot432 G x.val y
  · exact fun x => rawRootedMinCost432 G x.val y
  · exact fun x => raw_unique G R x.val y x.property

omit [Fintype Patch] [Fintype Order] [Nonempty Order] in
theorem axial (y : Site m) (t : TagA) (i : Patch) : Continuous fun U => rawAxial432 G U y t i :=
  (along _ _).inv.mul (along _ _)

include R in
theorem frame (a : Site m → TagA) (y : Site m) (i : Patch) :
    Measurable fun U => rawSelectedFrame432 G U a y i := by
  classical
  have t := (continuous_apply i).comp_continuousOn (rooted G R y)
  exact t.measurable_piecewise (axial G y (a y) i).continuousOn (success G y).measurableSet

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.cost_continuous
#print axioms XuGap.NativeTags.rooted
#print axioms XuGap.NativeTags.axial
#print axioms XuGap.NativeTags.frame
