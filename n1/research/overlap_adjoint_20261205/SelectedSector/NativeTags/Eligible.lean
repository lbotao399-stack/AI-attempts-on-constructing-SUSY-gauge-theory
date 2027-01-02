import NativeTags.Predictor

/-! At a fixed physical axial label the eligibility set is closed. The number of such labels is therefore Borel, with multiplicities counted before any coincident frames are identified. -/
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
variable [NeZero n] [Fintype Edge] [Fintype Face]

omit [Fintype Edge] [Fintype Face] in
theorem square (x : Site n) (i j : Fin 4) :
    Continuous (fun U : Config n => plaquetteGroup U x i j) := by
  unfold plaquetteGroup
  exact (((continuous_apply (x,i)).mul (continuous_apply (advance x i,j))).mul
    (continuous_apply (advance x j,i)).inv).mul (continuous_apply (x,j)).inv

theorem eligible (y : Site m) (t : TagA) : IsClosed {U | rawSiteEligible432 G U y t} := by
  unfold rawSiteEligible432
  refine isClosed_le (continuous_finsetSum _ fun e _ => chordContinuous.comp ?_)
    (continuous_const.mul (continuous_finsetSum _ fun p _ => chordContinuous.comp ?_))
  · exact ((axial G y t _).mul (continuous_apply _)).mul (axial G y t _).inv
  · exact square (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2

variable [Fintype TagA]

theorem site_weight [Fintype Patch] [Fintype Order] (y : Site m) (t : TagA) :
    Measurable fun U => actualOldNativeRawSiteBranchWeight432 G U y t := by
  classical
  unfold actualOldNativeRawSiteBranchWeight432
  refine Measurable.ite (success G y).measurableSet measurable_const
    (Measurable.ite (eligible G y t).measurableSet ?_ measurable_const)
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  refine Measurable.inv (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.ite (eligible G y i).measurableSet measurable_const measurable_const

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.square
#print axioms XuGap.NativeTags.eligible
#print axioms XuGap.NativeTags.site_weight
