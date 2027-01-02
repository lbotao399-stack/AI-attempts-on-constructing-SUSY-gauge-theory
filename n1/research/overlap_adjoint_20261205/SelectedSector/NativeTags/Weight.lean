import NativeTags.Eligible

/-! Borel coefficients for the entire physical tag tuple and for each reverse key. These stay measurable after any measurable substitution of the field. -/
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
variable [Fintype TagA] [Fintype Edge] [Fintype Face]
variable (b : Link m → TagB)

include R in
omit [Fintype TagA] [Fintype Edge] [Fintype Face] in
theorem bond_weight (e : Link m) (t : TagB) :
    Measurable fun U => actualOldNativeRawBondBranchWeight432 G U a e t := by
  classical
  exact Measurable.ite (bond_test G R a e) measurable_const measurable_const

include R in
theorem joint : Measurable fun U => actualOldNativeRawJointTagWeight432 G U a b := by
  unfold actualOldNativeRawJointTagWeight432
  exact (Finset.measurable_prod _ (fun y _ => site_weight G y (a y))).mul
    (Finset.measurable_prod _ (fun e _ => bond_weight G R a e (b e)))

include R in
theorem likelihood (k : Site m × Option (Fin 4)) :
    Measurable fun U => actualOldNativeRawReverseLikelihood432 G U a b k := by
  rcases k with ⟨y,_|i⟩
  · exact measurable_const.mul (site_weight G y (a y))
  · exact measurable_const.mul (bond_weight G R a (y,i) (b (y,i)))

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.bond_weight
#print axioms XuGap.NativeTags.joint
#print axioms XuGap.NativeTags.likelihood
