import LiteralPatch.Predictor

/-! Pass from pathwise covariance to exact invariance of the shared tag probabilities and each original reverse relative likelihood, at fixed labels. -/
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
variable [Fintype TagA] [Fintype Edge] [Fintype Face]

include D in
omit [Fintype Patch] [Fintype Order] [Nonempty Order] in
theorem site_weight (y : Site m) (v : TagA) :
    actualOldNativeRawSiteBranchWeight432 G (gauge g U) y v =
      actualOldNativeRawSiteBranchWeight432 G U y v := by
  classical
  have eq : rawSiteEligible432 G (gauge g U) y = rawSiteEligible432 G U y :=
    funext fun t => propext (eligibility G D g U y t)
  simp only [actualOldNativeRawSiteBranchWeight432,test G D,eq]

variable [NeZero m] [Fintype TagB] [Fintype Box] [Nonempty Box]
variable (G₀ : Aligned G) (a : Site m → TagA) (b : Link m → TagB) (hδ : G.δQ ≤ 1)

include G₀ hδ in
omit [Fintype TagA] [Fintype Edge] [Fintype Face] in
theorem bond_weight (e : Link m) (t : TagB) :
    actualOldNativeRawBondBranchWeight432 G (gauge g U) a e t =
      actualOldNativeRawBondBranchWeight432 G U a e t := by
  classical
  simp only [actualOldNativeRawBondBranchWeight432,bond_test G g U G₀ a e hδ]

include G₀ hδ in
theorem joint :
    actualOldNativeRawJointTagWeight432 G (gauge g U) a b =
      actualOldNativeRawJointTagWeight432 G U a b := by
  simp only [actualOldNativeRawJointTagWeight432,site_weight G G₀.toEndpoints,
    bond_weight G g U G₀ a hδ]

include G₀ hδ in
theorem key (k : Site m × Option (Fin 4)) :
    actualOldNativeRawReverseLikelihood432 G (gauge g U) a b k =
      actualOldNativeRawReverseLikelihood432 G U a b k := by
  rcases k with ⟨y,_|i⟩ <;>
    simp only [actualOldNativeRawReverseLikelihood432,actualOldNativeRawSiteRelativeLikelihood432,
      actualOldNativeRawBondRelativeLikelihood432,site_weight G G₀.toEndpoints,
      bond_weight G g U G₀ a hδ]

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.site_weight
#print axioms XuGap.LiteralPatch.bond_weight
#print axioms XuGap.LiteralPatch.joint
#print axioms XuGap.LiteralPatch.key
