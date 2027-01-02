import LiteralPatch.Mean

/-! On the nonzero-mean branch, rotate the old minimizer and compare with the inverse image of the new one. The fallback branch uses the very same selected sample. -/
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
variable (b : Link m → TagB) (hδ : G.δQ ≤ 1)

include G₀ in
theorem projected (good : rawBondOK432 G U a e)
    (good' : rawBondOK432 G (gauge g U) a e) :
    normalizedGroup (rawBondAverage432 G (gauge g U) a e)
      (rawBondOKNonzero432 G _ a e hδ good') =
    rotateBond G g e (normalizedGroup (rawBondAverage432 G U a e)
      (rawBondOKNonzero432 G _ a e hδ good)) := by
  have m := actualUniqueMean _ _ (rawBondWeightUnit432 G e)
    (rawBondOKNonzero432 G (gauge g U) a e hδ good')
  let q := normalizedGroup (rawBondAverage432 G U a e) (rawBondOKNonzero432 G _ a e hδ good)
  symm
  apply (m (rotateBond G g e q)).2
  refine le_antisymm ?_ (m _).1
  obtain ⟨p,hp⟩ := bond_onto G g e (normalizedGroup (rawBondAverage432 G (gauge g U) a e)
    (rawBondOKNonzero432 G _ a e hδ good'))
  unfold rawBondAverage432 at hp
  rw [← hp,objective G g U G₀,objective G g U G₀]
  exact (actualUniqueMean _ _ (rawBondWeightUnit432 G e)
    (rawBondOKNonzero432 G U a e hδ good) p).1

include G₀ in
theorem selected :
    rawPredictor432 G (gauge g U) a b hδ =
      gauge (induced G g) (rawPredictor432 G U a b hδ) := by
  classical
  funext e
  change rawSelectedBond432 G _ a b hδ e =
    rotateBond G g e (rawSelectedBond432 G U a b hδ e)
  unfold rawSelectedBond432
  have h := bond_test G g U G₀ a e hδ
  by_cases ok : rawBondOK432 G U a e
  · rw [dif_pos (h.mpr ok),dif_pos ok]
    exact projected G g U G₀ a e hδ ok (h.mpr ok)
  rw [dif_neg (mt h.mp ok),dif_neg ok]
  exact connector G g U G₀ a e (b e)

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.projected
#print axioms XuGap.LiteralPatch.selected
