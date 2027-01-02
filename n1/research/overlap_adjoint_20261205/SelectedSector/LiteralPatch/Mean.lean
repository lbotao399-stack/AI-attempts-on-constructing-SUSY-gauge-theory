import LiteralPatch.Bonds

/-! The true weighted test is equivalent to the existence of a competitor with the prescribed Wilson cost. Use the inverse change of competitor on the rotated side. -/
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

theorem chord_rotate (p q r s : SU2) :
    chord (p*q*r⁻¹*(p*s*r⁻¹)⁻¹) = chord (q*s⁻¹) := by
  rw [show p*q*r⁻¹*(p*s*r⁻¹)⁻¹ = p*(q*s⁻¹)*p⁻¹ by group,chordConj]

include G₀ in
omit [Nonempty Box] in
theorem objective (q : SU2) :
    actualObjective (rawConnector432 G (gauge g U) a e) (rawBondWeight432 G e)
      (rotateBond G g e q) =
      actualObjective (rawConnector432 G U a e) (rawBondWeight432 G e) q := by
  simp only [actualObjective,connector G g U G₀,rotateBond,chord_rotate]

variable (hδ : G.δQ ≤ 1)

include G₀ hδ in
theorem bond_test : rawBondOK432 G (gauge g U) a e ↔ rawBondOK432 G U a e := by
  rw [rawBondOKActualCost432 _ _ _ _ hδ,rawBondOKActualCost432 _ _ _ _ hδ]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨p,rfl⟩ := bond_onto G g e q
    rw [objective G g U G₀] at h
    exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    exact ⟨rotateBond G g e p,by rw [objective G g U G₀]; exact h⟩

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.chord_rotate
#print axioms XuGap.LiteralPatch.objective
#print axioms XuGap.LiteralPatch.bond_test
