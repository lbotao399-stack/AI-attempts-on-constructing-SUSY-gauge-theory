import LiteralPatch.Gauge

/-! The frame tests and the axial selection inequality use gauge-invariant chords. Each dressed pair transforms by a single conjugation at the coarse root. -/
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

theorem dressing (a b c x u y : SU2) :
    chord (a*x*b⁻¹ * (b*u*c⁻¹) * (a*y*c⁻¹)⁻¹) = chord (x*u*y⁻¹) := by
  rw [show a*x*b⁻¹ * (b*u*c⁻¹) * (a*y*c⁻¹)⁻¹ = a*(x*u*y⁻¹)*a⁻¹ by group,chordConj]

include D in
theorem pair (y : Site m) (i j : Patch) (o : Order) :
    rawPair432 G (gauge g U) y i j o =
    g (G.site y i) * rawPair432 G U y i j o * (g (G.site y j))⁻¹ := by
  rw [rawPair432,rotate_path,D.reach,rawPair432]

include D in
theorem preliminary (y : Site m) (i : Patch) (o : Order) :
    rawRoot432 G (gauge g U) y i o = induced G g y * rawRoot432 G U y i o * (g (G.site y i))⁻¹ := by
  rw [rawRoot432,rotate_path,D.preliminary,rawRoot432,induced]

include D in
theorem test (y : Site m) : rawSiteOK432 G (gauge g U) y ↔ rawSiteOK432 G U y := by
  simp only [rawSiteOK432,preliminary G D g U,pair G D g U,dressing]

include D in
theorem axial (y : Site m) (a : TagA) (i : Patch) :
    rawAxial432 G (gauge g U) y a i =
      induced G g y * rawAxial432 G U y a i * (g (G.site y i))⁻¹ := by
  simp only [rawAxial432,induced,rotate_path,D.axial]
  group

include D in
theorem eligibility [Fintype Edge] [Fintype Face] (y : Site m) (a : TagA) :
    rawSiteEligible432 G (gauge g U) y a ↔ rawSiteEligible432 G U y a := by
  unfold rawSiteEligible432
  simp only [rotate_face,axial G D g U,PatchGap.gauge,D.internal,dressing]

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.dressing
#print axioms XuGap.LiteralPatch.pair
#print axioms XuGap.LiteralPatch.preliminary
#print axioms XuGap.LiteralPatch.test
#print axioms XuGap.LiteralPatch.axial
#print axioms XuGap.LiteralPatch.eligibility
