import ActualOldNativeHeldFaceWeakFromRawComparison432
import ActualOldNativeWeakPhysicalGeometry432

/-! Fixed-L coarse plaque bound on the actual output weak ball,
from genuine original noise and one raw comparison frame per
actual four-edge plaquette. Each retained boundary occurrence uses
its stored lower predecessor read. This is a weak local chart
price, not the sharp before-L Box/energy price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
variable {m:ℕ}[NeZero m]

theorem actualOldNativeHeldBallPlaquettesFromRawComparison432
    (W Q:Config m)(q:XuGap.ActualFiniteSU2OverlapU01.Site m)(D:ℕ)(A T:ℝ)(hA:0≤A)(hT:0≤T)
    (hNoise:∀e:Link m,nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D+6→
      chord (W e*(Q e)⁻¹)≤T)
    (hCompare:∀x:XuGap.ActualFiniteSU2OverlapU01.Site m,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,∃g:XuGap.ActualFiniteSU2OverlapU01.Site m→SU2,∃Qg:Config m,
      (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),
        Qg e=actualOldLocalGaugeField432 g Q e)∧
      (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),chord (Qg e)≤A)):
    ∀x:XuGap.ActualFiniteSU2OverlapU01.Site m,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup W x i j)≤4*(A+T):=by
  intro x hx i j
  obtain ⟨g,Qg,hQg,hAweak⟩:=hCompare x hx i j
  exact actualOldNativeHeldFaceWeakFromRawComparison432 W Q Qg g x i j A T hA hT hQg hAweak
    (fun e he=>hNoise e (by
      calc
        _≤nativeSupDist (toNativeSite q) (toNativeSite x)+
          nativeSupDist (toNativeSite x) (toNativeSite e.1):=actualOldNativeWeakSupTriangle432 _ _ _
        _≤(D+2)+4:=add_le_add hx (by simpa [physicalPlaquetteRoute] using
          actualOldNativeWeakReadRadius432 x (physicalPlaquetteRoute i j) e he)
        _=D+6:=by omega))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldBallPlaquettesFromRawComparison432
