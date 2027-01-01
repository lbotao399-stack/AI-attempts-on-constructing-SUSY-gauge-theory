import ActualOldLocalGaugeStoredTransportCore432
import ActualOldNativeSinePathQuadraticCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators
variable {m:ℕ}[NeZero m]
/-- At fixed L on an unaffected raw weak box, use one common
physical comparison gauge for all four true coarse bond endpoint
frames. The sharp before-L Box price is not required for this
weaker local held plaquette bound. -/
theorem actualOldNativeHeldFaceWeakFromRawComparison432
    (W Q Qg:Config m)(g:Site m→SU2)(x:Site m)(i j:Fin 4)
    (A T:ℝ)(hA:0≤A)(hT:0≤T)
    (hQGauge:∀e∈actualRouteReads x (physicalPlaquetteRoute i j),
      Qg e=actualOldLocalGaugeField432 g Q e)
    (hQWeak:∀e∈actualRouteReads x (physicalPlaquetteRoute i j),chord (Qg e)≤A)
    (hNoise:∀e∈actualRouteReads x (physicalPlaquetteRoute i j),chord (W e*(Q e)⁻¹)≤T):
    chord (plaquetteGroup W x i j)≤4*(A+T):=by
  have hW:∀e∈actualRouteReads x (physicalPlaquetteRoute i j),
      chord (actualOldLocalGaugeField432 g W e)≤A+T:=by
    intro e he
    have hRel:chord (actualOldLocalGaugeField432 g W e*(Qg e)⁻¹)=chord (W e*(Q e)⁻¹):=by
      rw [hQGauge e he]
      unfold actualOldLocalGaugeField432
      rw [show (g e.1*W e*(g (advance e.1 e.2))⁻¹)*(g e.1*Q e*(g (advance e.1 e.2))⁻¹)⁻¹=
        g e.1*(W e*(Q e)⁻¹)*(g e.1)⁻¹ by group,chordConj]
    have hAdd:=nativeChordMul (actualOldLocalGaugeField432 g W e*(Qg e)⁻¹) (Qg e)
    rw [show (actualOldLocalGaugeField432 g W e*(Qg e)⁻¹)*Qg e=actualOldLocalGaugeField432 g W e by group,hRel] at hAdd
    exact hAdd.trans (by linarith [hNoise e he,hQWeak e he])
  have hp:=actualOldLocalWeakRouteChord432 (actualOldLocalGaugeField432 g W) x (physicalPlaquetteRoute i j)
    (A+T) (add_nonneg hA hT) hW
  rw [actualPlaquetteTransport,actualOldLocalGaugePlaquetteChord432] at hp
  simpa [physicalPlaquetteRoute] using hp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFaceWeakFromRawComparison432
