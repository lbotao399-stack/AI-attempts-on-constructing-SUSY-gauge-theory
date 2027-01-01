import ActualOldNativeRawLocalTreePredictorInvariant432
import ActualOldNativeAffectedSectorProfile432
import ActualOldNativeHeldProfileRegistration432
/-! True original input fine/noise sector profile and input Bad(U)
are invariant under the actual rooted local tree gauge, for fixed
coarse V, exact same raw Q and fixed tags. Coordinate radial
broad/Haar profile is NOT asserted gauge invariant before quotient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance b1SectorTreeNW9452:NeZero N.val:=⟨N.ne_zero⟩
local instance b1SectorTreeMW9452:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeRawFineBadGauge432(g:Site N.val→SU2)(U:Config N.val)(t:ℝ)(x:Site N.val):
    actualOldNativeFineBad432 (actualOldLocalGaugeField432 g U) t x=actualOldNativeFineBad432 U t x:=by
  classical
  unfold actualOldNativeFineBad432
  simp_rw [actualOldLocalGaugePlaquetteChord432]

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
 (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(χ:ℝ→ℝ)(aF aN:ℝ)
theorem actualOldNativeOriginalSectorFineGauge432(g:Site N.val→SU2):
    actualOldNativeOriginalSectorProduct432 S step row v (actualOldLocalGaugeField432 g U) Ubar W Q cut Sf Sn χ aF aN=
      actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN:=by
  have hF(p:RegisteredFace N.val):actualOldNativeFineSectorFactor432 S step row v
      (actualOldLocalGaugeField432 g U) Ubar W Q cut Sf χ aF p=
        actualOldNativeFineSectorFactor432 S step row v U Ubar W Q cut Sf χ aF p:=by
    classical
    have h:chord ((registeredOrdinaryInput S step row v (actualOldLocalGaugeField432 g U) Ubar W Q cut).fineGroup p)=
        chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p):=
      actualOldLocalGaugePlaquetteChord432 g U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)
    unfold actualOldNativeFineSectorFactor432
    rw [h]
  have hN(p:RegisteredBond M.val):actualOldNativeNoiseSectorFactor432 S step row v
      (actualOldLocalGaugeField432 g U) Ubar W Q cut Sn χ aN p=
        actualOldNativeNoiseSectorFactor432 S step row v U Ubar W Q cut Sn χ aN p:=rfl
  unfold actualOldNativeOriginalSectorProduct432
  simp_rw [hF,hN]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFineBadGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalSectorFineGauge432
