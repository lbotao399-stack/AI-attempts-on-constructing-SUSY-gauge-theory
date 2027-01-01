import ActualOldNativePhysicalRowsMovingBorelFineNoise432
import ActualOldNativeGaugePhysicalCoefficientBorel432
import ActualOldNativeSectorProductBorel432
import ActualOldRegisteredOrdinaryInputCoreUnified432
/-! Borel actual six-row varying raw field. Ell is the actual finite
lifted canonical coefficient, M/N/out rows stay at same copied V,
and relaxed retained mask is the actual finite closed comparisons. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {Z:Type}[MeasurableSpace Z]
variable {N M:ℕ+}
local instance b1RowsBorelNW949FineBase : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RowsBorelMW949FineBase : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)
variable (Q:Z→Config M.val)(cut:ℕ)
local notation "X"=>fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut
local notation "D"=>fun x:Z=>(X x).eval

theorem actualOldNativeMovingFineBaseBorel432(hU:Measurable U)(p:RegisteredFace N.val):
    Measurable (fun x:Z=>fineBase (D x) p):=by
  have hr:=actualOldNativeMovingRowRBorel432 S step row v U Ubar W Q cut hU p
  have hm:=actualOldNativeMovingRowMaskSet432 S step row v U Ubar W Q cut hU p
  have hc:Measurable (fun x:Z=>clipped row.cdfine v.bf v.t ((D x).r p)):=by
    unfold clipped
    exact (measurable_const.mul (hr.pow_const 2)|>.div_const 2).ite
      (measurableSet_le hr measurable_const) (measurable_const.mul hr)
  have hf:Measurable (fun x:Z=>(∑c:Fin 3,((D x).fine (p,1,c))^2)/2):=
    (Finset.measurable_sum _ (fun c _=>(actualOldNativeMovingRowFineBorel432 S step row v U Ubar W Q cut hU (p,1,c)).pow_const 2)).div_const 2
  unfold fineBase
  exact hc.add (hf.ite hm measurable_const)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingFineBaseBorel432
