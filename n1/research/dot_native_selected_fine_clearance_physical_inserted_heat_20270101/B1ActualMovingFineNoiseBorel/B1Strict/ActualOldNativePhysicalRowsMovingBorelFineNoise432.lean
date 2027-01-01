import ActualOldNativePhysicalRowsMovingBorelPrimitive432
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
local instance b1RowsBorelNW949FineNoise : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RowsBorelMW949FineNoise : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)
variable (Q:Z→Config M.val)(cut:ℕ)
local notation "X"=>fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut
local notation "D"=>fun x:Z=>(X x).eval

theorem actualOldNativeMovingRowFineBorel432(hU:Measurable U)(p:FC (RegisteredFace N.val)):
    Measurable (fun x:Z=>(D x).fine p):=by
  have hf(q:RegisteredFace N.val×Fin 3):Measurable (fun x:Z=>
      curvature ((X x).fineGroup q.1) q.2):=
    (actualOldNativeCurvatureColorContinuous432 q.2).measurable.comp
      (actualOldNativeFineGroupBorel432 S step row v U Ubar W Q cut hU q.1)
  by_cases h:p.2.1=0
  · simp only [Input.eval,physicalRows,h,if_true]
    change Measurable (fun x:Z=>Real.sqrt row.cdfine*curvature ((X x).fineGroup p.1) p.2.2)
    exact measurable_const.mul (hf (p.1,p.2.2))
  · simp only [Input.eval,physicalRows,h,if_false,Matrix.mulVec,dotProduct]
    apply Finset.measurable_sum
    intro q _
    exact (actualOldNativeMovingRowEllBorel432 S step row v U Ubar W Q cut hU (p.1,p.2.2) q).mul (hf q)
theorem actualOldNativeMovingRowNoiseBorel432(hQ:Measurable Q)(p:BC (RegisteredBond M.val)):
    Measurable (fun x:Z=>(D x).noise p):=by
  change Measurable (fun x:Z=>Real.sqrt step.κ*curvature ((X x).noiseGroup p.1) p.2)
  exact measurable_const.mul ((actualOldNativeCurvatureColorContinuous432 p.2).measurable.comp
    (actualOldNativeNoiseGroupBorel432 S step row v U Ubar W Q cut hQ p.1))


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowFineBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowNoiseBorel432
