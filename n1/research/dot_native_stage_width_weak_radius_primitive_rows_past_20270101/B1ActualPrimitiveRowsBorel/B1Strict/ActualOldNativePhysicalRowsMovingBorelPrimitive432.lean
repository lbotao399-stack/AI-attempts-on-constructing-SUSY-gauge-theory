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
local instance b1RowsBorelNW949Primitive : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RowsBorelMW949Primitive : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)
variable (Q:Z→Config M.val)(cut:ℕ)
local notation "X"=>fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut
local notation "D"=>fun x:Z=>(X x).eval

theorem actualOldNativeMovingRowRBorel432(hU:Measurable U)(p:RegisteredFace N.val):
    Measurable (fun x:Z=>(D x).r p):=
  XuGap.ActualFrameRowMinimizer851.actualOldCompactChordContinuous432.measurable.comp
    (actualOldNativeFineGroupBorel432 S step row v U Ubar W Q cut hU p)
theorem actualOldNativeMovingRowNBorel432(hQ:Measurable Q)(b:RegisteredBond M.val):
    Measurable (fun x:Z=>(D x).n b):=
  XuGap.ActualFrameRowMinimizer851.actualOldCompactChordContinuous432.measurable.comp
    (actualOldNativeNoiseGroupBorel432 S step row v U Ubar W Q cut hQ b)
theorem actualOldNativeMovingRowEllBorel432(hU:Measurable U)(a b:RegisteredFace N.val×Fin 3):
    Measurable (fun x:Z=>(X x).ell a b):=
  (actualOldNativeCanonicalGaugeCoefficientContinuous432
      (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot))
      cut a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2).measurable.comp hU
theorem actualOldNativeMovingRowMaskSet432(hU:Measurable U)(p:RegisteredFace N.val):
    MeasurableSet {x:Z|(D x).mask p=true}:=by
  have he:{x:Z|(D x).mask p=true}=
    ⋂ q:RegisteredFace N.val,{x:Z|(D x).r q≤v.t*Real.exp (registeredFaceDistance p q/v.rsel)}:=by
    ext x
    rw [Set.mem_iInter]
    exact retained_iff v.t v.rsel registeredFaceDistance (fun q=>(D x).r q) p
  rw [he]
  exact MeasurableSet.iInter fun q=>measurableSet_le (actualOldNativeMovingRowRBorel432 S step row v U Ubar W Q cut hU q) measurable_const

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowRBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowNBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowEllBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRowMaskSet432
