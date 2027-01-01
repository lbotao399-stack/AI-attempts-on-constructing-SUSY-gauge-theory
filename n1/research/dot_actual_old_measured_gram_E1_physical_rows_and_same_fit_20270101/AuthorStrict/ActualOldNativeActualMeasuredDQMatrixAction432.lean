import ActualOldNativeMeasuredDQMatrixAction432
import ActualOldFlatProtectedMeanTangent432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
open scoped BigOperators
/-- Literal native actual flat measured DQ on every original physical
stored input and color; full cochain action with no derivative premise. -/
theorem actualOldNativeActualMeasuredDQMatrixAction432
    (hL:0<L)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hzL:D.zL=0)(hzR:D.zR=0)(A:ActualOldDirectCol432 N→ℝ)(c:Fin 3):
    (∑q:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1) D c q*A q)=
      actualFirstRecordRootedBondLinear432 D (fun e=>A (e,c)):=
  actualOldNativeMeasuredDQMatrixAction432 D A c
    (fun q=>actualOldDirectFlatMeasuredDQ432 N hL D hzL hzR q c)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActualMeasuredDQMatrixAction432
