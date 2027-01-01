import Step05ActualFirstHeldNativeRawSmallLog432
import Step05ActualFirstMixedHeldZCenter432

/-! Exact original first wrapper re-entry. The original bundled
ActualFirstSelectedHeldWickSource432 defines rawNative literally
by actualHeldNativeField; no independent physical raw law.
The strict held chart radius is only on relevant actual draws. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {N:ℕ+}{I RR X:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (B:X→ActualFirstHeldPhysicalCoordinates N I RR)
variable (R:ActualFirstMixedHeldLinkReceipt432 A B)

def actualFirstHeldNativeRadius432(z:Used→ℝ)(e:Link (N*2).val):ℝ:=
  Real.sqrt (∑d:Fin 3,(actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
    (actualHeldCompletion A.used z A.unused) (e,d))^2)

theorem actualFirstRawNativeSmallLogAt432(z:Used→ℝ)(i:Used)
    (hfree:A.frozen (A.w.loc i.val).1=false)
    (hsmall:actualFirstHeldNativeRadius432 A z (A.w.loc i.val).1<Real.pi/2):
    actualOldSmallLog432 (A.rawNative z (A.w.loc i.val).1*
      (A.Ubar (A.w.loc i.val).1)⁻¹) (A.w.loc i.val).2=
    A.w.mean A.rows i.val+(Real.sqrt A.y)⁻¹*z i:=by
  exact actualFirstHeldNativeRawSmallLog432 A.w A.rows (Real.sqrt A.y)⁻¹
    A.Ubar A.UF A.frozen A.used z A.unused i hfree hsmall

theorem actualFirstMixedHeldZCenterExact432(z:Used→ℝ)(x0:X)(hBase:B x0=A)
    (hsmall:∀e∈R.held,actualFirstHeldNativeRadius432 A z e<Real.pi/2):
    actualFirstMixedHeldZ432 A B R z x0=z:=by
  apply actualFirstMixedHeldZCenter432 A B R z x0 hBase A.hy
  intro i hi
  exact actualFirstRawNativeSmallLogAt432 A z i
    (R.notFrozen _ hi) (hsmall _ hi)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawNativeSmallLogAt432
#print axioms Step17Source.Occupied.Marked.actualFirstMixedHeldZCenterExact432
