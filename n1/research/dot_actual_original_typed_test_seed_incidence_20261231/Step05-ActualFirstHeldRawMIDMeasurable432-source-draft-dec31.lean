import ActualOldReverseHeldRawPredictorMeasurable432
import Step05ActualFirstHeldRawTaggedPhysicalBank432
import Step05ActualFirstCopiedTaggedMeasuredInputEq432

/-! Actual first used raw field Borel and actual physical MID two
half-link projection Borel, then same tagged Q/H1. No replacement
raw chart, factor or measure. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
open MeasureTheory
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

theorem actualFirstHeldCompletionMeasurable432(i:I):
    Measurable (fun z:A.used→ℝ=>actualHeldCompletion A.used z A.unused i):=by
  classical
  by_cases hi:i∈A.used
  · simpa [actualHeldCompletion,hi] using (measurable_pi_apply (⟨i,hi⟩:A.used))
  · simpa [actualHeldCompletion,hi] using (measurable_const (α:=A.used→ℝ)(a:=A.unused i))

theorem actualFirstHeldRawNativeMeasurable432:
    Measurable A.rawNative:=by
  apply measurable_pi_lambda _
  intro e
  apply actualNativeSU2FromEntriesMeasurable432
  intro i j
  unfold ActualFirstHeldPhysicalCoordinates.rawNative
  exact actualHeldFundamentalEntry_measurable432 A.w
    (fun _ :A.used→ℝ=>A.rows) (fun _ _=>measurable_const)
    (fun _=>measurable_const) (fun z=>actualHeldCompletion A.used z A.unused)
    (actualFirstHeldCompletionMeasurable432 A)
    (Real.sqrt A.y)⁻¹ (fun _=>A.Ubar) (fun _=>A.UF) A.frozen e i j
    (fun _ _ _=>measurable_const) (fun _ _ _=>measurable_const)

def actualFirstHeldNativeHalf432 (cutN:Paper.Lattice N)(b:Link N.val)(second:Bool):
    Link (N*2).val:=
  let p:= (siteEquiv N cutN b.1,b.2)
  let q:=if second then secondLink N p else firstLink N p
  ((siteEquiv (N*2) A.cut).symm q.1,q.2)

theorem actualFirstHeldRawMIDProduct432(cutN:Paper.Lattice N)(b:Link N.val)(z:A.used→ℝ):
    A.rawMID cutN z b=
      A.rawNative z (actualFirstHeldNativeHalf432 A cutN b false)*
      A.rawNative z (actualFirstHeldNativeHalf432 A cutN b true):=by
  unfold ActualFirstHeldPhysicalCoordinates.rawMID ActualFirstHeldPhysicalCoordinates.rawFine
    actualFirstHeldNativeHalf432
  simp [sourceConfig,Paper.fermionLinks,actualNativeFieldToPaper,
    firstLink,secondLink,←HeldHaar.ownerSourceMulEquiv.map_mul,
    show ∀g:SU2,sourceLink (HeldHaar.ownerLink g)=g from HeldHaar.ownerSourceMulEquiv.right_inv]

theorem actualFirstHeldRawMIDMeasurable432(cutN:Paper.Lattice N):
    Measurable (A.rawMID cutN):=by
  apply measurable_pi_lambda _
  intro b
  simp only [actualFirstHeldRawMIDProduct432]
  exact ((measurable_pi_apply _).comp (actualFirstHeldRawNativeMeasurable432 A)).mul
    ((measurable_pi_apply _).comp (actualFirstHeldRawNativeMeasurable432 A))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldRawMIDMeasurable432
