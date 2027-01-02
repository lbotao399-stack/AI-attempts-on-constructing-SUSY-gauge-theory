import ActualOldNativeFirstSignedRawMIDRead432
import Mathlib.MeasureTheory.Group.Arithmetic
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
noncomputable section
variable {Z:Type}[MeasurableSpace Z]
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Actual first same drawn raw physical field read through both hard
stored halves. No measurability of independent MID or predictor. -/
theorem actualFirstRawMIDFromNativeMeasurable432(U:Z→Paper.GaugeField (N*2))
    (hU:Measurable (fun z=>sourceConfig (N*2) cutF (U z))):
    Measurable (fun z=>actualFirstRawMIDConfig432 N cutN (U z)):=by
  apply measurable_pi_lambda
  intro e
  let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))
  have he:(fun z=>actualFirstRawMIDConfig432 N cutN (U z) e)=
      fun z=>sourceConfig (N*2) cutF (U z) (x,e.2)*
        sourceConfig (N*2) cutF (U z) (advance x e.2,e.2):=by
    funext z
    exact actualFirstMIDNativeLinkRead432 N cutF cutN (U z) e
  rw [he]
  exact ((measurable_pi_apply (x,e.2)).comp hU).mul
    ((measurable_pi_apply (advance x e.2,e.2)).comp hU)
theorem actualFirstSignedFineFromNativeMeasurable432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Z→Paper.GaugeField (N*2))
    (hU:Measurable (fun z=>sourceConfig (N*2) cutF (U z))):
    Measurable (fun z=>sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h center (U z))) :=by
  apply measurable_pi_lambda
  intro e
  by_cases he:h.2 e.2
  · simp_rw [actualFirstSignedFineNativeFieldRead432,if_pos he]
    exact (measurable_pi_apply (actualFirstSignedFineNativeStored432 N cutF center h e)).comp hU
  · simp_rw [actualFirstSignedFineNativeFieldRead432,if_neg he]
    exact ((measurable_pi_apply (actualFirstSignedFineNativeStored432 N cutF center h e)).comp hU).inv

theorem actualFirstCoarseSignedFieldMeasurable432 {m:ℕ}[NeZero m]
    (h:ActualFirstSignedChannel432) (V : Z → Config m)(hV:Measurable V):
    Measurable (fun z=>actualOldNativeSignedPhysicalField432 h (V z)):=by
  apply measurable_pi_lambda
  intro e
  by_cases he:h.2 e.2
  · simp only [actualOldNativeSignedPhysicalField432,if_pos he]
    exact (measurable_pi_apply (actualOldNativeSignedPhysicalStored432 h e)).comp hV
  · simp only [actualOldNativeSignedPhysicalField432,if_neg he]
    exact ((measurable_pi_apply (actualOldNativeSignedPhysicalStored432 h e)).comp hV).inv

#print axioms actualFirstRawMIDFromNativeMeasurable432
#print axioms actualFirstSignedFineFromNativeMeasurable432
#print axioms actualFirstCoarseSignedFieldMeasurable432
end
end Step17Source.Occupied.HardTwo
