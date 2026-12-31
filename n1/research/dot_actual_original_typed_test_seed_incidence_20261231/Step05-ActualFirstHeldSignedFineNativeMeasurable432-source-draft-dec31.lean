import Step05ActualFirstHeldRawMIDMeasurable432
import ActualOldReverseHeldTaggedSixEnergyMeasurable432
import ActualFirstSignedPhysicalStoredRead432

/-! Same stored physical fine signed map before all first raw
energy evaluation. Genuine hard2 odd pivot, positive/inverse
coordinate map; no assumed hard parity covariance of parent. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstSignedFineNativeStored432(cutFine:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(e:Link (N*2).val):Link (N*2).val:=
  let q:=actualFirstSignedFineStoredAt432 N h center (siteEquiv (N*2) cutFine e.1,e.2)
  ((siteEquiv (N*2) cutFine).symm q.1,q.2)

def actualFirstSignedFineNativeField432(cutFine:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(U:Config (N*2).val):Config (N*2).val:=
  sourceConfig (N*2) cutFine
    (actualFirstSignedFinePullFieldAt432 N h center (actualNativeFieldToPaper (N*2) cutFine U))

theorem actualFirstSignedFineNativeFieldRead432(cutFine:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(U:Config (N*2).val)(e:Link (N*2).val):
    actualFirstSignedFineNativeField432 N cutFine center h U e=
      if h.2 e.2 then U (actualFirstSignedFineNativeStored432 N cutFine center h e)
      else (U (actualFirstSignedFineNativeStored432 N cutFine center h e))⁻¹ := by
  let m:=HeldHaar.ownerSourceMulEquiv
  have hm:∀u:SU2,sourceLink (HeldHaar.ownerLink u)=u:=m.right_inv
  by_cases hs:h.2 e.2
  · simp [actualFirstSignedFineNativeField432,sourceConfig,
      actualFirstSignedFinePullFieldAt432,actualNativeFieldToPaper,
      actualFirstSignedFineNativeStored432,hs,hm]
  · simp [actualFirstSignedFineNativeField432,sourceConfig,
      actualFirstSignedFinePullFieldAt432,actualNativeFieldToPaper,
      actualFirstSignedFineNativeStored432,hs,←m.map_inv,hm]

theorem actualFirstSignedFineNativeFieldContinuous432
    (cutFine:Paper.Lattice(N*2))(center:Paper.Lattice N)(h:ActualFirstSignedChannel432):
    Continuous (actualFirstSignedFineNativeField432 N cutFine center h):=by
  apply continuous_pi
  intro e
  simp only [actualFirstSignedFineNativeFieldRead432]
  by_cases hs:h.2 e.2
  · simpa [hs] using continuous_apply (actualFirstSignedFineNativeStored432 N cutFine center h e)
  · simpa [hs] using (continuous_apply (actualFirstSignedFineNativeStored432 N cutFine center h e)).inv

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSignedFineNativeFieldRead432
