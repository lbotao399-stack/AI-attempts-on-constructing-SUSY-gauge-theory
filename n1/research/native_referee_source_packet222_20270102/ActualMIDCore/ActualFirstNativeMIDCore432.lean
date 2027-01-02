import ActualFirstNativeFieldToPaper432
import ActualFirstRawMIDFromNativeMeasurable432
/-! Original FIRST repaired pair, actual raw 2N field is repaired
BEFORE true hard MID product Q_h. Same scheduled finite cell
selection and original physical Haar frame convention; two distinct
MID clip fields use the same RAW auxiliary undo frame. The P0\ncommon aligned field uses raw MID for outer undo and repaired\nMID for inner frame, exactly corrected first source p189. No ordinary
one-grid repaired V substitution. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open MeasureTheory
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstNativeMID432(U:Config (N*2).val):Config N.val:=
  actualFirstRawMIDConfig432 N cutN (actualFirstNativeFieldToPaper432 (N*2) cutF U)

theorem actualFirstNativeMIDReadEq432(U V:Config (N*2).val)(e:Link N.val)
    (h:∀q∈actualFirstMIDHardReadSet432 N cutF cutN e,U q=V q):
    actualFirstNativeMID432 N cutF cutN U e=actualFirstNativeMID432 N cutF cutN V e:=by
  unfold actualFirstNativeMID432
  apply actualFirstMIDNativeLinkLocal432 N cutF cutN _ _ e
  intro q hq
  rw [actualFirstNativeFieldSourceInverse432,actualFirstNativeFieldSourceInverse432]
  exact h q hq

theorem actualFirstNativeMIDMeasurable432 {Z:Type}[MeasurableSpace Z]
    (U : Z → Config (N*2).val)(hU:Measurable U):
    Measurable (fun z=>actualFirstNativeMID432 N cutF cutN (U z)):=by
  unfold actualFirstNativeMID432
  apply actualFirstRawMIDFromNativeMeasurable432 N cutF cutN (fun z=>actualFirstNativeFieldToPaper432 (N*2) cutF (U z))
  simp_rw [actualFirstNativeFieldSourceInverse432]
  exact hU

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeMIDReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeMIDMeasurable432
