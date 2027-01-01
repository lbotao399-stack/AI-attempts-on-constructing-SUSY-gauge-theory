import B7ActualOldStartupRepairedReferenceWick432
import ActualKernelReindex

/-! Exact old native-to-Paper Wilson H rebind for the same actual startup
repaired field via the previous literal kernel theorem. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldStartupRepairedWilsonHEq432
    (cut:Paper.Lattice N)(Vstar:Config N.val):
    actualBareCutH cut (actualNativeFieldToPaper N cut Vstar)=
      reindexOp N cut (wilsonH Vstar):=by
  unfold actualBareCutH
  rw [←hermitian_equal N cut,actualNativeFieldToPaper_reindex]

theorem actualOldStartupRepairedPolarityEq432
    (cut:Paper.Lattice N)(Vstar:Config N.val):
    YM.CF.polarity (actualBareCutH cut (actualNativeFieldToPaper N cut Vstar))=
      reindexOp N cut (polarity (wilsonH Vstar)):=by
  rw [actualOldStartupRepairedWilsonHEq432,polarity_equal]

end
end Step17Source.Occupied.Marked
