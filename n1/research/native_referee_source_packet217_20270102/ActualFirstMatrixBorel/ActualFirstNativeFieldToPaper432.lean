import ActualOldNativeFirstSignedRawMIDRead432
/-! Exact original native→Paper inverse of the same physical cut
and group conversion used by sourceConfig. Held standardized native
raw fields can feed literal first hard MID and all-H records without
an independently fitted Paper field. -/
namespace Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSU2HaarU01 (mat mat_mem_special mat_injective)
noncomputable section

def actualFirstNativeLinkToPaper432(g:XuGap.ActualSU2HaarU01.SU2):Paper.SU2:=
  ⟨mat g, mat_mem_special g⟩

theorem actualFirstNativeLinkSourceInverse432(g:XuGap.ActualSU2HaarU01.SU2):
    sourceLink (actualFirstNativeLinkToPaper432 g)=g:=by
  apply mat_injective
  rfl

theorem actualFirstNativeLinkPaperInverse432(g:Paper.SU2):
    actualFirstNativeLinkToPaper432 (sourceLink g)=g:=by
  apply Subtype.ext
  rfl

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualFirstNativeFieldToPaper432(cut:Paper.Lattice N)(U:Config N.val):Paper.GaugeField N:=
  fun e=>actualFirstNativeLinkToPaper432 (U ((siteEquiv N cut).symm e.1,e.2))

theorem actualFirstNativeFieldSourceInverse432(cut:Paper.Lattice N)(U:Config N.val):
    sourceConfig N cut (actualFirstNativeFieldToPaper432 N cut U)=U:=by
  funext e
  simp [sourceConfig,actualFirstNativeFieldToPaper432,actualFirstNativeLinkSourceInverse432]

theorem actualFirstNativeFieldPaperInverse432(cut:Paper.Lattice N)(U:Paper.GaugeField N):
    actualFirstNativeFieldToPaper432 N cut (sourceConfig N cut U)=U:=by
  funext e
  simp [sourceConfig,actualFirstNativeFieldToPaper432,actualFirstNativeLinkPaperInverse432]

end
end Step17Source.Occupied.Reindex
#print axioms Step17Source.Occupied.Reindex.actualFirstNativeLinkSourceInverse432
#print axioms Step17Source.Occupied.Reindex.actualFirstNativeLinkPaperInverse432
#print axioms Step17Source.Occupied.Reindex.actualFirstNativeFieldSourceInverse432
#print axioms Step17Source.Occupied.Reindex.actualFirstNativeFieldPaperInverse432
