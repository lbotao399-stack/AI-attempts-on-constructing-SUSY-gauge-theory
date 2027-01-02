import ActualOwnerSourceGroupCore432

/-! Exact actual native field to Paper reindex extracted from
the original physical repair pair. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
/-- Actual native field read back to the author physical lattice;
the exact group inverse reindex uses ownerLink, not a new SU2 chart. -/
def actualNativeFieldToPaper (N:ℕ+)(cut:Paper.Lattice N)(V:Config N.val):
    Paper.GaugeField N:=
  fun e=>HeldHaar.ownerLink (V ((siteEquiv N cut).symm e.1,e.2))

theorem actualNativeFieldToPaper_reindex (N:ℕ+)(cut:Paper.Lattice N)(V:Config N.val):
    sourceConfig N cut (actualNativeFieldToPaper N cut V)=V:=by
  funext e
  simp [sourceConfig,actualNativeFieldToPaper,
    show ∀v:SU2,sourceLink (HeldHaar.ownerLink v)=v from HeldHaar.ownerSourceMulEquiv.right_inv]

end Step17Source.Occupied.Marked
