import ActualOldOrderedFullQuarterRow432

/-! Exact original ordered raw contact is canceled before the
complete filled-bra coefficient read, not just for the physical
occupied ket. This is the bare centered Words(1) source. -/
noncomputable section
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
open OrderedIndex LatticeDag.Ordered
open LatticeGap (Obs Raw polyAt)
namespace ColumnTwist
variable {n:ℕ}[NeZero n]

theorem actualOldOrderedFullCenteredRow432 (P:Obs n)(s:State (Slot n)):
    readObs (vacuumF n) true (order P) occupation s=
      readObs (vacuumF n) false P occupation s:=by
  apply actualOldFilledRowSeparation432
  intro K
  exact contact_reading (vacuumF n) (bit_filled _) P K

theorem actualOldOrderedPhysicalCenteredRow432 (a:ℝ)(U:Config n)(x:Site n)(P:Raw)
    (s:State (Slot n)):
    readObs (vacuumF n) true (order (polyAt a U x P)) occupation s=
      readObs (vacuumF n) false (polyAt a U x P) occupation s:=
  actualOldOrderedFullCenteredRow432 _ _

end ColumnTwist
