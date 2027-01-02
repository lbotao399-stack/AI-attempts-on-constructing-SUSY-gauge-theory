import XuGap.ActualFiniteSU2OverlapU01
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
structure ActualOldNativeHeldPair432 (n m:ℕ)[NeZero n][NeZero m] where
  Vstar:Config n
  Ustar:Config m
  Vf:Config n
  Vcolumn:Config n
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeHeldPair432
