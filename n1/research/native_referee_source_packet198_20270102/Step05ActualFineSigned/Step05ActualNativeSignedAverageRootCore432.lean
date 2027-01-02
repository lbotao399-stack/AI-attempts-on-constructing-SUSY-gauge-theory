import Step05ActualNativeSignedPolarBasis432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (N:ℕ+)
local instance signedAverageCoreN:NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "H"=>RawTopOrdinarySignedChannel432
local notation "RR"=>Site N.val
def rawTopNativeSignedTensorPullback432{k:ℕ}{R:Type}(T:R→(Fin k→S)→ℝ)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)(x:R)(q:Fin k→S):ℝ:=
  let E:=rawTopNativeSignedStoredSlotEquiv432 N cut center h
  let r:=fun j=>E.symm (q j)
  T x r * ∏j:Fin k,(if h.2 (r j).1.2 then 1 else -1:ℝ)


variable {k:ℕ}
def rawTopNativeSignedAverageRootTensor432(T:RR→(Fin k→S)→ℝ)(cut center:RawTopOrdinaryCoordinate432 N)
    (r:H×RR)(q:Fin k→S):ℝ:=
  (Fintype.card H:ℝ)⁻¹*rawTopNativeSignedTensorPullback432 N T cut center r.1 r.2 q


end Step17Source.Occupied.Marked
