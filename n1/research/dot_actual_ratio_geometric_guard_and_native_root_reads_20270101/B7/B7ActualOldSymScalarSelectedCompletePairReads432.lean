import ActualOldCumulativeGraphScalarHeldFamily432
import ActualOldStationaryScalarAveragedRJRead432
import ActualOldHistorySymLiteralTrialFlatContourRead432

/-! Complete selected scalar pair loop registration extension
before any physical projected graph. Original external
RootRead retained, and actual true R/J two-loop reads
(including prior old coordinate shift) appended explicitly.
Actual path shape and fixed original reads are preserved.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read Chart:Type}
variable (B:Chart→ActualOrdinaryCumulativeHeldBundle N M Read)
variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (gaugeIn gaugeOut:List ActualOrdinaryHistoryStep)(σin σout:ℝ)
variable (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
variable (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
variable (a lo hi:ℝ)
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (K:∀z,Finset (ActualOrdinaryCompressionLogKey (B z)))
variable (Scl:Chart→PathMatrix (Slot M) (Slot M))
variable (rX:∀z,ActualStationaryLink N→List Read)
variable (rUs:∀z,ActualStationaryLink M→List Read)
variable (rCl:∀z i j,(Scl z).Path i j→List Read)
local notation "P" z=>actualOldCumulativeScalarSelectedBank432 B s cutF cutC gaugeIn gaugeOut
  σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl z
local notation "cshift" => (fun _=>(((s.L-1)/2:ℕ):ZMod N.val):Paper.Lattice N)
local notation "rOld" z=>fun e:ActualStationaryLink N=>rX z (e.1+cshift,e.2)
local notation "ReadS"=>actualOldCumulativeScalarSelectedReads432 B s cutF cutC gaugeIn gaugeOut
  σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs rCl

/-- Actual complete two based-loop queries on the selected
R/J and prior own-coordinate Iin branches. Keep the previous
external RootRead list independently; this is an explicit
corrected physical registration, not an imagined equality
with its unrecovered source definition. -/
def actualOldScalarSelectedPairExtraReads432(z:Chart)(i j:Slot M)(p:(P z).Path i j):List Read:=
  match p with
  | .inl (.inl (.inl (.inl k)))=>
      actualOldScalarRHCompleteRead432 (rUs z) incOut keepRo k.val
  | .inl (.inl (.inl (.inr k)))=>
      actualOldScalarJHCompleteRead432 (rUs z) keepJo k.val
  | .inl (.inl (.inr _))=>[]
  | .inl (.inr _)=>[]
  | .inr k=>match k.val.2 with
    | .inl q=>actualOldScalarRHCompleteRead432 (rOld z) incIn keepRi q.val
    | .inr q=>actualOldScalarJHCompleteRead432 (rOld z) keepJi q.val

def actualOldScalarSelectedCompleteReads432(z:Chart)(i j:Slot M)(p:(P z).Path i j):List Read:=
  ReadS z i j p++actualOldScalarSelectedPairExtraReads432 B s cutF cutC gaugeIn gaugeOut
    σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo K Scl rX rUs z i j p


end
end Step17Source.Occupied.Marked
