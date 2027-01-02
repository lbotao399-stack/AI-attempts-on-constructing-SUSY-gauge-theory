import ActualFirstXiNativeScheduledReferenceRead432
import ActualFirstNativeMIDReadEqOfClosure432
/-! Actual raw hard MID reference read closure, every one of the two
same raw hard halves uses its actual periodic Xi owner cell. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
 XuGap.ActualNativeSignedRootedPredictor851 MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (C0 H:ℕ)(h0:0<C0)(hH:0<H)
variable (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<(N*2).val)
variable (ξf:DisplacementFields (n:=(N*2).val) (384*(1000*H))×ScaledMarks (N*2).val PhysicalSignedTagGroup)
variable (hf:0 < instructionLaw (384*(1000*H)) ξf)
variable (R:ℕ→ℝ)(s:Finset SU2)



local notation "CF"  =>  actualFirstXiNativeCellComplex432 C0 H h0 hH hRoom hFine ξf hf
def actualFirstXiNativeReferenceMIDReads432(e:Link N.val):Finset (Link (N*2).val):=
  (actualFirstMIDHardReadSet432 N cutF cutN e).biUnion (fun q => (CF).closure ((CF).owns q))
variable (gF:XuGap.ActualFiniteSU2OverlapU01.Site (N*2).val→SU2)
local notation "RF" => fun U => actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hFine ξf hf R s U gF
local notation "Vs" => fun U => actualFirstNativeMID432 N cutF cutN (RF U)
variable (U U':Config (N*2).val)
def actualFirstXiNativeReferenceMIDReadEq432(e:Link N.val):=
  actualFirstNativeMIDReadEqOfClosure432 N cutF cutN U U' (RF U) (RF U')
    (fun q=>(CF).closure ((CF).owns q))
    (fun q h=>actualFirstXiNativeScheduledReferenceReadEq432 C0 H h0 hH hRoom hFine ξf hf R s U U' gF q h) e
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstXiNativeReferenceMIDReadEq432
