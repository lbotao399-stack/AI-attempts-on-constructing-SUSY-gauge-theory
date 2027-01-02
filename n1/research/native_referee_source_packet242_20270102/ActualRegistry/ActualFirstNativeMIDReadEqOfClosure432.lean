import ActualFirstNativeMIDCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
theorem actualFirstNativeMIDReadEqOfClosure432
    (U U' V V':Config (N*2).val)(reads:Link (N*2).val→Finset (Link (N*2).val))
    (hV:∀q,(∀l∈reads q,U l=U' l)→V q=V' q)(e:Link N.val)
    (hU:∀l∈(actualFirstMIDHardReadSet432 N cutF cutN e).biUnion reads,U l=U' l):
    actualFirstNativeMID432 N cutF cutN V e=actualFirstNativeMID432 N cutF cutN V' e:=by
  apply actualFirstNativeMIDReadEq432
  intro q hq
  exact hV q (fun l hl=>hU l (Finset.mem_biUnion.mpr ⟨q,hq,hl⟩))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeMIDReadEqOfClosure432
