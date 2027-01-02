import ActualFirstNativeHardLiftedFlat432
import OriginalActualNativeGroupedPathPrice851

/-! Actual raw doubled hard stored read roster of an actual signed
MID word. Each actual positive MID stored link has its genuine two
raw halves in the doubled signed physical path, including reverse
order for negative steps. No shortest path substitution or dropped
occurrence. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstHardExpandLength432(p:List Step):
    (actualFirstHardExpandPath432 p).length=2*p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>
    change ([s,s]++actualFirstHardExpandPath432 p).length=2*(p.length+1)
    rw [List.length_append,ih]
    simp
    omega

theorem actualFirstHardExpandAppend432(p q:List Step):
    actualFirstHardExpandPath432 (p++q)=actualFirstHardExpandPath432 p++actualFirstHardExpandPath432 q:=by
  simp [actualFirstHardExpandPath432,List.flatMap_append]

theorem actualFirstNativeHardExpandedReadMem432
    (x:Site N.val)(p:List Step)(e:Link N.val)(he:e∈actualRouteReads x p):
    (actualFirstNativeHardRoot432 N cutF cutN e.1,e.2)∈
      actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p) ∧
    (advance (actualFirstNativeHardRoot432 N cutF cutN e.1) e.2,e.2)∈
      actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) (actualFirstHardExpandPath432 p):=by
  induction p generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons s p ih=>
    simp only [actualRouteReads,List.mem_cons] at he
    change _∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p) ∧
      _∈actualRouteReads (actualFirstNativeHardRoot432 N cutF cutN x) ([s,s]++actualFirstHardExpandPath432 p)
    rw [routeReads_append,←actualFirstNativeHardRootSignedStep432]
    rcases he with he|he
    · subst e
      cases s with
      | inl i=>
        simp only [actualRouteReads,stepStoredLink,stepEnd]
        exact ⟨List.mem_append.mpr (Or.inl (List.Mem.head _)),
          List.mem_append.mpr (Or.inl (List.Mem.tail _ (List.Mem.head _)))⟩
      | inr i=>
        simp only [actualRouteReads,stepStoredLink,stepEnd,actualFirstNativeHardRootRetreat432,advance_retreat]
        exact ⟨List.mem_append.mpr (Or.inl (List.Mem.tail _ (List.Mem.head _))),
          List.mem_append.mpr (Or.inl (List.Mem.head _))⟩
    · have h:=ih (stepEnd x s) he
      exact ⟨List.mem_append.mpr (Or.inr h.1),List.mem_append.mpr (Or.inr h.2)⟩

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardExpandedReadMem432
