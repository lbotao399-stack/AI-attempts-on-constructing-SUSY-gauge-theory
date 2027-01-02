import ActualExplicitAbsoluteSourceReadsJan02
import ActualCorrectedOwnerOrbitReadJan02

/-! Replay the literal old color saturation from complete actual
absolute input traces, using only physical component labels.
Do not replace the original numeric ordered leg read by this set. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+} {Out Read Owner:Type} [DecidableEq Read]
  [Fintype Owner] [DecidableEq Owner] [Fintype Out] [LinearOrder Out] {n:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "K0"=>ActualSlots (Slot N.val)
variable (key:Fin n↪K0)(OP:PathMatrix K0 Out)(CP:PathMatrix K0 K0)
variable (d:ActualPhysicalAssignment key OP CP)(own:K0→Option Owner)
variable (trace:Owner→List (ActualExplicitAbsoluteSlotLabelJan02 OP CP))
variable (owned:∀i,∃k,own (key i)=some k)
variable (traceExact:∀k,trace k=((List.finRange n).filter
  (fun i=>own (key i)=some k)).map (actualExplicitAbsoluteSlotLabelJan02 key OP CP d))
variable (rO:ActualPathReadRegistry432 OP Read)(rC:ActualPathReadRegistry432 CP Read)
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
local notation "Aread"=>actualExplicitAbsoluteSourceReadsJan02 OP CP rO rC (fun _=>[]) (fun _=>[])
local notation "legRead"=>fun i=>actualAssignedSlotReadList432 key OP CP rO rC
  (fun _=>[]) (fun _=>[]) i (d i)
local notation "cls" a=>actualColorOrbitSlotClassJan02 a
variable {Γ:Type} [DecidableEq Γ]
variable (component:Owner→Γ)

/-- The full same physical type closure is an actual physical
component relation, certified by original equal-site incidence. -/
variable (hlocal:∀i j k q,own (key i)=some k→own (key j)=some q→
  cls (key i)=cls (key j)→component k=component q)

def actualExplicitTraceOrbitReadsJan02(k:Owner):Finset Read:=by
  classical
  exact (Finset.univ.filter (fun q=>component q=component k)).biUnion fun q=>
    ((trace q).filter (fun v=>(trace k).any (fun a=>decide (cls a.1=cls v.1)))).toFinset.biUnion
      (fun v=>(Aread v).toFinset)

/-- Only the full original member-key traces at the chosen
physical component enter the above saturated read block. -/
theorem actualExplicitTraceOrbitLocalEqJan02
    (trace':Owner→List Label)(k:Owner)
    (h:∀q,component q=component k→trace q=trace' q):
    actualExplicitTraceOrbitReadsJan02 OP CP trace rO rC component k=
      actualExplicitTraceOrbitReadsJan02 OP CP trace' rO rC component k:=by
  classical
  unfold actualExplicitTraceOrbitReadsJan02
  apply Finset.biUnion_congr rfl
  intro q hq
  rw [h q (Finset.mem_filter.mp hq).2,h k rfl]

theorem actualExplicitTraceOrbitReplayJan02(k:Owner):
    actualColorOrbitOwnerReadSetJan02 key own legRead k=
      actualExplicitTraceOrbitReadsJan02 OP CP trace rO rC component k:=by
  classical
  ext v
  rw [actualColorOrbitOwnerReadMemJan02]
  unfold actualExplicitTraceOrbitReadsJan02
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,
    List.mem_toFinset,List.mem_filter,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,hi,hij,hv⟩
    obtain ⟨q,hq⟩:=owned j
    refine ⟨q,(hlocal i j k q hi hq hij).symm,
      actualExplicitAbsoluteSlotLabelJan02 key OP CP d j,⟨?_,?_⟩,?_⟩
    · rw [traceExact q]
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,by simpa using hq⟩,rfl⟩
    · refine ⟨actualExplicitAbsoluteSlotLabelJan02 key OP CP d i,?_,hij⟩
      rw [traceExact k]
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,by simpa using hi⟩,rfl⟩
    · rw [actualExplicitAbsoluteSourceReads_eqJan02]
      exact hv
  · rintro ⟨q,hq,b,⟨hb,a,ha,hab⟩,hv⟩
    rw [traceExact k] at ha
    rw [traceExact q] at hb
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hb
    refine ⟨i,j,by simpa using (List.mem_filter.mp hi).2,hab,?_⟩
    simpa [actualExplicitAbsoluteSourceReads_eqJan02] using hv

end
end Step17Source.Occupied.Marked
