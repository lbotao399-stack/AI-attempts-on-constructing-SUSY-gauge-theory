import ActualFirstRawMIDNativeFourTileBound432
/-! Actual first hard MID signed transport reentry, including negative
stored predecessor and reverse order of the two raw half links. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def actualFirstNativeHardLiftRoute432(p:List Step):List Step:=p.flatMap (fun s=>[s,s])

theorem actualFirstNativeHardRootRetreatTwice432(p:Site N.val)(i:Fin 4):
    actualFirstHardRootForMID432 N cutF cutN (retreat p i)=
      retreat (retreat (actualFirstHardRootForMID432 N cutF cutN p) i) i:=by
  have h:=actualFirstHardRootForMIDAdvance432 N cutF cutN (retreat p i) i
  rw [advance_retreat] at h
  rw [h,retreat_advance,retreat_advance]

theorem actualFirstNativeHardRootStepForRoute432(p:Site N.val)(s:Step):
    actualFirstHardRootForMID432 N cutF cutN (stepEnd p s)=
      stepEnd (stepEnd (actualFirstHardRootForMID432 N cutF cutN p) s) s:=by
  cases s with
  | inl j=>exact actualFirstHardRootForMIDAdvance432 N cutF cutN p j
  | inr j=>exact actualFirstNativeHardRootRetreatTwice432 N cutF cutN p j

theorem actualFirstMIDNativeStepTransport432(U:Paper.GaugeField (N*2))(p:Site N.val)(s:Step):
    let Ur:=sourceConfig (N*2) cutF U
    let x:=actualFirstHardRootForMID432 N cutF cutN p
    stepUnit (actualFirstRawMIDConfig432 N cutN U) p s=
      stepUnit Ur x s*stepUnit Ur (stepEnd x s) s:=by
  intro Ur x
  cases s with
  | inl j=>exact actualFirstRawMIDLinkAtActualRoot432 N cutF cutN U p j
  | inr j=>
    change (actualFirstRawMIDConfig432 N cutN U (retreat p j,j))⁻¹=
      (Ur (retreat x j,j))⁻¹*(Ur (retreat (retreat x j) j,j))⁻¹
    rw [actualFirstRawMIDLinkAtActualRoot432 N cutF cutN U (retreat p j) j,
      actualFirstNativeHardRootRetreatTwice432 N cutF cutN p j]
    change (Ur (retreat (retreat x j) j,j)*Ur (advance (retreat (retreat x j) j) j,j))⁻¹=_
    rw [advance_retreat,mul_inv_rev]

theorem actualFirstNativeHardLiftRouteLength432(p:List Step):
    (actualFirstNativeHardLiftRoute432 p).length=2*p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [actualFirstNativeHardLiftRoute432,List.flatMap_cons,Nat.mul_succ] <;> omega

theorem actualFirstMIDNativeFullSignedTransport432(U:Paper.GaugeField (N*2))(p:Site N.val)(route:List Step):
    signedTransport (actualFirstRawMIDConfig432 N cutN U) p route=
      signedTransport (sourceConfig (N*2) cutF U) (actualFirstHardRootForMID432 N cutF cutN p)
        (actualFirstNativeHardLiftRoute432 route):=by
  induction route generalizing p with
  | nil=>rfl
  | cons s r ih=>
    simp only [actualFirstNativeHardLiftRoute432,List.flatMap_cons,List.cons_append,List.nil_append,signedTransport]
    rw [←actualFirstNativeHardRootStepForRoute432 N cutF cutN]
    rw [ih,actualFirstMIDNativeStepTransport432 N cutF cutN U p s]
    rw [mul_assoc]
    rfl

theorem actualFirstNativeHardLiftRouteEnd432(p:Site N.val)(route:List Step):
    actualFirstHardRootForMID432 N cutF cutN (endSigned p route)=
      endSigned (actualFirstHardRootForMID432 N cutF cutN p) (actualFirstNativeHardLiftRoute432 route):=by
  induction route generalizing p with
  | nil=>rfl
  | cons s r ih=>
    simp only [actualFirstNativeHardLiftRoute432,List.flatMap_cons,List.cons_append,List.nil_append,endSigned]
    rw [←actualFirstNativeHardRootStepForRoute432 N cutF cutN]
    exact ih _
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardRootStepForRoute432
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDNativeStepTransport432
#print axioms Step17Source.Occupied.HardTwo.actualFirstMIDNativeFullSignedTransport432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeHardLiftRouteEnd432

/-! Exact ordered raw hard reads of the actual doubled signed MID
route. For a negative MID step the two predecessor halves are read
in reverse order. Only the final Finset union erases multiplicity. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstNativeOrderedMIDHardReads432(p:Site N.val):List Step→List (Link (N*2).val)
  | []=>[]
  | .inl j::r=>actualFirstMIDHardReadList432 N cutF cutN (p,j)++
    actualFirstNativeOrderedMIDHardReads432 (advance p j) r
  | .inr j::r=>(actualFirstMIDHardReadList432 N cutF cutN (retreat p j,j)).reverse++
    actualFirstNativeOrderedMIDHardReads432 (retreat p j) r

theorem actualFirstNativeMIDHardReadStep432(p:Site N.val)(s:Step):
    actualRouteReads (actualFirstHardRootForMID432 N cutF cutN p) [s,s]=
    match s with
    | .inl j=>actualFirstMIDHardReadList432 N cutF cutN (p,j)
    | .inr j=>(actualFirstMIDHardReadList432 N cutF cutN (retreat p j,j)).reverse:=by
  cases s with
  | inl j=>rfl
  | inr j=>
    change [(retreat (actualFirstHardRootForMID432 N cutF cutN p) j,j),
      (retreat (retreat (actualFirstHardRootForMID432 N cutF cutN p) j) j,j)]=
      [(actualFirstHardRootForMID432 N cutF cutN (retreat p j),j),
        (advance (actualFirstHardRootForMID432 N cutF cutN (retreat p j)) j,j)].reverse
    rw [actualFirstNativeHardRootRetreatTwice432 N cutF cutN p j,advance_retreat]
    rfl

theorem actualFirstNativeMIDHardOrderedReads432(p:Site N.val)(r:List Step):
    actualRouteReads (actualFirstHardRootForMID432 N cutF cutN p)
      (actualFirstNativeHardLiftRoute432 r)=actualFirstNativeOrderedMIDHardReads432 N cutF cutN p r:=by
  induction r generalizing p with
  | nil=>rfl
  | cons s r ih=>
    change actualRouteReads (actualFirstHardRootForMID432 N cutF cutN p)
      ([s,s]++actualFirstNativeHardLiftRoute432 r)=_
    rw [routeReads_append,actualFirstNativeMIDHardReadStep432 N cutF cutN p s]
    change _++actualRouteReads (stepEnd (stepEnd (actualFirstHardRootForMID432 N cutF cutN p) s) s)
      (actualFirstNativeHardLiftRoute432 r)=_
    rw [←actualFirstNativeHardRootStepForRoute432 N cutF cutN p s,ih]
    cases s <;> rfl

theorem actualFirstNativeMIDHardOrderedReadSet432(p:Site N.val)(r:List Step):
    (actualFirstNativeOrderedMIDHardReads432 N cutF cutN p r).toFinset=
      (actualRouteReads p r).toFinset.biUnion (actualFirstMIDHardReadSet432 N cutF cutN):=by
  classical
  induction r generalizing p with
  | nil=>simp [actualFirstNativeOrderedMIDHardReads432,actualRouteReads]
  | cons s r ih=>
    cases s with
    | inl j=>
      simp [actualFirstNativeOrderedMIDHardReads432,actualRouteReads,stepStoredLink,stepEnd,actualFirstMIDHardReadSet432]
      ext q
      have ht:q∈actualFirstNativeOrderedMIDHardReads432 N cutF cutN (advance p j) r ↔
          q∈(actualRouteReads (advance p j) r).toFinset.biUnion (actualFirstMIDHardReadSet432 N cutF cutN):=by
        rw [←ih (advance p j)]
        exact List.mem_toFinset.symm
      simp only [List.mem_toFinset,Finset.mem_union]
      constructor
      · intro hh
        rcases List.mem_append.mp hh with hh|hh
        · exact Or.inl hh
        · exact Or.inr (ht.mp hh)
      · intro hh
        apply List.mem_append.mpr
        exact hh.imp id ht.mpr
    | inr j=>
      simp [actualFirstNativeOrderedMIDHardReads432,actualRouteReads,stepStoredLink,stepEnd,actualFirstMIDHardReadSet432]
      ext q
      have ht:q∈actualFirstNativeOrderedMIDHardReads432 N cutF cutN (retreat p j) r ↔
          q∈(actualRouteReads (retreat p j) r).toFinset.biUnion (actualFirstMIDHardReadSet432 N cutF cutN):=by
        rw [←ih (retreat p j)]
        exact List.mem_toFinset.symm
      simp only [List.mem_toFinset,Finset.mem_union]
      constructor
      · intro hh
        rcases List.mem_append.mp hh with hh|hh
        · exact Or.inl (List.mem_reverse.mp hh)
        · exact Or.inr (ht.mp hh)
      · intro hh
        apply List.mem_append.mpr
        exact hh.imp List.mem_reverse.mpr ht.mpr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeMIDHardReadStep432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeMIDHardOrderedReads432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeMIDHardOrderedReadSet432
