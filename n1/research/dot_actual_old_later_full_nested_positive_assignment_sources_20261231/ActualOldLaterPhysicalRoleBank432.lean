import ActualOldSelectedComponentInheritedRoleProjection432
import ActualOldLaterInheritedMarkAssignedStep432

/-! General later inherited actual physical role source.
Unlike the literal STARTUP K owner fiber, a later K key is
a previously emitted flagged coefficient at its actual
prior scale. It must not be assigned a fictitious current
startup collar owner. Use the same actual selected gas
component's ordered role projection; retain prior reads on
each true key and the current complete guard list separately.
The existing startup-specialized receiver is unchanged. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E Seed K Optional Mark:Type}
  [Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
  [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)

variable (D SLog:PathMatrix G G)
variable (mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))

/-- Same actual prior marked exterior values. E copies retain
their original exponent occurrence number and K remains the
true prior flagged coefficient, irrespective of its old owner
geometry. Only genuinely unmarked optional remains scalar. -/
def actualOldLaterPhysicalRoleEntry432 (T:Prior):Role→Finset Mark→OldInheritedExt432 N.val
  | .inl e=>T.oldE e
  | .inr (.inl u)=>fun I=>if I=∅ then T.optional u • 1 else 0
  | .inr (.inr k)=>T.oldK k

def actualOldLaterPhysicalRoleChoice432
    (T:Prior)(roles:List Role)(odd:Mark→Bool)(I:Finset Mark)
    (choices:List (Finset Mark×Finset Mark)):OldInheritedExt432 N.val:=
  actualOldChronologicalInheritedChoice432 odd
    (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult T)) I choices

/-- Complete selected physical inherited choice read, no
inference that a later K owns any current startup collar. -/
def actualOldLaterPhysicalRoleChoiceReads432
    (roles:List Role)(priorRead:Role→Finset Mark→List Read)
    (choices:List (Finset Mark×Finset Mark))(hc:choices.length=roles.length):List Read:=
  (List.ofFn (fun i:Fin roles.length=>
    priorRead (roles.get i) (choices.get ⟨i.val,hc.symm ▸ i.isLt⟩).1)).flatten

variable (W:ActualOldResolvedWick432 N M Read)

/-- Exact same real physical three-list Wick assignment and
post-Wick graph as the earlier receiver, with actual later
role list instead of a startup owner-fiber witness. -/
def actualOldLaterPhysicalRoleAssignedVector432
    (T:Prior)(roles:List Role)(odd:Mark→Bool)(I:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (A C:Finset (SignedSlot (Slot N.val)))(d0:ℂ)
    (V:OldInheritedExt432 M.val)(d:ActualOldLaterInheritedWickAssignment432 W A C):
    OldInheritedExt432 M.val:=
  ((h:ℂ)^((actualOldThreeListWord [] (A.sort (·≤·)) (C.sort (·≤·))).length) *
    actualOutputCoefficient A
      (actualOldLaterPhysicalRoleChoice432 D SLog mult T roles odd I choices) *
    actualOutputCoefficient C (u.term.1 • actualComparisonCanonicalSymbol u.term.2) * d0) •
    (V*actualPathAssignmentVector (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d)

def actualOldLaterPhysicalRoleAssignedReads432
    (roles:List Role)(priorRead:Role→Finset Mark→List Read)
    (choices:List (Finset Mark×Finset Mark))(hc:choices.length=roles.length)
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (graph contour guards:List Read)(A C:Finset (SignedSlot (Slot N.val)))
    (d:ActualOldLaterInheritedWickAssignment432 W A C):List Read:=
  actualCompleteMarkedAssignmentReads432
    (actualOldLaterInheritedThreeListKey432 A C)
    (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank
    (actualOldResolvedOpen432 N M W).reads (actualOldResolvedPair432 N M W).reads
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432 []
    (actualOldLaterPhysicalRoleChoiceReads432 D SLog mult roles priorRead choices hc)
    u.reads graph contour guards d

section ActualComponent
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c)

local notation "Roles" =>
  actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q

/-- Literal actual later component client. No startup D/R/P
parameters occur; current compulsory seed/graph scalar and
true prior K key retain their distinct roles. -/
def actualOldLaterSelectedPhysicalRoleAssignedVector432
    (T:Prior)(odd:Mark→Bool)(I:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (A C:Finset (SignedSlot (Slot N.val)))(d0:ℂ)
    (V:OldInheritedExt432 M.val)(d:ActualOldLaterInheritedWickAssignment432 W A C):=
  actualOldLaterPhysicalRoleAssignedVector432 D SLog mult W T Roles
    odd I h choices u A C d0 V d

end ActualComponent
end
end Step17Source.Occupied.Marked
