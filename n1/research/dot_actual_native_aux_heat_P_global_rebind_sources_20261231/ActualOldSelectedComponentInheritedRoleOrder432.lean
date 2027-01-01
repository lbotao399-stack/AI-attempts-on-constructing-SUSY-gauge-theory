import ActualOldSelectedComponentInheritedRoleProjection432

/-! General later actual old K keys are read directly as current
component's incoming K roles. No fake startup owner fibers.
Nodup of this ordered role list follows from the genuine
numbered physical key injectivity. This is the new later
ordered-bank input (including arbitrary earlier K flags). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E Seed K Optional Read:Type*}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "decode" => actualOldComponentInheritedRole432 D SLog mult Bset Kset O

theorem actualOldComponentInheritedFilter_nodup432 (keys:List Key)(hn:keys.Nodup):
    (keys.filterMap decode).Nodup:=by
  induction keys with
  | nil=>simp
  | cons i rest ih=>
    obtain ⟨hi,hr⟩:=List.nodup_cons.mp hn
    have ht:=ih hr
    cases h:decode i with
    | none=>simpa [List.filterMap_cons,h] using ht
    | some r=>
      simp only [List.filterMap_cons,h]
      apply List.nodup_cons.mpr
      refine ⟨?_,ht⟩
      intro hm
      obtain ⟨j,hj,hjr⟩:=List.mem_filterMap.mp hm
      have he:=actualOldComponentInheritedRole_injectiveSome432 D SLog mult Bset Kset O
        i j r h hjr
      exact hi (he.symm ▸ hj)

variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c)

theorem actualOldComponentInheritedRoles_nodup432:
    (actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q).Nodup:=
  actualOldComponentInheritedFilter_nodup432 D SLog mult Bset Kset O Q.keys Q.nodup

/-- The one actual selected occurrence for a surviving old role.
This uses the same source component and its exact read registry;
never infer from a nonzero value of a coefficient. -/
def actualOldComponentInheritedSourceKey432
    (r:{v:Role//v∈actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q}):
    Key:=
  Classical.choose ((actualOldComponentInheritedRoles_mem432 D SLog mult Bset Kset O N M L cutN
    read c Q r.val).mp r.property)

theorem actualOldComponentInheritedSourceKey_spec432
    (r:{v:Role//v∈actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q}):
    actualOldComponentInheritedSourceKey432 D SLog mult Bset Kset O N M L cutN read c Q r∈c.1 ∧
    decode (actualOldComponentInheritedSourceKey432 D SLog mult Bset Kset O N M L cutN read c Q r)
      =some r.val:=
  Classical.choose_spec ((actualOldComponentInheritedRoles_mem432 D SLog mult Bset Kset O N M L cutN
    read c Q r.val).mp r.property)

def actualOldComponentInheritedDecoratedRead432
    (r:{v:Role//v∈actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q}):
    ActualOutputDecoratedRead N M:=
  read (actualOldComponentInheritedSourceKey432 D SLog mult Bset Kset O N M L cutN read c Q r)

/-- Full chosen prior read for each genuine occurrence and marked
subset. The old basis price is transported on that key, not
another K owner decomposition. Actual prior source supplies
this whole read (not only projected site endpoints). -/
def actualOldComponentInheritedChosenRead432 {Mark:Type}[DecidableEq Mark]
    (priorRead:Key→Finset Mark→List Read)
    (r:{v:Role//v∈actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q})
    (I:Finset Mark):List Read:=
  priorRead (actualOldComponentInheritedSourceKey432 D SLog mult Bset Kset O N M L cutN read c Q r) I

end
end Step17Source.Occupied.Marked
