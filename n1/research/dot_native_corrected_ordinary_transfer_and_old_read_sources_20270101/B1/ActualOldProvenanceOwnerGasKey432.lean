import ActualOldPhysicalTwoListOwnerDecoration432
import ActualOldSelectedComponentInheritedRoleOrder432

/-! Literal owner-key inverse on the actual selected component
original ordered key roster. A numbered role index is not a
new graph vertex. Current comparison change groups attach to
their own true original selected owner key via actual source
receipt (not arbitrary region enumeration). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E Seed K Optional Region:Type}[Fintype G][DecidableEq G]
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
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult

/-- Pregraph roster: actual chosen selected numbered keys in
their required order. It does not depend on an already built
component. Full mask subsequently checks original graph support. -/
section Pregraph
variable (keys:List Key)
local notation "Roles"=>keys.filterMap (actualOldComponentInheritedRole432 D SLog mult Bset Kset O)

def actualOldPregraphIndexedRoleGasKey432(i:Fin Roles.length):Key:=
  Classical.choose (List.mem_filterMap.mp (List.get_mem Roles i))

theorem actualOldPregraphIndexedRoleGasKey_mem432(i:Fin Roles.length):
    actualOldPregraphIndexedRoleGasKey432 D SLog mult Bset Kset O keys i∈keys:=
  (Classical.choose_spec (List.mem_filterMap.mp (List.get_mem Roles i))).1

theorem actualOldPregraphIndexedRoleGasKey_decode432(i:Fin Roles.length):
    actualOldComponentInheritedRole432 D SLog mult Bset Kset O
      (actualOldPregraphIndexedRoleGasKey432 D SLog mult Bset Kset O keys i)=some (Roles.get i):=
  (Classical.choose_spec (List.mem_filterMap.mp (List.get_mem Roles i))).2

theorem actualOldPregraphIndexedRoleGasKey_unique432(i:Fin Roles.length)(k:Key)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (Roles.get i)):
    k=actualOldPregraphIndexedRoleGasKey432 D SLog mult Bset Kset O keys i:=
  actualOldComponentInheritedRole_injectiveSome432 D SLog mult Bset Kset O _ _ _
    hk (actualOldPregraphIndexedRoleGasKey_decode432 D SLog mult Bset Kset O keys i)

def actualOldPregraphProvenanceOwnerGasKey432 (regionKey:Region→Key):
    (Fin Roles.length⊕Region)→Key
  | .inl i=>actualOldPregraphIndexedRoleGasKey432 D SLog mult Bset Kset O keys i
  | .inr r=>regionKey r

theorem actualOldPregraphProvenanceOwnerGasKey_mem432 (regionKey:Region→Key)
    (hr:∀r,regionKey r∈keys)(o:Fin Roles.length⊕Region):
    actualOldPregraphProvenanceOwnerGasKey432 D SLog mult Bset Kset O keys regionKey o∈keys:=by
  cases o with
  | inl i=>exact actualOldPregraphIndexedRoleGasKey_mem432 D SLog mult Bset Kset O keys i
  | inr r=>exact hr r

end Pregraph

variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c)
local notation "Roles"=>actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q

def actualOldIndexedRoleGasKey432(i:Fin Roles.length):Key:=
  Classical.choose ((actualOldComponentInheritedRoles_mem432 D SLog mult Bset Kset O
    N M L cutN read c Q (Roles.get i)).mp (List.get_mem Roles i))

theorem actualOldIndexedRoleGasKey_mem432(i:Fin Roles.length):
    actualOldIndexedRoleGasKey432 D SLog mult Bset Kset O N M L cutN read c Q i∈c.1:=
  (Classical.choose_spec ((actualOldComponentInheritedRoles_mem432 D SLog mult Bset Kset O
    N M L cutN read c Q (Roles.get i)).mp (List.get_mem Roles i))).1

theorem actualOldIndexedRoleGasKey_decode432(i:Fin Roles.length):
    actualOldComponentInheritedRole432 D SLog mult Bset Kset O
      (actualOldIndexedRoleGasKey432 D SLog mult Bset Kset O N M L cutN read c Q i)=some (Roles.get i):=
  (Classical.choose_spec ((actualOldComponentInheritedRoles_mem432 D SLog mult Bset Kset O
    N M L cutN read c Q (Roles.get i)).mp (List.get_mem Roles i))).2

theorem actualOldIndexedRoleGasKey_unique432(i:Fin Roles.length)(k:Key)
    (hk:actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some (Roles.get i)):
    k=actualOldIndexedRoleGasKey432 D SLog mult Bset Kset O N M L cutN read c Q i:=
  actualOldComponentInheritedRole_injectiveSome432 D SLog mult Bset Kset O _ _ _
    hk (actualOldIndexedRoleGasKey_decode432 D SLog mult Bset Kset O N M L cutN read c Q i)

/-- Change region's original complete selected owner is a
physical source receipt, not inferred from the first survivor. -/
def actualOldProvenanceOwnerGasKey432 (regionKey:Region→Key):
    (Fin Roles.length⊕Region)→Key
  | .inl i=>actualOldIndexedRoleGasKey432 D SLog mult Bset Kset O N M L cutN read c Q i
  | .inr r=>regionKey r

theorem actualOldProvenanceOwnerGasKey_mem432 (regionKey:Region→Key)
    (hr:∀r,regionKey r∈c.1)(o:Fin Roles.length⊕Region):
    actualOldProvenanceOwnerGasKey432 D SLog mult Bset Kset O N M L cutN read c Q regionKey o∈c.1:=by
  cases o with
  | inl i=>exact actualOldIndexedRoleGasKey_mem432 D SLog mult Bset Kset O N M L cutN read c Q i
  | inr r=>exact hr r

end
end Step17Source.Occupied.Marked
