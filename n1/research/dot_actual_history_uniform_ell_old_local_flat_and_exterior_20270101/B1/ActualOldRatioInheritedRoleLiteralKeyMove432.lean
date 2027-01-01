import ActualOldRatioLiteralOccupiedSelectedRoster432
import ActualOldProvenanceOwnerGasKey432
import ActualOldRatioActualRoleUnitInsert432

/-! Actual old nonratio key retains its exact inherited role
under the literal selected roster inclusion. A true current
ratio key is the actual optional unit role, not an old numbered
exponent. This is a key decoder theorem, not a physical
per-label covariance inference. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E K Optional Seed Ratio:Type}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
  [DecidableEq Seed][DecidableEq Ratio]
variable (D SLog:PathMatrix G G)
local instance:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (B:Finset Seed)(Ks:Finset K)(O:Finset Optional)(S:Finset Ratio)(ticket:Ratio↪Optional)
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks (O∪S.image ticket)
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "oldKey"=>actualOldRatioLiteralOldKey432 mult B Ks O S ticket
local notation "role"=>actualOldComponentInheritedRole432 D SLog mult B Ks O
local notation "role'"=>actualOldComponentInheritedRole432 D SLog mult B Ks (O∪S.image ticket)

theorem actualOldRatioInheritedRoleOldKeyEq432(i:Old):
    role' (oldKey i)=role i:=by
  unfold actualOldComponentInheritedRole432
  rw [actualOldRatioLiteralOldKey_val432]

theorem actualOldRatioInheritedRoleRatioKey432(i:S):
    role' (actualOldRatioLiteralRatioKey432 mult B Ks O S ticket i)=
      some (.inr (.inl (ticket i.val))):=rfl

variable (keys:List Old)(keys':List Key)
local notation "Roles"=>keys.filterMap role
local notation "Roles'"=>keys'.filterMap role'

/-- Genuine inverse indexed role identity, independent of
numerical coefficients. A canonical empty split insertion
only shifts the ordinal; its OLD raw/source key remains
the same actual physical key by decoder uniqueness. -/
theorem actualOldRatioIndexedOldRoleGasKey432(i:Fin Roles.length)(i':Fin Roles'.length)
    (hRole:Roles'.get i'=Roles.get i):
    actualOldPregraphIndexedRoleGasKey432 D SLog mult B Ks (O∪S.image ticket) keys' i'=
      oldKey (actualOldPregraphIndexedRoleGasKey432 D SLog mult B Ks O keys i):=by
  symm
  apply actualOldPregraphIndexedRoleGasKey_unique432 D SLog mult B Ks (O∪S.image ticket) keys' i'
  rw [actualOldRatioInheritedRoleOldKeyEq432,
    actualOldPregraphIndexedRoleGasKey_decode432,hRole]

end
end Step17Source.Occupied.Marked
