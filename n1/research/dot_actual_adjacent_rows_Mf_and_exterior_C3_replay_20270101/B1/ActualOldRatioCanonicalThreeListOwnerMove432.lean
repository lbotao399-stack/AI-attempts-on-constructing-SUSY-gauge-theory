import ActualOldRatioCanonicalOldSlotGasKeyMove432

/-! Direct true OLD and comparison physical slot-owner
map under the canonical inserted ratio unit. Original
same-list/whole comparison raw representative and actual
region owner stay unchanged; new ratio has no slot owner.
No inference of actual whole-site eligibility from a
numerical coefficient. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{G E K Optional Seed Ratio Region Chart:Type}
 [Fintype G][DecidableEq G][Fintype E][DecidableEq E][DecidableEq K]
 [DecidableEq Optional][DecidableEq Seed][DecidableEq Ratio][DecidableEq Region]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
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
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable (B:Finset Seed)(Ks:Finset K)(O:Finset Optional)(S:Finset Ratio)(ticket:Ratio↪Optional)
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks (O∪S.image ticket)
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "oldKey"=>actualOldRatioLiteralOldKey432 mult B Ks O S ticket
local notation "role"=>actualOldComponentInheritedRole432 D SLog mult B Ks O
local notation "role'"=>actualOldComponentInheritedRole432 D SLog mult B Ks (O∪S.image ticket)
variable (keys:List Old)(keys':List Key)
local notation "Roles"=>keys.filterMap role
local notation "Roles'"=>keys'.filterMap role'
variable (u:Optional)(k:ℕ)(hk:k≤Roles.length)
variable (hRoles:Roles'=actualOldRatioInsertRoleLabel432 D SLog mult u k Roles)
variable (A C:Basis)(bs:List(Basis×Basis))(hv:actualOldValidBasisProvenance432 A bs)
variable (hlen:bs.length=Roles.length)
local notation "bs'"=>actualOldRatioInsertUnitBasis432 k A bs
local notation "hkb"=>hlen.symm ▸ hk
variable (word:ActualOldOwnedPricedWord432 (Slot N.val) Read Chart Region)
variable (hC:C⊆word.value.raw.toFinset)(region:Region→Old)(region':Region→Key)
variable (hRegion:∀r,region' r=oldKey(region r))

theorem actualOldRatioCanonicalThreeListOwnerMove432(x:ActualSlots (Slot N.val)):
    let hv':actualOldValidBasisProvenance432 A bs':=
      (actualOldRatioValidBasisInsertIff432 A bs k hkb).mpr hv
    let hlen':bs'.length=Roles'.length:=by
      rw [hRoles,actualOldRatioInsertRoleLabelLength432 D SLog mult u k Roles hk,
        actualOldRatioUnitBasisInsertLength432 k A bs hkb,hlen]
    actualOldPregraphPhysicalSlotGasKey432 D SLog mult B Ks (O∪S.image ticket)
      keys' region' A C bs' hv' hlen' word hC x=
      (actualOldPregraphPhysicalSlotGasKey432 D SLog mult B Ks O
        keys region A C bs hv hlen word hC x).map oldKey:=by
  classical
  intro hv' hlen'
  rcases x with x|(x|x)
  · rfl
  · by_cases hx:x∈A
    · simp only [actualOldPregraphPhysicalSlotGasKey432,actualOldLaterPhysicalKeyOwner432,
        dif_pos hx,Option.map_some,Sum.map_inl,actualOldPregraphProvenanceOwnerGasKey432]
      congr 1
      exact actualOldRatioCanonicalOldSlotGasKeyMove432 D SLog mult B Ks O S ticket
        keys keys' u k hk hRoles A bs hv hlen ⟨x,hx⟩
    · simp [actualOldPregraphPhysicalSlotGasKey432,actualOldLaterPhysicalKeyOwner432,hx]
  · by_cases hx:x∈C
    · simp [actualOldPregraphPhysicalSlotGasKey432,actualOldLaterPhysicalKeyOwner432,
        hx,actualOldPregraphProvenanceOwnerGasKey432,hRegion]
    · simp [actualOldPregraphPhysicalSlotGasKey432,actualOldLaterPhysicalKeyOwner432,hx]

end
end Step17Source.Occupied.Marked
