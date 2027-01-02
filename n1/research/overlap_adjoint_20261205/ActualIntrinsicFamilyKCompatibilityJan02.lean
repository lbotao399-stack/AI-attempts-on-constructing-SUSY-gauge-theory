import ActualExplicitOriginalPackingCompatibilityJan02
import ActualIntrinsicFamilyPrimarySectorJan02

/-! Original selected K compatibility under full family reassembly.
Same original K supports, never enlarged read halos in the packing
predicate. A cross-component intersection would share the true
centered fine parent. Every assigned flag's actual fine seed came
from the same original local owner union. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851
noncomputable section
variable {N M:ℕ+}{K Label:Type*}[DecidableEq K][DecidableEq Label]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable (P:ActualExplicitOriginalPackingJan02 N K)(L:ℕ)
variable (family:Finset Label)(keys:Label→Finset K)(fine:Label→Finset (RegisteredFace N.val))
variable (own:Label→Finset RawSeed)(X:Label→Finset Y)
local notation "G"=>actualIntrinsicFamilyOwnUnionJan02 family own
variable (hLocal:∀l∈family,actualExplicitOriginalKCompatibleJan02 P (keys l) (fine l))
variable (hFine:∀l∈family,∀p∈fine l,(.inl p:RawSeed)∈own l)
variable (hK:∀l∈family,∀q∈keys l,∀x∈P.original q,nativeCenteredParent (m:=M.val) L x∈X l)
variable (hSep:∀l∈family,∀l'∈family,l≠l'→Disjoint (X l) (X l'))

theorem actualIntrinsicFamilyKCompatibleJan02:
    actualExplicitOriginalKCompatibleJan02 P (family.biUnion keys)
      (actualSeedFinePartJan02 G):=by
  classical
  constructor
  · intro q hq p hp hne
    obtain ⟨l,hl,hq⟩:=Finset.mem_biUnion.mp hq
    obtain ⟨l',hl',hp⟩:=Finset.mem_biUnion.mp hp
    by_cases h:l=l'
    · subst l'
      exact (hLocal l hl).1 q hq p hp hne
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact Finset.disjoint_left.mp (hSep l hl l' hl' h)
        (hK l hl q hq x hx) (hK l' hl' p hp x hx')
  · intro q hq x hx
    obtain ⟨l,hl,hq⟩:=Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hx'⟩:=(hLocal l hl).2 q hq x hx
    exact ⟨p,(actualSeedFinePartMemJan02 G p).mpr
      (Finset.mem_biUnion.mpr ⟨l,hl,hFine l hl p hp⟩),hx'⟩

/-- A selected original K key cannot occur in two disjoint actual
component supports. Its nonempty assigned flags are genuine
original sites and are included in that K support. -/
theorem actualIntrinsicFamilyKKeyDisjointJan02(l l':Label)(hl:l∈family)(hl':l'∈family)(hne:l≠l'):
    Disjoint (keys l) (keys l'):=by
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨x,hx⟩:=P.flagsNonempty q
  exact Finset.disjoint_left.mp (hSep l hl l' hl' hne)
    (hK l hl q hq x (P.flagsSub q hx))
    (hK l' hl' q hq' x (P.flagsSub q hx))

end
end Step17Source.Occupied.Marked
