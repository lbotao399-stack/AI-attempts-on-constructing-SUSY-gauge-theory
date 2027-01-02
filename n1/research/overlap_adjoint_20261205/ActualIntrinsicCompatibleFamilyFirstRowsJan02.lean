import ActualIntrinsicCompatibleFamilyStageSelectionJan02
import ActualIntrinsicStaticLeafDecodeJan02
import ActualExplicitProvenanceChainFiberJan02
import Mathlib.Data.List.Nodup

/-! Original fixed-reference first records are assembled on the
computed global selected key population. Every inherited first record
(including an empty pair) remains attached to its literal key.
Only the fixed pre-sector physical rank orders the union. This is
not sorting by a local ordinal and does not insert outside first
records. The actual whole original native provenance chain is
reconstructed from the globally ordered firsts after disjointness. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
open ActualExplicitProvenanceChainFiberJan02
noncomputable section
variable {L Key Basis Mark:Type*}
 [DecidableEq L][DecidableEq Key][DecidableEq Basis][DecidableEq Mark]
local notation "First"=>Option (Key×Finset Basis×Finset Mark)
local notation "Row"=>Key×List First
variable (family:Finset L)(rows:L→List Row)(rank:Key→ℕ)

def actualIntrinsicFamilyFirstRowsJan02:List Row:=
  (family.toList.flatMap rows).mergeSort (fun a b=>rank a.1≤rank b.1)

theorem actualIntrinsicFamilyFirstRowsPermJan02:
    (actualIntrinsicFamilyFirstRowsJan02 family rows rank).Perm (family.toList.flatMap rows):=
  List.mergeSort_perm _ _

theorem actualIntrinsicFamilyFirstRowsMemJan02(r:Row):
    r∈actualIntrinsicFamilyFirstRowsJan02 family rows rank↔∃l∈family,r∈rows l:=by
  rw [(actualIntrinsicFamilyFirstRowsPermJan02 family rows rank).mem_iff]
  simp [List.mem_flatMap]

theorem actualIntrinsicFamilyFirstKeysExactJan02:
    ((actualIntrinsicFamilyFirstRowsJan02 family rows rank).map Prod.fst).toFinset=
      family.biUnion (fun l=>((rows l).map Prod.fst).toFinset):=by
  classical
  ext k
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_biUnion]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨l,hl,hr⟩:=(actualIntrinsicFamilyFirstRowsMemJan02 family rows rank r).mp hr
    exact ⟨l,hl,⟨r,hr,rfl⟩⟩
  · rintro ⟨l,hl,r,hr,rfl⟩
    exact ⟨r,(actualIntrinsicFamilyFirstRowsMemJan02 family rows rank r).mpr ⟨l,hl,hr⟩,rfl⟩

theorem actualIntrinsicFamilyFirstKeysNodupJan02
    (hLocal:∀l∈family,((rows l).map Prod.fst).Nodup)
    (hSep:∀l∈family,∀l'∈family,l≠l'→
      Disjoint (((rows l).map Prod.fst).toFinset) (((rows l').map Prod.fst).toFinset)):
    ((actualIntrinsicFamilyFirstRowsJan02 family rows rank).map Prod.fst).Nodup:=by
  classical
  apply ((actualIntrinsicFamilyFirstRowsPermJan02 family rows rank).map Prod.fst).symm.nodup
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro l hl
    exact hLocal l (Finset.mem_toList.mp hl)
  · apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList family)
    intro l l' hl hl' hne
    apply List.disjoint_left.mpr
    intro k hk hk'
    exact Finset.disjoint_left.mp (hSep l (Finset.mem_toList.mp hl) l'
      (Finset.mem_toList.mp hl') hne) (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hk')

/-- A given physical key's complete first payload survives the one
global rank reordering. Uniqueness uses actual finite selected keys,
not equality of assigned coefficients. -/
theorem actualIntrinsicFamilyFirstRowUniqueJan02
    (hLocal:∀l∈family,((rows l).map Prod.fst).Nodup)
    (hSep:∀l∈family,∀l'∈family,l≠l'→
      Disjoint (((rows l).map Prod.fst).toFinset) (((rows l').map Prod.fst).toFinset))
    (l: L)(hl:l∈family)(r:Row)(hr:r∈rows l)(r':Row)
    (hr':r'∈actualIntrinsicFamilyFirstRowsJan02 family rows rank)(he:r.1=r'.1):
    r=r':=
  List.inj_on_of_nodup_map (actualIntrinsicFamilyFirstKeysNodupJan02 family rows rank hLocal hSep)
    ((actualIntrinsicFamilyFirstRowsMemJan02 family rows rank r).mpr ⟨l,hl,hr⟩) hr' he

/-- Exact original single first record (including empty basis, empty
external subset) versus original no-role key. All rows are retained;
this list is just the inherited first-chain projection. -/
def actualIntrinsicFamilyFirstPayloadJan02(r:Row):Option (Finset Basis×Finset Mark):=
  match r.2 with
  | [some (_,b,I)]=>some (b,I)
  | _=>none

def actualIntrinsicFamilyFirstBasisJan02:List (Finset Basis):=
  ((actualIntrinsicFamilyFirstRowsJan02 family rows rank).filterMap
    actualIntrinsicFamilyFirstPayloadJan02).map Prod.fst

def actualIntrinsicFamilyFirstMarksJan02:List (Finset Mark):=
  ((actualIntrinsicFamilyFirstRowsJan02 family rows rank).filterMap
    actualIntrinsicFamilyFirstPayloadJan02).map Prod.snd

/-- Any literal first-set projection retains the actual pairwise
disjointness of each local completed chain, and the physical
cross-component compatibility. The final fixed-rank permutation
does not depend on numerical coefficient values. -/
theorem actualIntrinsicFamilyFirstProjectionDisjointJan02
    {A:Type*}[DecidableEq A](get:Row→Option (Finset A))
    (hLocal:∀l∈family,((rows l).filterMap get).Pairwise Disjoint)
    (hCross:∀l∈family,∀l'∈family,l≠l'→
      ∀B∈(rows l).filterMap get,∀B'∈(rows l').filterMap get,Disjoint B B'):
    ((actualIntrinsicFamilyFirstRowsJan02 family rows rank).filterMap get).Pairwise Disjoint:=by
  classical
  have hFlat:(family.toList.flatMap (fun l=>(rows l).filterMap get)).Pairwise Disjoint:=by
    rw [List.flatMap,List.pairwise_flatten]
    constructor
    · intro xs hx
      obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hx
      exact hLocal l (Finset.mem_toList.mp hl)
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList family)
      intro l l' hl hl' hne B hB B' hB'
      exact hCross l (Finset.mem_toList.mp hl) l' (Finset.mem_toList.mp hl') hne B hB B' hB'
  rw [←List.filterMap_flatMap] at hFlat
  exact hFlat.perm ((actualIntrinsicFamilyFirstRowsPermJan02 family rows rank).filterMap get).symm
    (fun h=>h.symm)

/-- Cross-component basis disjointness is paid by actual physical
support. The two local first sets use the genuine same original
physical slot-to-parent map; it is not a globally enlarged support. -/
theorem actualIntrinsicFamilyFirstBasisPhysicalCrossJan02
    {Site:Type*}[DecidableEq Site](site:Basis→Site)(X:L→Finset Site)
    (hSep:∀l∈family,∀l'∈family,l≠l'→Disjoint (X l) (X l'))
    (hLocal:∀l∈family,((rows l).filterMap (fun r=>
      (actualIntrinsicFamilyFirstPayloadJan02 r).map Prod.fst)).Pairwise Disjoint)
    (hPhysical:∀l∈family,∀r∈rows l,∀B I,
      actualIntrinsicFamilyFirstPayloadJan02 r=some (B,I)→∀b∈B,site b∈X l):
    (actualIntrinsicFamilyFirstBasisJan02 family rows rank).Pairwise Disjoint:=by
  unfold actualIntrinsicFamilyFirstBasisJan02
  rw [List.map_filterMap]
  apply actualIntrinsicFamilyFirstProjectionDisjointJan02 (get:=fun r=>
    (actualIntrinsicFamilyFirstPayloadJan02 r).map Prod.fst) family rows rank hLocal
  intro l hl l' hl' hne B hB B' hB'
  obtain ⟨r,hr,he⟩:=List.mem_filterMap.mp hB
  obtain ⟨r',hr',he'⟩:=List.mem_filterMap.mp hB'
  cases hp:actualIntrinsicFamilyFirstPayloadJan02 r with
  | none=>simp [hp] at he
  | some p=>
    cases hp':actualIntrinsicFamilyFirstPayloadJan02 r' with
    | none=>simp [hp'] at he'
    | some p'=>
      rcases p with ⟨b,I⟩
      rcases p' with ⟨b',I'⟩
      simp [hp,hp'] at he he'
      subst B;subst B'
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact Finset.disjoint_left.mp (hSep l hl l' hl' hne)
        (hPhysical l hl r hr b I hp z hz)
        (hPhysical l' hl' r' hr' b' I' hp' z hz')

/-- These are the exact original remaining-set chains. Their validity
comes from actual physical first basis disjointness and the original
external mark compatibility, not a separately chosen chain. -/
theorem actualIntrinsicFamilyFirstBasisChainValidJan02
    (h:(actualIntrinsicFamilyFirstBasisJan02 family rows rank).Pairwise Disjoint):
    valid (basisUnion (actualIntrinsicFamilyFirstBasisJan02 family rows rank))
      (fromFirst (actualIntrinsicFamilyFirstBasisJan02 family rows rank)):=
  fromFirst_valid h

theorem actualIntrinsicFamilyFirstMarkChainValidJan02
    (h:(actualIntrinsicFamilyFirstMarksJan02 family rows rank).Pairwise Disjoint):
    valid (basisUnion (actualIntrinsicFamilyFirstMarksJan02 family rows rank))
      (fromFirst (actualIntrinsicFamilyFirstMarksJan02 family rows rank)):=
  fromFirst_valid h

end
end Step17Source.Occupied.IntrinsicStageJan02
