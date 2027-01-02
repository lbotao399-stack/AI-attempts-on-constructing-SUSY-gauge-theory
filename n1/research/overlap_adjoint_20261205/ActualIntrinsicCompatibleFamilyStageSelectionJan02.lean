import ActualExplicitIntrinsicStageRosterJan02
import Mathlib.Data.Finset.Lattice.Fold

/-! Reverse selection reassembly on the immutable physical key carrier.
Each actual canonical local header has an original numbered exponent
prefix, its own K and physical optional ticket keys, and mandatory raw
owner fibers. The compatible family chooses ONE full stage mult/K/O
from its union, not a globally witnessed image or a second selection.
This isolates the exact data needed to recompile the assembled global
base before cross-primary remote/guard comparison. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
noncomputable section
variable {Ex K O Seed L:Type*}
 [Fintype Ex][DecidableEq Ex][DecidableEq K][DecidableEq O]
 [Fintype Seed][DecidableEq Seed][DecidableEq L]
local notation "Key"=>Finset Seed⊕(K⊕(Option O⊕(Ex×ℕ)))
local notation "copy" e i=>(Sum.inr (Sum.inr (Sum.inr (e,i))):Key)
variable (cut:Ex→ℕ)(Kall:Finset K)(Oall:Finset O)
variable (family:Finset L)(keys:L→Finset Key)
variable (localMult:L→Ex→ℕ)
variable (hPrefix:∀l∈family,∀e i,copy e i∈keys l↔i<localMult l e)
variable (hRoster:∀l∈family,keys l⊆actualPhysicalCutoffRoster cut Kall Oall)

def actualIntrinsicFamilyGlobalKeysJan02:Finset Key:=family.biUnion keys
local notation "G"=>actualIntrinsicFamilyGlobalKeysJan02 family keys

/-- The original fixed physical cutoff is already part of every
static source's key roster. The true local prefix therefore gives
the multiplicity cutoff without a separate source assumption. -/
theorem actualIntrinsicFamilyLocalCutFromPrefixJan02(l:L)(hl:l∈family)(e:Ex):
    localMult l e≤cut e:=by
  by_contra h
  have hp:cut e<localMult l e:=Nat.lt_of_not_ge h
  have hk:=hRoster l hl ((hPrefix l hl e (cut e)).mpr hp)
  simp [actualPhysicalCutoffRoster] at hk

/-- Original selected multiplicity on the union of local numbered
prefixes. This definition is independent of any outside witness. -/
def actualIntrinsicFamilyGlobalMultiplicityJan02(e:Ex):ℕ:=
  family.sup (fun l=>localMult l e)

theorem actualIntrinsicFamilyGlobalCopyMemJan02(e:Ex)(i:ℕ):
    copy e i∈G↔i<actualIntrinsicFamilyGlobalMultiplicityJan02 family localMult e:=by
  simp only [actualIntrinsicFamilyGlobalKeysJan02,Finset.mem_biUnion,
    actualIntrinsicFamilyGlobalMultiplicityJan02,Finset.lt_sup_iff]
  exact exists_congr fun l=>and_congr_right fun hl=>hPrefix l hl e i

theorem actualIntrinsicFamilyGlobalMultiplicityBoundJan02(e:Ex):
    actualIntrinsicFamilyGlobalMultiplicityJan02 family localMult e≤cut e:=
  Finset.sup_le (fun l hl=>actualIntrinsicFamilyLocalCutFromPrefixJan02 cut Kall Oall family keys localMult hPrefix hRoster l hl e)

def actualIntrinsicFamilyGlobalKJan02:Finset K:=
  (G.toList.filterMap fun k=>match k with
    | .inr (.inl p)=>some p
    | _=>none).toFinset

def actualIntrinsicFamilyGlobalOptionalJan02:Finset O:=
  (G.toList.filterMap fun k=>match k with
    | .inr (.inr (.inl p))=>p
    | _=>none).toFinset

theorem actualIntrinsicFamilyGlobalKMemJan02(k:K):
    k∈actualIntrinsicFamilyGlobalKJan02 family keys↔(.inr (.inl k):Key)∈G:=by
  classical
  simp only [actualIntrinsicFamilyGlobalKJan02,List.mem_toFinset,List.mem_filterMap,Finset.mem_toList]
  constructor
  · rintro ⟨q,hq,he⟩
    rcases q with q|⟨q|⟨q|q⟩⟩ <;> simp at he
    subst q
    exact hq
  · intro h
    exact ⟨_,h,rfl⟩

theorem actualIntrinsicFamilyGlobalOptionalMemJan02(o:O):
    o∈actualIntrinsicFamilyGlobalOptionalJan02 family keys↔(.inr (.inr (.inl (some o))):Key)∈G:=by
  classical
  simp only [actualIntrinsicFamilyGlobalOptionalJan02,List.mem_toFinset,List.mem_filterMap,Finset.mem_toList]
  constructor
  · rintro ⟨q,hq,he⟩
    rcases q with q|⟨q|⟨q|q⟩⟩ <;> simp at he
    subst q
    exact hq
  · intro h
    exact ⟨_,h,rfl⟩

theorem actualIntrinsicFamilyGlobalRosterSubsetJan02:
    G⊆actualPhysicalCutoffRoster cut Kall Oall:=by
  intro k hk
  obtain ⟨l,hl,hk⟩:=Finset.mem_biUnion.mp hk
  exact hRoster l hl hk

theorem actualIntrinsicFamilyGlobalKSubsetJan02:
    actualIntrinsicFamilyGlobalKJan02 family keys⊆Kall:=by
  intro k hk
  have h:=actualIntrinsicFamilyGlobalRosterSubsetJan02 cut Kall Oall family keys hRoster
    ((actualIntrinsicFamilyGlobalKMemJan02 family keys k).mp hk)
  simpa [actualPhysicalCutoffRoster] using h

theorem actualIntrinsicFamilyGlobalOptionalSubsetJan02:
    actualIntrinsicFamilyGlobalOptionalJan02 family keys⊆Oall:=by
  intro o ho
  have h:=actualIntrinsicFamilyGlobalRosterSubsetJan02 cut Kall Oall family keys hRoster
    ((actualIntrinsicFamilyGlobalOptionalMemJan02 family keys o).mp ho)
  simpa [actualPhysicalCutoffRoster] using h

/-- The original finite stage selection is uniquely decoded from the
actual complete local family, before constructing any global geometry.
All owner keys still require their actual H500 component replay. -/
def actualIntrinsicFamilyStageChoiceJan02:ActualStageChoice cut Kall Oall:=
  actualStageChoiceMake cut Kall Oall
    (actualIntrinsicFamilyGlobalMultiplicityJan02 family localMult)
    (actualIntrinsicFamilyGlobalMultiplicityBoundJan02 cut Kall Oall family keys localMult hPrefix hRoster)
    (actualIntrinsicFamilyGlobalKJan02 family keys)
    (actualIntrinsicFamilyGlobalKSubsetJan02 cut Kall Oall family keys hRoster)
    (actualIntrinsicFamilyGlobalOptionalJan02 family keys)
    (actualIntrinsicFamilyGlobalOptionalSubsetJan02 cut Kall Oall family keys hRoster)

/-- No same exponent can be counted in two distinct compatible
components: both would contain original numbered copy zero. This
uses the true key partition, not a multiplicity product identity
assumed afterward. -/
theorem actualIntrinsicFamilyPositiveExponentUniqueJan02
    (hSep:∀l∈family,∀l'∈family,l≠l'→Disjoint (keys l) (keys l'))
    (l l':L)(hl:l∈family)(hl':l'∈family)(e:Ex)
    (hm:0<localMult l e)(hm':0<localMult l' e):l=l':=by
  by_contra h
  exact Finset.disjoint_left.mp (hSep l hl l' hl' h)
    ((hPrefix l hl e 0).mpr hm) ((hPrefix l' hl' e 0).mpr hm')

end
end Step17Source.Occupied.IntrinsicStageJan02
