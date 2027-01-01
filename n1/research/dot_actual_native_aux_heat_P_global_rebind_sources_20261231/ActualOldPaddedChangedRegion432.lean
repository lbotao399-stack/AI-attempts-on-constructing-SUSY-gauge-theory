import ActualComparisonHybridLinkReads432
import Mathlib.Logic.Relation

/-! Actual same-X ordinary changed-link region enumeration.
One fixed padded declared link set on the original selected branch,
with physical fine plaquette incidence and actual shared-decision
edges. No value-dependent comparison X_e=Vstar_e used to choose
the region. The endpoint-cap theorem consumes true intact equality
outside that set; off-intact use the same separated extension. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {N:ℕ+}
variable (A:Finset (ActualMidStoredLink432 N))
variable (shared:A→A→Prop)

/-- Actual physical plaquette contact includes wrapped fine links. -/
def actualOldChangedRegionEdge432 (e f:A):Prop:=
  shared e f ∨
    ∃(x:Paper.Lattice N)(i j:Fin 4),
      e.val∈actualMidPlaquetteStoredLinks432 x i j ∧
      f.val∈actualMidPlaquetteStoredLinks432 x i j

/-- Include the real shared seed/query decisions and all true
plaquette joins; no isolated re-registration of a link. -/
def actualOldChangedRegionSetoid432:Setoid A where
  r:=Relation.EqvGen (actualOldChangedRegionEdge432 A shared)
  iseqv:=⟨Relation.EqvGen.refl,fun _ _=>Relation.EqvGen.symm,
    fun _ _ _=>Relation.EqvGen.trans⟩

abbrev ActualOldChangedRegionQuotient432:Type:=
  Quotient (actualOldChangedRegionSetoid432 A shared)

local instance : Fintype (ActualOldChangedRegionQuotient432 A shared):=Fintype.ofFinite _

def actualOldChangedRegionCount432:ℕ:=
  Fintype.card (ActualOldChangedRegionQuotient432 A shared)

def actualOldChangedRegionIndex432:
    ActualOldChangedRegionQuotient432 A shared ≃
    Fin (actualOldChangedRegionCount432 A shared):=
  Fintype.equivFin _

/-- Each selected padded physical link has exactly one region.
The query includes membership failure in A. Actual physical order
may choose any fixed quotient enumeration before coefficients. -/
def actualOldChangedRegionOf432(e:ActualMidStoredLink432 N):
    Option (Fin (actualOldChangedRegionCount432 A shared)):=
  if h:e∈A then some (actualOldChangedRegionIndex432 A shared (Quotient.mk _ ⟨e,h⟩))
  else none

theorem actualOldChangedRegionOf_none432(e:ActualMidStoredLink432 N):
    actualOldChangedRegionOf432 A shared e=none ↔ e∉A:=by
  unfold actualOldChangedRegionOf432
  split <;> simp_all

theorem actualOldChangedRegionOf_join432 (e f:A)
    (h:actualOldChangedRegionEdge432 A shared e f):
    actualOldChangedRegionOf432 A shared e.val=
      actualOldChangedRegionOf432 A shared f.val:=by
  unfold actualOldChangedRegionOf432
  simp only [dif_pos e.property,dif_pos f.property]
  have he:Quotient.mk (actualOldChangedRegionSetoid432 A shared) e=
      Quotient.mk (actualOldChangedRegionSetoid432 A shared) f:=
    Quotient.sound (Relation.EqvGen.rel _ _ h)
  rw [he]

/-- A real plaquette either has no selected changed link, or
all its selected links are in one actual connected region. -/
theorem actualOldChangedRegionPlaquetteJoin432
    (x:Paper.Lattice N)(i j:Fin 4):
    (∀e∈actualMidPlaquetteStoredLinks432 x i j,
      actualOldChangedRegionOf432 A shared e=none) ∨
      ∃r:Fin (actualOldChangedRegionCount432 A shared),
        ∀e∈actualMidPlaquetteStoredLinks432 x i j,
          actualOldChangedRegionOf432 A shared e=none∨
          actualOldChangedRegionOf432 A shared e=some r:=by
  classical
  by_cases h:∃e∈actualMidPlaquetteStoredLinks432 x i j,e∈A
  · obtain ⟨e,he,ha⟩:=h
    let r:=actualOldChangedRegionIndex432 A shared (Quotient.mk _ ⟨e,ha⟩)
    right
    refine ⟨r,?_⟩
    intro f hf
    by_cases hfa:f∈A
    · right
      have hjoin:=actualOldChangedRegionOf_join432 A shared ⟨f,hfa⟩ ⟨e,ha⟩
        (Or.inr ⟨x,i,j,hf,he⟩)
      simpa [actualOldChangedRegionOf432,ha,r] using hjoin
    · exact Or.inl ((actualOldChangedRegionOf_none432 A shared f).mpr hfa)
  · left
    intro e he
    exact (actualOldChangedRegionOf_none432 A shared e).mpr fun hae=>h ⟨e,he,hae⟩

/-- All actual intact hybrid plaquettes are literal endpoints.
No restriction beyond the original actual endpoint support is
used; nothing is proved about the independent off-intact fields. -/
theorem actualOldChangedRegionAllHybridPlaquette432
    (X Vstar:Paper.GaugeField N)(stage:ℕ)
    (hIntact:∀e,e∉A→X e=Vstar e)
    (x:Paper.Lattice N)(i j:Fin 4):
    let V:=actualHybridMidField432 X Vstar (actualOldChangedRegionOf432 A shared) stage
    Paper.plaquette V x i j=Paper.plaquette X x i j∨
      Paper.plaquette V x i j=Paper.plaquette Vstar x i j:=by
  dsimp
  have hn:∀e,actualOldChangedRegionOf432 A shared e=none→X e=Vstar e:=
    fun e h=>hIntact e ((actualOldChangedRegionOf_none432 A shared e).mp h)
  rcases actualOldChangedRegionPlaquetteJoin432 A shared x i j with h|⟨r,hr⟩
  · exact Or.inl (actualHybridMidPlaquette_unchanged432 X Vstar _ stage x i j h)
  · have he:=actualHybridMidPlaquette_endpoint432 X Vstar _ stage x i j r hn hr
    by_cases hj:r.val<stage
    · exact Or.inr (by simpa [hj] using he)
    · exact Or.inl (by simpa [hj] using he)

end
end Step17Source.Occupied.Marked
