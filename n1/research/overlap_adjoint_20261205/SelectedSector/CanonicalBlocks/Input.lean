import CanonicalBlocks.OrderedBlocks
import CanonicalBlocks.Discard

/-! One actual list of raw factors and its original carrier sets. The centered and inherited prefix has already passed the literal repeated-slot test. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths

structure Raw (F T : Type) where
  incoming : List (List (ActualSlots F) × Finset T)
  changes : List (List (F × Bool) × Finset T)
  distinct : (incoming.flatMap Prod.fst).Nodup
  earlier : ∀ i ∈ incoming.flatMap Prod.fst, actualSide i ≠ .comparison

variable {F T : Type} [DecidableEq F] (x : Raw F T)

def Raw.pre := x.incoming.flatMap Prod.fst
def Raw.raw := x.changes.flatMap Prod.fst
def Raw.grouped := (incident Prod.fst Prod.snd x.changes).flatten

def Raw.valid (site : F → T) :=
  ∀ z ∈ x.changes, Even z.1.length ∧ ∀ t ∈ z.1, site t.1 ∈ z.2

abbrev Raw.index := branch x.grouped
abbrev Raw.kept (i : x.index) := surviving (inject F) x.pre x.grouped i

omit [DecidableEq F] in
theorem Raw.before : ∀ i ∈ x.pre, ∀ t, i ≠ inject F t := by
  intro i h t e
  subst i
  exact x.earlier _ h (side t)

def Raw.key := branchKey (inject F) x.pre x.distinct x.before x.grouped
def Raw.factor (h : ℝ) := multiplier (inject F) x.pre x.grouped h

theorem Raw.enumeration (i : x.index) :
    (List.finRange (x.kept i).length).map (x.key i) = x.kept i :=
  List.map_get_finRange (x.kept i)

def Raw.cost (h r : ℝ) :=
  (h*r)^x.pre.length * (max 1 (Real.sqrt ((h*r)^2+1/2)))^x.raw.length

def Raw.fixed [DecidableEq T] := footprint Prod.snd x.changes x.incoming

variable (site : F → T) (hx : x.valid site)

include hx in
theorem Raw.regions [DecidableEq T] (X : ActualSlots F → T)
    (hi : located X x.incoming) (link : ∀ t, X (inject F t) = site t.1) (i : x.index) :
    ∃ v : List (List (ActualSlots F) × Finset T),
      (List.finRange (x.kept i).length).map (x.key i) = v.flatMap Prod.fst ∧
      v.map Prod.snd = x.fixed ∧ located X v := by
  obtain ⟨v,read,areas,loc⟩ := layout (inject F) Prod.fst Prod.snd x.changes site
    (fun z hz => (hx z hz).2) (fun z hz => (hx z hz).1) x.incoming X
    (fun z hz => (hi z hz).1) (fun z hz => (hi z hz).2) link ((reduce x.grouped).get_mem i)
  exact ⟨v,(x.enumeration i).trans read.symm,areas,loc⟩

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw
#print axioms XuGap.CanonicalBlocks.Raw.pre
#print axioms XuGap.CanonicalBlocks.Raw.raw
#print axioms XuGap.CanonicalBlocks.Raw.grouped
#print axioms XuGap.CanonicalBlocks.Raw.valid
#print axioms XuGap.CanonicalBlocks.Raw.index
#print axioms XuGap.CanonicalBlocks.Raw.kept
#print axioms XuGap.CanonicalBlocks.Raw.before
#print axioms XuGap.CanonicalBlocks.Raw.key
#print axioms XuGap.CanonicalBlocks.Raw.factor
#print axioms XuGap.CanonicalBlocks.Raw.enumeration
#print axioms XuGap.CanonicalBlocks.Raw.cost
#print axioms XuGap.CanonicalBlocks.Raw.fixed
#print axioms XuGap.CanonicalBlocks.Raw.regions
