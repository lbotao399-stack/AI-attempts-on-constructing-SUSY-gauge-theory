import ActualOccupiedCountablePhysicalEnds432
import ActualChronologicalProjectedSupport432

/-! Source-only: an exact read decoder for the finite color resolver once the
original physical countable bank already carries actual decorated records.
No assertion that the physical readF/readColumn/readC suppliers have been
registered, nor that their support satisfies a quantitative path-cover cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
variable {I J:Type} {N M:ℕ+}

/-- The finite scalar-path label retains the SAME original countable
physical read record list via subtype.val, despite PathMatrix storing
only coefficient/weight. -/
def actualResolvedDecoratedReadList432
    (A:ActualCountableColorPath I J (ActualOutputDecoratedRead N M))
    (keep:∀i j,Finset (A.Path i j))
    (i:I×Fin 3)(j:J×Fin 3)
    (p:(actualResolvedColorFinite A keep).Path i j):
    List (ActualOutputDecoratedRead N M):=
  A.reads i.1 j.1 p.val

def actualResolvedDecoratedSupport432
    (A:ActualCountableColorPath I J (ActualOutputDecoratedRead N M))
    (keep:∀i j,Finset (A.Path i j))
    (L:ℕ)(cutN:Paper.Lattice N)
    (i:I×Fin 3)(j:J×Fin 3)
    (p:(actualResolvedColorFinite A keep).Path i j):
    Finset (NativeSite M.val):=
  ((actualResolvedDecoratedReadList432 A keep i j p).map
    (projectedDecoratedSupport N M L cutN)).foldr (·∪·) ∅

theorem actualResolvedDecoratedSupportMem432
    (A:ActualCountableColorPath I J (ActualOutputDecoratedRead N M))
    (keep:∀i j,Finset (A.Path i j))
    (L:ℕ)(cutN:Paper.Lattice N)
    (i:I×Fin 3)(j:J×Fin 3)
    (p:(actualResolvedColorFinite A keep).Path i j)
    (x:NativeSite M.val):
    x∈actualResolvedDecoratedSupport432 A keep L cutN i j p ↔
    ∃r∈A.reads i.1 j.1 p.val,x∈projectedDecoratedSupport N M L cutN r:=by
  classical
  unfold actualResolvedDecoratedSupport432 actualResolvedDecoratedReadList432
  generalize A.reads i.1 j.1 p.val=q
  induction q with
  | nil=>simp
  | cons r q ih=>
    simp only [List.map_cons,List.foldr_cons,Finset.mem_union,List.mem_cons]
    rw [ih]
    constructor
    · rintro (hx|⟨s,hs,hx⟩)
      · exact ⟨r,Or.inl rfl,hx⟩
      · exact ⟨s,Or.inr hs,hx⟩
    · rintro ⟨s,hs,hx⟩
      rcases hs with rfl|hs
      · exact Or.inl hx
      · exact Or.inr ⟨s,hs,hx⟩

/-- Every actual fine read from the original countable path remains
in the projected retained finite path support, including negative and
repair/priority records contained in its literal decorated source. -/
theorem actualResolvedDecoratedFineReadMem432
    (A:ActualCountableColorPath I J (ActualOutputDecoratedRead N M))
    (keep:∀i j,Finset (A.Path i j))
    (L:ℕ)(cutN:Paper.Lattice N)
    (i:I×Fin 3)(j:J×Fin 3)
    (p:(actualResolvedColorFinite A keep).Path i j)
    (r:ActualOutputDecoratedRead N M)(hr:r∈A.reads i.1 j.1 p.val)
    (x:FSite N)(hx:x∈decoratedSupport N r.fine):
    compoundNativeParent N M L cutN x∈actualResolvedDecoratedSupport432 A keep L cutN i j p:=by
  apply (actualResolvedDecoratedSupportMem432 A keep L cutN i j p _).mpr
  exact ⟨r,hr,actualProjectedFineReadMem N M L cutN r x hx⟩

#print axioms actualResolvedDecoratedSupportMem432
#print axioms actualResolvedDecoratedFineReadMem432
end Step17Source.Occupied.Marked
