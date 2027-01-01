import ActualOldSelectedGraphScalarBasisPrice432
import ActualOldCumulativeGraphScalarHeldFamily432

/-! Actual post-Wick numerical read registry of the SAME
selected numbered component as the positive graph/scalar
basis bank. Graph and closed scalar each retain their full
current physical path read; copies are never deduplicated
by coefficient equality. The closed trace role includes
the actual I/R/J/Log/Scl decoder. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G Chart Read:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable (D SLog:ActualHeldPathFamily Chart G G)
variable (rD:∀i j,D.shape.Path i j→List Read)
variable (rS:∀i j,SLog.shape.Path i j→List Read)

def actualOldSelectedPostRoleReads432
    (k:ActualOldSelectedPostRole432 D SLog):List Read:=
  match k with
  | none=>[]
  | some (.inl r)=>rD r.1 r.2.1 r.2.2
  | some (.inr r)=>rS r.1 r.1 r.2

variable {N M:ℕ+}
variable {Old Seed K Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey D.shape):=by
  letI:∀p q:G,Fintype (D.shape.Path p q):=D.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog.shape):=by
  letI:∀p:G,Fintype (SLog.shape.Path p p):=fun p=>SLog.shape.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey D.shape SLog.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

def actualOldSelectedComponentPostReadList432:List Read:=
  (actualOldSelectedComponentPostRoles432 D SLog mult L cutN Bset Kset O read c).flatMap
    (actualOldSelectedPostRoleReads432 D SLog rD rS)

/-- Every actual selected graph/scalar root path's registered
read occurs in this same component read list, including zero
coefficient and every contour/negative path query retained
by its source. No numerical nonzero condition. -/
theorem actualOldSelectedComponentPostRead_mem432
    (i:ActualOldComponentPosition N M L cutN mult Bset Kset O read c)
    (v:Read)
    (hv:v∈actualOldSelectedPostRoleReads432 D SLog rD rS
      (actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O
        (actualOldComponentKey N M L cutN mult Bset Kset O read c i))):
    v∈actualOldSelectedComponentPostReadList432 D SLog rD rS mult L cutN Bset Kset O read c:=by
  unfold actualOldSelectedComponentPostReadList432
  apply List.mem_flatMap.mpr
  refine ⟨_,?_,hv⟩
  unfold actualOldSelectedComponentPostRoles432
  simp only [List.mem_ofFn]
  exact ⟨i,rfl⟩

end
end Step17Source.Occupied.Marked
