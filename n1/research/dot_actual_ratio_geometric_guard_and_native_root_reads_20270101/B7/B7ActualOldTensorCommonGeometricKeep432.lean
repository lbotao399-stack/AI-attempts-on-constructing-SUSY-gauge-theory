import B7ActualOldCompressionExternalFiber432
import ActualFiniteColorPathReadRegistry432

/-! Common physical tensor path skeleton and finite union of actual
endpoint-spin selections. This is only a cofinal truncation or
proof-only zero-padded enlargement: no new physical selected
graph vertex or omitted-read equality is asserted. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {I J X Y Read:Type}[Fintype I][Fintype J]
variable (A:ActualCountableColorPath I J Read)(l:I→X)(m:J→Y)
variable (a:ActualOldColorPathExternalFiber432 A l m)
variable (rootL:X→I)(rootR:Y→J)
variable (hL:∀x,l (rootL x)=x)(hR:∀y,m (rootR y)=y)

def actualOldTensorGeometryAtFiber432(x:X)(y:Y)
    (i:{i:I//l i=x})(j:{j:J//m j=y}):
    A.Path (rootL x) (rootR y)≃A.Path i.val j.val:=
  a.shape (rootL x) i.val (rootR y) j.val
    ((hL x).trans i.property.symm) ((hR y).trans j.property.symm)

variable (keep:∀i j,Finset (A.Path i j))

/-- Union under the literal geometry map, not numeric zero tests.
Every selected path position remains a member of its own fiber. -/
def actualOldTensorCommonGeometryKeep432(x:X)(y:Y):
    Finset (A.Path (rootL x) (rootR y)):=by
  classical
  exact (Finset.univ:Finset {i:I//l i=x}).biUnion fun i=>
    (Finset.univ:Finset {j:J//m j=y}).biUnion fun j=>
      (keep i.val j.val).map
        (actualOldTensorGeometryAtFiber432 A l m a rootL rootR hL hR x y i j).symm.toEmbedding

def actualOldTensorGeometryAt432(i:I)(j:J):
    A.Path (rootL (l i)) (rootR (m j))≃A.Path i j:=
  actualOldTensorGeometryAtFiber432 A l m a rootL rootR hL hR (l i) (m j)
    ⟨i,rfl⟩ ⟨j,rfl⟩

theorem actualOldTensorGeometryKeepSource432(i:I)(j:J)(p:A.Path i j)(hp:p∈keep i j):
    (actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm p ∈
      actualOldTensorCommonGeometryKeep432 A l m a rootL rootR hL hR keep (l i) (m j):=by
  classical
  refine Finset.mem_biUnion.mpr ⟨⟨i,rfl⟩,Finset.mem_univ _,?_⟩
  refine Finset.mem_biUnion.mpr ⟨⟨j,rfl⟩,Finset.mem_univ _,?_⟩
  exact Finset.mem_map.mpr ⟨p,hp,rfl⟩

/-- The actual original selected label injects into the common
geometric fiber; forgotten output spin/color are only resolved
in the numerical component, not in this actual path key. -/
def actualOldTensorOriginalKeepEmbedding432(i:I)(j:J):
    keep i j↪actualOldTensorCommonGeometryKeep432 A l m a rootL rootR hL hR keep (l i) (m j) where
  toFun p:=⟨(actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm p.val,
    actualOldTensorGeometryKeepSource432 A l m a rootL rootR hL hR keep i j p.val p.property⟩
  inj' p q h:=Subtype.ext ((actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm.injective
    (congrArg Subtype.val h))

/-- Proof-only zero outside the actual original finite component
keep. It is NOT an enlarged physical contribution. A genuinely
common geometric keep may instead be used directly from the start. -/
def actualOldTensorPaddedCoefficient432(i:I×Fin 3)(j:J×Fin 3)
    (p:actualOldTensorCommonGeometryKeep432 A l m a rootL rootR hL hR keep (l i.1) (m j.1)):ℂ:=by
  classical
  let q:=actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i.1 j.1 p.val
  exact if q∈keep i.1 j.1 then A.coeff i.1 j.1 q i.2 j.2 else 0

theorem actualOldTensorPaddedOriginalValue432(i:I×Fin 3)(j:J×Fin 3)
    (p:keep i.1 j.1):
    actualOldTensorPaddedCoefficient432 A l m a rootL rootR hL hR keep i j
      (actualOldTensorOriginalKeepEmbedding432 A l m a rootL rootR hL hR keep i.1 j.1 p)=
      A.coeff i.1 j.1 p.val i.2 j.2:=by
  classical
  simp [actualOldTensorPaddedCoefficient432,actualOldTensorOriginalKeepEmbedding432,p.property]

theorem actualOldTensorGeometryOriginalRead432(i:I)(j:J)(p:A.Path i j):
    A.reads (rootL (l i)) (rootR (m j))
      ((actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm p)=
      A.reads i j p:=by
  have h:=a.sameRead (rootL (l i)) i (rootR (m j)) j
    (hL (l i)) (hR (m j))
    ((actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm p)
  simpa [actualOldTensorGeometryAt432,actualOldTensorGeometryAtFiber432] using h

theorem actualOldTensorGeometryOriginalWeight432(i:I)(j:J)(p:A.Path i j):
    A.weight (rootL (l i)) (rootR (m j))
      ((actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm p)=
      A.weight i j p:=by
  have h:=a.sameWeight (rootL (l i)) i (rootR (m j)) j
    (hL (l i)) (hR (m j))
    ((actualOldTensorGeometryAt432 A l m a rootL rootR hL hR i j).symm p)
  simpa [actualOldTensorGeometryAt432,actualOldTensorGeometryAtFiber432] using h

end
end Step17Source.Occupied.Marked
