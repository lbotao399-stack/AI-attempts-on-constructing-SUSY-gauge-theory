import ActualLemma11ReferenceComponentArrays432

/-! Exact selected physical factor roster to its actual local z/ref
arguments. No arbitrary independent local factor functions: each
local product is the original numbered vertex functions on their
literal selected read lists, with graph membership proving embeddings.
The original held/reference local completion then binds covariance of
each such local integral. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.Sprint19 XuGap.MagneticGrid
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed K Optional I G R : Type}
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
  [Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
variable (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (site:G→FSite N)(zread:ActualSelectedGasKey S→Finset I)
variable (read:ActualSelectedGasKey S→Finset (ActualReferenceKey N M))
variable (TagValue:ActualReferenceTag M→Type)[∀t,MeasurableSpace (TagValue t)]

abbrev ActualComp:=ActualPhysicalComponent N M L cutN S D
abbrev ActualUsedZ:=actualSelectedUsedCoordinates zread
abbrev ActualUsedR:=actualUsedReferenceKeys N M S read

abbrev ActualZFiber (c:ActualComp N M L cutN S D):=
  {i:ActualUsedZ S zread //actualPhysicalUsedComponent N M L cutN S D zread i=c}
abbrev ActualRFiber (c:ActualComp N M L cutN S D):=
  {i:ActualUsedR N M S read //actualReferenceComponent N M L cutN S D read i=c}

theorem actualVertexMemberComponent (c:ActualComp N M L cutN S D)
    (v:ActualSelectedGasKey S)(hv:v∈c.1):
    actualPhysicalComponentOf N M L cutN S D v=c:=by
  obtain ⟨u,hu⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D c.1).mp c.2
  apply Subtype.ext
  rw [hu] at hv ⊢
  exact actualSelectedGasComponent_eq N M L cutN S D v u
    ((actualSelectedGasComponent_mem N M L cutN S D u v).mp hv).symm

variable (w:Windows I G)
variable (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads)
variable (hR:∀v k,k∈read v→actualReferenceAnchor N M L cutN k∈projectedDecoratedSupport N M L cutN (D v))

omit [Fintype I] [(t : ActualReferenceTag M) → MeasurableSpace (TagValue t)] in
/-- Original selected vertex Gaussian used index -> common used bank. -/
def actualVertexUsedZ (v:ActualSelectedGasKey S)(i:zread v):ActualUsedZ S zread:=
  ⟨i.1,Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,i.2⟩⟩

/-- Original selected vertex reference key -> common used bank. -/
def actualVertexUsedR (v:ActualSelectedGasKey S)(i:read v):ActualUsedR N M S read:=
  ⟨i.1,Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,i.2⟩⟩

def actualVertexZFiber (c:ActualComp N M L cutN S D)(v:c.1)(i:zread v.1):
    ActualZFiber N M L cutN S D zread c:=
  ⟨actualVertexUsedZ S zread v.1 i,
    (actualUsedCoordinateSameComponent N M L cutN D
      (actualPhysicalComponentOf N M L cutN S D) site w zread
      (actualPhysicalComponentOf_exact N M L cutN S D) hW
      (actualVertexUsedZ S zread v.1 i) v.1 i.2).trans
      (actualVertexMemberComponent N M L cutN S D c v.1 v.2)⟩

def actualVertexRFiber (c:ActualComp N M L cutN S D)(v:c.1)(i:read v.1):
    ActualRFiber N M L cutN S D read c:=
  ⟨actualVertexUsedR N M S read v.1 i,
    (actualReferenceComponent_exact N M L cutN S D read hR
      (actualVertexUsedR N M S read v.1 i) v.1 i.2).trans
      (actualVertexMemberComponent N M L cutN S D c v.1 v.2)⟩

/-- Literal selected vertex function on its actual read arguments,
after true selected local row/chart construction. Complex factor
value is one even coefficient, with all its internal CAR ordering
already carried in the original vertex label. -/
abbrev ActualVertexValue:=
  ∀v:ActualSelectedGasKey S,(zread v→ℝ)→
    (∀i:read v,actualReferenceValue N M TagValue i.1)→ℂ

variable (factor:ActualVertexValue N M S zread read TagValue)

def actualFullSelectedFactorProduct (z:ActualUsedZ S zread→ℝ)
    (ref:∀i:ActualUsedR N M S read,actualUsedReferenceValue N M S read TagValue i):ℂ:=
  ∏v:ActualSelectedGasKey S,factor v (fun i=>z (actualVertexUsedZ S zread v i))
    (fun i=>ref (actualVertexUsedR N M S read v i))

def actualLocalSelectedFactorProduct (c:ActualComp N M L cutN S D)
    (z:ActualZFiber N M L cutN S D zread c→ℝ)
    (ref:∀i:ActualRFiber N M L cutN S D read c,actualUsedReferenceValue N M S read TagValue i.1):ℂ:=
  ∏v:c.1,factor v.1
    (fun i=>z (actualVertexZFiber N M L cutN S D site zread w hW c v i))
    (fun i=>ref (actualVertexRFiber N M L cutN S D read hR c v i))

omit [Fintype I] [(t : ActualReferenceTag M) → MeasurableSpace (TagValue t)] in
/-- Exact graph-derived full/local factor identity, preserving one
literal selected vertex per occurrence. Actual Gaussian and reference
splitting can now consume these SAME local factor functions. -/
theorem actualSelectedFactorProductExact (z:ActualUsedZ S zread→ℝ)
    (ref:∀i:ActualUsedR N M S read,actualUsedReferenceValue N M S read TagValue i):
    actualFullSelectedFactorProduct N M S zread read TagValue factor z ref=
      ∏c:ActualComp N M L cutN S D,actualLocalSelectedFactorProduct N M L cutN S D
        site zread read TagValue w hW hR factor c (fun i=>z i.1) (fun i=>ref i.1):=by
  classical
  unfold actualFullSelectedFactorProduct actualLocalSelectedFactorProduct
  rw [←actualSelectedGasComponentProduct N M L cutN S D _]
  -- Both outer and inner products are the same finite subtype
  -- product over the actual finite graph family and its member sets.
  rw [←Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro c _
  rw [←Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro v _
  rfl

/-- A literal local reference completion preserves all in-component
keys; arbitrary outside values choose only an evaluation completion,
not a new probability law or resampling. -/
def actualCompleteReferenceFiber
    (base:∀i:ActualUsedR N M S read,actualUsedReferenceValue N M S read TagValue i)
    (c:ActualComp N M L cutN S D)
    (ref:∀i:ActualRFiber N M L cutN S D read c,actualUsedReferenceValue N M S read TagValue i.1):
    ∀i:ActualUsedR N M S read,actualUsedReferenceValue N M S read TagValue i:=by
  classical
  exact fun i=>if h:actualReferenceComponent N M L cutN S D read i=c then ref ⟨i,h⟩ else base i

omit [(t : ActualReferenceTag M) → MeasurableSpace (TagValue t)] in
theorem actualCompleteReferenceFiber_live
    (base:∀i:ActualUsedR N M S read,actualUsedReferenceValue N M S read TagValue i)
    (c:ActualComp N M L cutN S D)
    (ref:∀i:ActualRFiber N M L cutN S D read c,actualUsedReferenceValue N M S read TagValue i.1)
    (i:ActualRFiber N M L cutN S D read c):
    actualCompleteReferenceFiber N M L cutN S D read TagValue base c ref i.1=ref i:=by
  classical
  simp [actualCompleteReferenceFiber,i.2]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualSelectedFactorProductExact
#print axioms Step17Source.Occupied.HardTwo.actualCompleteReferenceFiber_live
