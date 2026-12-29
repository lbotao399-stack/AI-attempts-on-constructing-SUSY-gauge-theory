import XuGap.ActualCenterProjectionAdd
noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 (A:ℕ→Set X) (hA:∀ n,MeasurableSet (A n))
 (hD:Pairwise (fun n m=>Disjoint (A n) (A m)))
def actualCenterFiniteUnion (t:Finset ℕ):Set X:=⋃ i∈t,A i
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
include hA in
theorem actualCenterFiniteUnion_measurable (t:Finset ℕ):MeasurableSet (actualCenterFiniteUnion A t):=
  MeasurableSet.biUnion t.finite_toSet.countable (fun i _=>hA i)
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterFiniteUnion_insert (n:ℕ) (t:Finset ℕ):
    actualCenterFiniteUnion A (insert n t)=A n∪actualCenterFiniteUnion A t:=by
  ext x
  simp [actualCenterFiniteUnion,Finset.mem_insert]
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem actualCenterFiniteUnion_subset (t:Finset ℕ):actualCenterFiniteUnion A t⊆⋃ n,A n:=by
  intro x hx
  obtain ⟨n,hn,hx⟩:=by simpa [actualCenterFiniteUnion] using hx
  exact mem_iUnion.2 ⟨n,hx⟩
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
include hD in
theorem actualCenterFiniteUnion_disjoint (n:ℕ) (t:Finset ℕ) (hn:n∉t):
    Disjoint (A n) (actualCenterFiniteUnion A t):=by
  apply Set.disjoint_left.2
  intro x hx hy
  obtain ⟨m,hm,hx'⟩:=by simpa [actualCenterFiniteUnion] using hy
  have hne:n≠m:=by intro he;subst m;exact hn hm
  exact Set.disjoint_left.1 (hD hne) hx hx'
include hA hD in
theorem actualCenterProjection_finiteSum (t:Finset ℕ):
    (∑ i∈t,actualCenterProjection T hT w hw (A i))=
      actualCenterProjection T hT w hw (actualCenterFiniteUnion A t):=by
  classical
  induction t using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    have he:actualCenterFiniteUnion A ∅=∅:=by ext x;simp [actualCenterFiniteUnion]
    rw [he,actualCenterProjection_zero]
  | insert n t hn ih=>
    rw [Finset.sum_insert hn,ih,actualCenterFiniteUnion_insert]
    exact actualCenterProjection_add_disjoint T hT w hw (A n) (actualCenterFiniteUnion A t)
      (hA n) (actualCenterFiniteUnion_measurable A hA t) (actualCenterFiniteUnion_disjoint A hD n t hn)
#print axioms XuGap.actualCenterProjection_finiteSum
end XuGap
