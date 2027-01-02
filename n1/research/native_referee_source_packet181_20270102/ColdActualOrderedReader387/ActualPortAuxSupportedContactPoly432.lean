import ActualPortAuxContactWholePoly432
/-! Exact support of the full canonical contact polynomial. The
basis words contained in an actual past roster span a subalgebra:
products of intersecting supports vanish, disjoint products retain
the union with the actual exterior sign. This permits arbitrary
transported whole Fine marks, not just products of local fields. -/
namespace Paper
open YM YM.CF Matrix Finset Module
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

theorem actualPortContactBasisWordMem432(s:Finset n)(i:n):
    i∈actualPortContactBasisWord432 s↔i∈s:=by
  unfold actualPortContactBasisWord432
  simp only [List.mem_ofFn]
  exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (⟨s,rfl⟩:Set.powersetCard n s.card) i
theorem actualPortContactBasisSingleton432(i:n):
    (Pi.basisFun ℂ n).ExteriorAlgebra ({i}:Finset n)=actualPortGrassGen432 i:=by
  rw [actualPortContactBasisWordEq432]
  let l:=actualPortContactBasisWord432 ({i}:Finset n)
  have hn:l.length=1:=by simp [l,actualPortContactBasisWord432]
  obtain ⟨a,ha⟩:=List.length_eq_one_iff.mp hn
  have hm:a∈l:=by simp [ha]
  have he:a=i:=Finset.mem_singleton.mp ((actualPortContactBasisWordMem432 {i} a).mp hm)
  change actualPortGrassWord432 l=_
  simp [ha,he,actualPortGrassWord432]
theorem actualPortContactBasisEmpty432:
    (Pi.basisFun ℂ n).ExteriorAlgebra (∅:Finset n)=1:=by
  rw [actualPortContactBasisWordEq432]
  have h:actualPortContactBasisWord432 (∅:Finset n)=[]:=by
    apply List.eq_nil_iff_length_eq_zero.mpr
    simp [actualPortContactBasisWord432]
  simp [h,actualPortGrassWord432]

def actualPortContactSupportedBasis432(S:Set n):Set (actualPortGrass432 n):=
  {O | ∃s:Finset n,(∀i∈s,i∈S)∧O=(Pi.basisFun ℂ n).ExteriorAlgebra s}

theorem actualPortContactSupportedBasisMul432(S:Set n)(x y:actualPortGrass432 n)
    (hx:x∈actualPortContactSupportedBasis432 S)(hy:y∈actualPortContactSupportedBasis432 S):
    x*y∈Submodule.span ℂ (actualPortContactSupportedBasis432 S):=by
  rcases hx with ⟨s,hs,rfl⟩
  rcases hy with ⟨t,ht,rfl⟩
  let s' : Set.powersetCard n s.card:=⟨s,rfl⟩
  let t' : Set.powersetCard n t.card:=⟨t,rfl⟩
  by_cases h:Disjoint s t
  · have he:=ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ n) s' t' h
    rw [he]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(Set.powersetCard.disjUnion h).val,?_,rfl⟩
    intro i hi
    change i∈s.disjUnion t h at hi
    exact (Finset.mem_disjUnion.mp hi).elim (hs i) (ht i)
  · rw [ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ n) s' t' h]
    exact Submodule.zero_mem _

def actualPortContactSupportedAlg432(S:Set n):Subalgebra ℂ (actualPortGrass432 n) where
  carrier:=Submodule.span ℂ (actualPortContactSupportedBasis432 S)
  add_mem':=fun hx hy=>Submodule.add_mem _ hx hy
  mul_mem' := by
    intro x y hx hy
    exact Submodule.span_induction₂
      (p:=fun x y _ _=>x*y∈Submodule.span ℂ (actualPortContactSupportedBasis432 S))
      (actualPortContactSupportedBasisMul432 S)
      (fun _ _=>by simp)
      (fun _ _=>by simp)
      (fun x y z _ _ _ h1 h2=>by rw [add_mul];exact Submodule.add_mem _ h1 h2)
      (fun x y z _ _ _ h1 h2=>by rw [mul_add];exact Submodule.add_mem _ h1 h2)
      (fun r x y _ _ h=>by rw [smul_mul_assoc];exact Submodule.smul_mem _ _ h)
      (fun r x y _ _ h=>by rw [mul_smul_comm];exact Submodule.smul_mem _ _ h) hx hy
  algebraMap_mem' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    change z • (1:actualPortGrass432 n)∈Submodule.span ℂ (actualPortContactSupportedBasis432 S)
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨∅,fun i hi=>False.elim (Finset.notMem_empty i hi),actualPortContactBasisEmpty432.symm⟩
theorem actualPortContactSupportedGen432(S:Set n)(i:n)(hi:i∈S):
    actualPortGrassGen432 i∈actualPortContactSupportedAlg432 S:=by
  apply Submodule.subset_span
  exact ⟨{i},fun j hj=>(Finset.mem_singleton.mp hj).symm ▸ hi,(actualPortContactBasisSingleton432 i).symm⟩

def actualPortAuxWholeContactLinear432(A:Op n):actualPortGrass432 n→ₗ[ℂ]actualPortGrass432 n where
  toFun:=actualPortAuxWholeContactPoly432 A
  map_add' O Q:=by
    simp only [actualPortAuxWholeContactPoly432,map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c O:=by
    simp only [actualPortAuxWholeContactPoly432,map_smul,Finsupp.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]
theorem actualPortAuxWholeContactBasis432(A:Op n)(s:Finset n):
    actualPortAuxWholeContactLinear432 A ((Pi.basisFun ℂ n).ExteriorAlgebra s)=
      actualPortCenteredContactMap432 A 1 1 (actualPortContactBasisWord432 s):=by
  unfold actualPortAuxWholeContactLinear432 actualPortAuxWholeContactPoly432
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Basis.repr_self]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht;simp [Finsupp.single_eq_of_ne ht]
  · simp
end
end Paper
#print axioms Paper.actualPortContactBasisWordMem432
#print axioms Paper.actualPortContactSupportedBasisMul432
#print axioms Paper.actualPortContactSupportedGen432
#print axioms Paper.actualPortAuxWholeContactBasis432
