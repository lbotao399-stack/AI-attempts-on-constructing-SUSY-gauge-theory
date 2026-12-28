import XuGap.ActualU2OrderedSourceCongruence
namespace XuGap.ActualU2SourcePolarization
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2OrderedSourceCongruence
abbrev V (N:ℕ):=Fin N→ℂ
def sourceMultilinear (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ) :
    MultilinearMap ℂ (fun _:Fin k=>V (k+r*2)) ℂ :=
  ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ •
    ∑ π : Equiv.Perm (Fin (k+r*2)),
      (((sign π:ℤ):ℂ)*∏ j:Fin r,A (π (wordSlots k r (.inr (j,0)))) (π (wordSlots k r (.inr (j,1))))) •
        linearProduct k (fun j=>LinearMap.proj (π (wordSlots k r (.inl j))))
theorem sourceMultilinear_apply (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ) (f:Fin k→V (k+r*2)) :
    sourceMultilinear k r A f=orderedWord (k+r*2) k A f := by
  rw [orderedWord_alternating,wordAlternating_apply]
  simp only [sourceMultilinear,MultilinearMap.smul_apply,MultilinearMap.sum_apply,
    linearProduct,MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply,LinearMap.proj_apply,
    Pi.basisFun_apply,rowLin_single,Matrix.toBilin'_single,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  ring
theorem source_coordinate_expansion (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ) (f:Fin k→V (k+r*2)) :
    orderedWord (k+r*2) k A f =
      ∑ g : Fin k→Fin (k+r*2), (∏ j,f j (g j)) *
        orderedWord (k+r*2) k A (fun j=>Pi.single (g j) (1:ℂ)) := by
  let F:=sourceMultilinear k r A
  have hf : f=(fun j=>∑ i:Fin (k+r*2), (f j i) • (Pi.single i (1:ℂ):V (k+r*2))) := by
    funext j i
    simp [Pi.single_apply,mul_ite]
  rw [←sourceMultilinear_apply]
  -- Expand the source rows by actual multilinearity, before any division.
  change F f=_
  calc
    _ = F (fun j=>∑ i:Fin (k+r*2),(f j i) • (Pi.single i (1:ℂ):V (k+r*2))) := congrArg F hf
    _ = ∑ g:Fin k→Fin (k+r*2),F (fun j=>(f j (g j)) • (Pi.single (g j) (1:ℂ):V (k+r*2))) := F.map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [F.map_smul_univ,smul_eq_mul]
      rw [sourceMultilinear_apply]
theorem repeated_coordinate_word_zero (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (g:Fin k→Fin (k+r*2)) (hg:¬Function.Injective g) :
    orderedWord (k+r*2) k A (fun j=>Pi.single (g j) (1:ℂ))=0 := by
  rw [Function.Injective] at hg
  push_neg at hg
  obtain ⟨i,j,hij,hne⟩:=hg
  rw [orderedWord_alternating,wordAlternating_apply]
  simp only [Pi.basisFun_apply,rowLin_single,Matrix.toBilin'_single]
  have hh : (∑ π:Equiv.Perm (Fin (k+r*2)), ((sign π:ℤ):ℂ)*
      ((∏ l:Fin k,(Pi.single (g l) (1:ℂ):V (k+r*2)) (π (wordSlots k r (.inl l))))*
      ∏ l:Fin r,A (π (wordSlots k r (.inr (l,0)))) (π (wordSlots k r (.inr (l,1))))))=0 := by
    apply Finset.sum_eq_zero
    intro π _
    by_cases hi:π (wordSlots k r (.inl i))=g i
    · have hj:π (wordSlots k r (.inl j))≠g j := by
        intro he
        exact hne (Sum.inl.inj ((wordSlots k r).injective (π.injective (hi.trans (hij.trans he.symm)))))
      have hz : (Pi.single (g j) (1:ℂ):V (k+r*2)) (π (wordSlots k r (.inl j)))=0 := by simp [Pi.single_apply,hj]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,zero_mul,mul_zero]
    · have hz : (Pi.single (g i) (1:ℂ):V (k+r*2)) (π (wordSlots k r (.inl i)))=0 := by simp [Pi.single_apply,hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,zero_mul,mul_zero]
  rw [hh,mul_zero]
#print axioms sourceMultilinear_apply
#print axioms source_coordinate_expansion
#print axioms repeated_coordinate_word_zero
end
end XuGap.ActualU2SourcePolarization
