import ActualOldPhysicalFockSignedExteriorAction432

/-! True empty PHYSICAL output coefficient, not empty
external label. Actual signed open generator maps to a
degree-one exterior vector, so augmentation is preserved
(and conjugates under the anti-linear original Fock lift).
This is needed only AFTER actual outer completion and
connected extraction. Source-only. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851
open scoped BigOperators
noncomputable section
variable {O:Type}[LinearOrder O][Fintype O]
local notation "E"=>ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualOldBasisProductEmpty432(A B:Finset O):
    actualOutputCoefficient ∅ ((actualOutputBasis (O:=O)) A*actualOutputBasis B)=
      if A=∅∧B=∅ then 1 else 0:=by
  classical
  have hA:actualOutputBasis (O:=O) A=openProduct (signedBasis O) A.sort:=by
    simpa using actualSortedOpenBasis A.sort (Finset.sortedLT_sort A)
  have hB:actualOutputBasis (O:=O) B=openProduct (signedBasis O) B.sort:=by
    simpa using actualSortedOpenBasis B.sort (Finset.sortedLT_sort B)
  rw [hA,hB]
  have hw:openProduct (signedBasis O) A.sort*openProduct (signedBasis O) B.sort=
      openProduct (signedBasis O) (A.sort++B.sort):=by
    simp only [actualOpenProductList,List.map_append,List.prod_append]
  rw [hw,actualCanonicalCoefficient]
  by_cases h:A=∅∧B=∅
  · rcases h with ⟨rfl,rfl⟩
    simp [actualCanonicalOpen]
  · rw [if_neg h]
    cases he:actualCanonicalOpen (A.sort++B.sort) with
    | none=>rfl
    | some p=>
      rcases p with ⟨s,w⟩
      have hp: w.Perm (A.sort++B.sort):=(actualCanonicalOpenData _ _ _ he).2.1
      have hn:w.toFinset≠∅:=by
        intro h0
        apply h
        have w0:w=[]:=by simpa using h0
        have hw:=hp.length_eq
        simp [w0] at hw
        exact hw
      simp [hn]

def actualOldExteriorEmptyCoeffRing432:E→+*ℂ where
  toFun:=actualOutputCoefficient ∅
  map_zero':=map_zero _
  map_one':=by
    have he:actualOutputBasis (O:=O) ∅=(1:E):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=O) [] (by simp)
    rw [←he]
    simp [actualOutputCoefficient,Module.Basis.coord_apply]
  map_add':=fun _ _=>map_add _ _ _
  map_mul':=by
    intro F G
    rw [actualExteriorProductCoefficient]
    simp_rw [actualOldBasisProductEmpty432]
    simp [Finset.sum_ite_eq',Finset.mem_univ]

theorem actualOldPhysicalExteriorGeneratorEmpty432(v:O→₀ℂ):
    actualOutputCoefficient ∅ (ExteriorAlgebra.ι ℂ v)=0:=by
  classical
  have hv:v=∑i:O,v i•signedBasis O i:=by
    ext i;simp [signedBasis,Finsupp.single_apply]
  rw [hv,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,map_smul]
  have h:actualOutputCoefficient ∅ (ExteriorAlgebra.ι ℂ (signedBasis O i))=0:=by
    have he:actualOutputBasis (O:=O) {i}=ExteriorAlgebra.ι ℂ (signedBasis O i):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=O) [i] (by simp)
    rw [←he]
    simp [actualOutputCoefficient,Module.Basis.coord_apply]
  simp [h]

theorem actualOldOpenTransferEmptyWord432(opn:O→(O→₀ℂ))(w:List O):
    actualOutputCoefficient ∅ (actualOpenTransfer opn (openProduct (signedBasis O) w))=
      actualOutputCoefficient ∅ (openProduct (signedBasis O) w):=by
  rw [actualOpenTransferWord]
  cases w with
  | nil=>rfl
  | cons i w=>
    change actualOldExteriorEmptyCoeffRing432
      (ExteriorAlgebra.ι ℂ (opn i)*openProduct opn w)=
      actualOldExteriorEmptyCoeffRing432
      (ExteriorAlgebra.ι ℂ (signedBasis O i)*openProduct (signedBasis O) w)
    simp only [map_mul]
    change actualOutputCoefficient ∅ (ExteriorAlgebra.ι ℂ (opn i))*_=
      actualOutputCoefficient ∅ (ExteriorAlgebra.ι ℂ (signedBasis O i))*_
    simp [actualOldPhysicalExteriorGeneratorEmpty432]

theorem actualOldOpenTransferEmpty432(opn:O→(O→₀ℂ))(F:E):
    actualOutputCoefficient ∅ (actualOpenTransfer opn F)=actualOutputCoefficient ∅ F:=by
  classical
  conv_lhs=>rw [←actualBasisExpansion F]
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [show ∀A:Finset O,actualOutputBasis (O:=O) A=openProduct (signedBasis O) A.sort by
    intro A;simpa using actualSortedOpenBasis A.sort (Finset.sortedLT_sort A)]
  simp_rw [actualOldOpenTransferEmptyWord432]
  rw [←map_sum]
  congr 1
  exact actualBasisExpansion F

end
end XuGap.ActualExteriorCoefficientRead851

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Ext"=>ExteriorAlgebra ℂ (SignedSlot (Slot M.val)→₀ℂ)

theorem actualOldPhysicalProperFockEmpty432(R:Matrix (Slot M.val) (Slot M.val) ℂ)(F:Ext):
    actualOutputCoefficient ∅ (actualOldPhysicalProperFockExterior432 R F)=
      actualOutputCoefficient ∅ F:=
  actualOldOpenTransferEmpty432 _ F

theorem actualOldPhysicalImproperFockEmpty432(R:Matrix (Slot M.val) (Slot M.val) ℂ)(F:Ext):
    actualOutputCoefficient ∅ (actualOldPhysicalImproperFockExterior432 R F)=
      star (actualOutputCoefficient ∅ F):=by
  unfold actualOldPhysicalImproperFockExterior432
  rw [RingHom.comp_apply,actualOldOpenTransferEmpty432]
  exact actualOldPhysicalExteriorConjugateCoeff432 F ∅

theorem actualOldPhysicalChargeFockEmpty432(J:Matrix (Slot M.val) (Slot M.val) ℂ)(F:Ext):
    actualOutputCoefficient ∅ (actualOldPhysicalChargeFockExterior432 J F)=
      star (actualOutputCoefficient ∅ F):=by
  unfold actualOldPhysicalChargeFockExterior432
  rw [RingHom.comp_apply,actualOldOpenTransferEmpty432]
  exact actualOldPhysicalExteriorConjugateCoeff432 F ∅

end
end Step17Source.Occupied.Marked
