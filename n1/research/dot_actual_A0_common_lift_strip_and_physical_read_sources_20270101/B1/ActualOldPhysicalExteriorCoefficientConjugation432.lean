import ActualExteriorL1Submultiplicative432

/-! Exact entrywise conjugation on the ORIGINAL canonical
exterior algebra: the sorted word multiplication signs are
real, so conjugating complex coefficients is a ring map,
not order reversal. Source-only. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851
open scoped BigOperators
noncomputable section
variable {O:Type}[LinearOrder O][Fintype O]
local notation "E"=>ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualOldInsertOpenRealSign432(i:O)(w:List O)(s:ℂ)(v:List O)
    (h:insertOpen i w=some (s,v)):star s=s:=by
  induction w generalizing s v with
  | nil=>simp [insertOpen] at h;rcases h with ⟨rfl,rfl⟩;simp
  | cons j w ih=>
    unfold insertOpen at h
    split at h
    · simp at h
    · split at h
      · simp at h;rcases h with ⟨rfl,rfl⟩;simp
      · cases hp:insertOpen i w with
        | none=>simp [hp] at h
        | some p=>
          rcases p with ⟨a,b⟩
          have ha:=ih a b hp
          simp [hp] at h
          rcases h with ⟨rfl,rfl⟩
          simp [ha]

theorem actualOldCanonicalOpenRealSign432(w:List O)(s:ℂ)(v:List O)
    (h:actualCanonicalOpen w=some (s,v)):star s=s:=by
  induction w generalizing s v with
  | nil=>simp [actualCanonicalOpen] at h;rcases h with ⟨rfl,rfl⟩;simp
  | cons i w ih=>
    unfold actualCanonicalOpen at h
    cases hp:actualCanonicalOpen w with
    | none=>simp [hp] at h
    | some p=>
      rcases p with ⟨a,b⟩
      cases hq:insertOpen i b with
      | none=>simp [hp,hq] at h
      | some q=>
        rcases q with ⟨d,e⟩
        have ha:=ih a b hp
        have hd:=actualOldInsertOpenRealSign432 i b d e hq
        simp [hp,hq] at h
        rcases h with ⟨rfl,rfl⟩
        simp [ha,hd]

theorem actualOldBasisProductReal432(A B C:Finset O):
    star (actualOutputCoefficient C ((actualOutputBasis (O:=O)) A*actualOutputBasis B))=
      actualOutputCoefficient C (actualOutputBasis A*actualOutputBasis B):=by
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
  cases h:actualCanonicalOpen (A.sort++B.sort) with
  | none=>simp
  | some p=>
    rcases p with ⟨s,w⟩
    have hs:=actualOldCanonicalOpenRealSign432 _ _ _ h
    by_cases hc:w.toFinset=C <;> simp [hc,hs]

def actualOldPhysicalExteriorConjugate432(F:E):E:=
  ∑A:Finset O,star (actualOutputCoefficient A F) • actualOutputBasis A

theorem actualOldPhysicalExteriorConjugateCoeff432(F:E)(A:Finset O):
    actualOutputCoefficient A (actualOldPhysicalExteriorConjugate432 F)=
      star (actualOutputCoefficient A F):=by
  classical
  unfold actualOldPhysicalExteriorConjugate432
  simp [actualOutputCoefficient,map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]

theorem actualOldPhysicalExteriorConjugateMul432(F G:E):
    actualOldPhysicalExteriorConjugate432 (F*G)=
      actualOldPhysicalExteriorConjugate432 F*actualOldPhysicalExteriorConjugate432 G:=by
  apply (actualOutputBasis (O:=O)).repr.injective
  ext A
  change actualOutputCoefficient A _=actualOutputCoefficient A _
  rw [actualOldPhysicalExteriorConjugateCoeff432,actualExteriorProductCoefficient,
    actualExteriorProductCoefficient]
  simp only [map_sum,map_mul,actualOldBasisProductReal432,actualOldPhysicalExteriorConjugateCoeff432]

def actualOldPhysicalExteriorConjugateRing432:E→+*E where
  toFun:=actualOldPhysicalExteriorConjugate432
  map_one':=by
    apply (actualOutputBasis (O:=O)).repr.injective
    ext A
    change actualOutputCoefficient A _=actualOutputCoefficient A _
    have he:actualOutputBasis (O:=O) ∅=(1:E):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=O) [] (by simp)
    rw [←he,actualOldPhysicalExteriorConjugateCoeff432]
    by_cases h:A=∅ <;> simp [actualOutputCoefficient,h,Module.Basis.coord_apply]
  map_zero':=by simp [actualOldPhysicalExteriorConjugate432]
  map_add':=by
    intro F G
    apply (actualOutputBasis (O:=O)).repr.injective
    ext A
    change actualOutputCoefficient A _=actualOutputCoefficient A _
    simp [actualOldPhysicalExteriorConjugateCoeff432,map_add]
  map_mul':=actualOldPhysicalExteriorConjugateMul432

theorem actualOldPhysicalExteriorConjugateSmul432(c:ℂ)(F:E):
    actualOldPhysicalExteriorConjugateRing432 (c•F)=
      star c•actualOldPhysicalExteriorConjugateRing432 F:=by
  apply (actualOutputBasis (O:=O)).repr.injective
  ext A
  change actualOutputCoefficient A (actualOldPhysicalExteriorConjugate432 (c•F))=
    actualOutputCoefficient A (star c•actualOldPhysicalExteriorConjugate432 F)
  simp [actualOldPhysicalExteriorConjugateCoeff432,smul_eq_mul]

end
end XuGap.ActualExteriorCoefficientRead851
