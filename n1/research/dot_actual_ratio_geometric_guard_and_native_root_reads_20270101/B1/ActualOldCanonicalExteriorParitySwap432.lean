import ActualOldPhysicalExteriorEmptyCoefficientMove432

/-! Actual canonical wedge signs in the true ordered
signed-slot exterior algebra. No commutativity assigned to
arbitrary exterior products. Source-only. -/
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851
open scoped BigOperators
noncomputable section
variable {O:Type}[LinearOrder O][Fintype O]
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)

theorem actualOldOpenLetterCross432(i:O)(w:List O):
    ExteriorAlgebra.ι ℂ (signedBasis O i)*openProduct (signedBasis O) w=
      ((-1:ℂ)^w.length) •
        (openProduct (signedBasis O) w*ExteriorAlgebra.ι ℂ (signedBasis O i)):=by
  induction w with
  | nil=>simp [openProduct]
  | cons j w ih=>
    simp only [openProduct,List.length_cons,pow_succ]
    rw [←mul_assoc,actualExteriorSwap (signedBasis O) i j,neg_mul,mul_assoc,ih,
      mul_smul_comm,←neg_smul,←mul_assoc]
    simp [smul_smul,mul_comm]

theorem actualOldOpenWordCross432(w v:List O):
    openProduct (signedBasis O) w*openProduct (signedBasis O) v=
      ((-1:ℂ)^(w.length*v.length)) •
        (openProduct (signedBasis O) v*openProduct (signedBasis O) w):=by
  induction w with
  | nil=>simp [openProduct]
  | cons i w ih=>
    simp only [openProduct,List.length_cons,Nat.add_mul,pow_add,pow_one]
    rw [mul_assoc,ih,mul_smul_comm,←mul_assoc,actualOldOpenLetterCross432,
      smul_mul_assoc,smul_smul,mul_assoc]
    simp [mul_comm]

theorem actualOldCanonicalBasisCross432(A B:Finset O):
    actualOutputBasis (O:=O) A*actualOutputBasis B=
      ((-1:ℂ)^(A.card*B.card)) • (actualOutputBasis B*actualOutputBasis A):=by
  classical
  have hA:actualOutputBasis (O:=O) A=openProduct (signedBasis O) A.sort:=by
    simpa using actualSortedOpenBasis A.sort (Finset.sortedLT_sort A)
  have hB:actualOutputBasis (O:=O) B=openProduct (signedBasis O) B.sort:=by
    simpa using actualSortedOpenBasis B.sort (Finset.sortedLT_sort B)
  rw [hA,hB]
  simpa using actualOldOpenWordCross432 A.sort B.sort

theorem actualOldCanonicalBasisProductDegree432(A B C:Finset O)
    (h:actualOutputCoefficient C ((actualOutputBasis (O:=O)) A*actualOutputBasis B)≠0):
    C.card=A.card+B.card:=by
  classical
  have hA:actualOutputBasis (O:=O) A=openProduct (signedBasis O) A.sort:=by
    simpa using actualSortedOpenBasis A.sort (Finset.sortedLT_sort A)
  have hB:actualOutputBasis (O:=O) B=openProduct (signedBasis O) B.sort:=by
    simpa using actualSortedOpenBasis B.sort (Finset.sortedLT_sort B)
  rw [hA,hB] at h
  have hw:openProduct (signedBasis O) A.sort*openProduct (signedBasis O) B.sort=
      openProduct (signedBasis O) (A.sort++B.sort):=by
    simp only [actualOpenProductList,List.map_append,List.prod_append]
  rw [hw,actualCanonicalCoefficient] at h
  cases hp:actualCanonicalOpen (A.sort++B.sort) with
  | none=>simp at h
  | some p=>
    rcases p with ⟨s,w⟩
    have he:w.toFinset=C:=by
      by_contra hn
      simp [hp,hn] at h
    have hData:=actualCanonicalOpenData _ _ _ hp
    have hn:w.Nodup:=(hData.2.2.imp (fun _ _ h=>ne_of_lt h)).nodup
    have hl:=hData.2.1.length_eq
    rw [←he,List.toFinset_card_of_nodup hn,hl]
    simp

def actualOldExteriorParity432(p:ℕ)(F:Ext):Prop:=
  ∀A:Finset O,actualOutputCoefficient A F≠0→A.card%2=p%2

/-- Pure parity components of the actual finite coefficient
basis supercommute. This uses only the actual basis words,
so no CAR pair term is hidden in the exterior multiplication. -/
theorem actualOldExteriorParityCross432(p q:ℕ)(F G:Ext)
    (hF:actualOldExteriorParity432 p F)(hG:actualOldExteriorParity432 q G):
    F*G=((-1:ℂ)^(p*q)) • (G*F):=by
  classical
  have hs(A B:Finset O)
      (ha:actualOutputCoefficient A F≠0)(hb:actualOutputCoefficient B G≠0):
      (-1:ℂ)^(A.card*B.card)=(-1:ℂ)^(p*q):=by
    have he:A.card*B.card%2=p*q%2:=by
      rw [Nat.mul_mod,Nat.mul_mod p q,hF A ha,hG B hb]
    calc
      _=(-1:ℂ)^(A.card*B.card%2):=by
        rw [←Nat.mod_add_div (A.card*B.card) 2,pow_add,pow_mul];simp
      _=(-1:ℂ)^(p*q%2):=by rw [he]
      _=_:=by rw [←Nat.mod_add_div (p*q) 2,pow_add,pow_mul];simp
  rw [←actualBasisExpansion F,←actualBasisExpansion G]
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro A _
  by_cases ha:actualOutputCoefficient A F=0
  · simp [ha]
  by_cases hb:actualOutputCoefficient B G=0
  · simp [hb]
  rw [actualOldCanonicalBasisCross432,hs A B ha hb,smul_smul,smul_smul]
  congr 1
  ring

end
end XuGap.ActualExteriorCoefficientRead851
