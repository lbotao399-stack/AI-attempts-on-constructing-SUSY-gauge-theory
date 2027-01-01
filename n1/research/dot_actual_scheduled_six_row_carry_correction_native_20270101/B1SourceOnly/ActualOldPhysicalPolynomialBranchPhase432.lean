import ActualOldPhysicalEigenRawWordBranch432

/-! Complete original finite Raw monomial support, retaining original
factor word tag and each numbered physical factor branch. No new
monomial omitted according to an evaluated field value. -/
noncomputable section
open LatticeGap LatticeCharacter LatticeDag.Exchange OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
namespace OrderedIndex

def actualOldRawFreeBasis432:Raw ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid Factor):=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem actualOldRawFreeWord432 (l:List Factor):
    actualOldRawFreeBasis432 (word l)=Finsupp.single (FreeMonoid.ofList l) (1:ℂ):=by
  induction l with
  | nil=>rw [show word ([]:List Factor)=1 from rfl,map_one];rfl
  | cons p ps ih=>
    rw [show word (p::ps)=FreeAlgebra.ι ℂ p*word ps from rfl,map_mul,ih]
    have hι:actualOldRawFreeBasis432 (FreeAlgebra.ι ℂ p)=MonoidAlgebra.single (FreeMonoid.of p) (1:ℂ):=by
      simp [actualOldRawFreeBasis432,FreeAlgebra.equivMonoidAlgebraFreeMonoid,MonoidAlgebra.of_apply]
    rw [hι,MonoidAlgebra.single_mul_single,one_mul]
    rfl

theorem actualOldRawActualMonomialExpansion432(P:Raw):
    P=∑m∈(actualOldRawFreeBasis432 P).support,(actualOldRawFreeBasis432 P) m • word m.toList:=by
  classical
  apply actualOldRawFreeBasis432.injective
  simp only [map_sum,map_smul,actualOldRawFreeWord432,FreeMonoid.ofList_toList]
  ext m
  by_cases hm:m∈(actualOldRawFreeBasis432 P).support
  · simp [Finsupp.single_apply,Finset.sum_eq_single_of_mem m hm]
  · simp [Finsupp.single_apply,hm,Finsupp.not_mem_support_iff.mp hm]

variable {n:ℕ}[NeZero n]
abbrev ActualOldPhysicalPolynomialBranch432(n:ℕ):=List Factor×ActualOldRawFactorBranch432 n

def actualOldPhysicalPolynomialBranches432(a:ℝ)(U:Config n)(x:Site n)(P:Raw):
    List (ActualOldPhysicalPolynomialBranch432 n):=
  (actualOldRawFreeBasis432 P).support.toList.flatMap fun m=>
    (actualOldPhysicalWordBranches432 a U x m.toList).map fun b=>
      (m.toList,((actualOldRawFreeBasis432 P) m*b.1,b.2))

theorem actualOldPhysicalPolynomialBranchPhase432(a:ℝ)(U:Config n)(x:Site n)
    (P:Raw)(z:ℂ)(h:rawQuarter P=z•P)(b:ActualOldPhysicalPolynomialBranch432 n)
    (hb:b∈actualOldPhysicalPolynomialBranches432 a U x P)(hn:b.2.1≠0):
    (b.2.2.map actualOldNativeSlotPhase432).prod=z:=by
  classical
  obtain ⟨m,hm,hb⟩:=List.mem_flatMap.mp hb
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hb
  have he:(actualOldRawFreeBasis432 P) m≠0:=Finsupp.mem_support_iff.mp (Finset.mem_toList.mp hm)
  have hcoeff:coeffL m.toList P≠0:=by
    simpa [coeffL,coeff,actualOldRawFreeBasis432] using he
  exact actualOldPhysicalEigenBranchPhase432 a U x P z h m.toList hcoeff f hf
    (fun hz=>hn (by simp [hz]))

theorem actualOldPhysicalPolynomialBranchRead432(a:ℝ)(U:Config n)(x:Site n)(P:Raw):
    polyAt a U x P=
      ((actualOldPhysicalPolynomialBranches432 a U x P).map
        (fun b=>b.2.1 • mon b.2.2)).sum:=by
  classical
  nth_rw 1 [actualOldRawActualMonomialExpansion432 P]
  simp only [map_sum,map_smul,actualOldPhysicalPolynomialBranches432,List.map_flatMap,
    List.sum_flatten,List.map_map,Function.comp_apply]
  rw [←Finset.sum_toList]
  apply Finset.sum_congr rfl
  intro m _
  rw [actualOldPhysicalWordBranchRead432]
  simp [List.smul_sum,smul_smul]

end OrderedIndex
