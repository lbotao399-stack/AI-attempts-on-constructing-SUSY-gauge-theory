import XuGap.ActualU2PairedMinorPositive
import XuGap.ActualU2RestrictedSquareCoefficient
namespace XuGap.ActualU2OccupationSubsetCoefficient
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicGramPf ActualU2QuaternionicRowDilation
open ActualU2GramPfWedgeExpansion ActualU2GramPfLabeled ActualU2LabeledOccupationPolynomial ActualU2PairedMinorPositive
open ActualU2SquareCoefficient ActualU2RestrictedSquareCoefficient MvPolynomial
variable {r s:ℕ}
def pairedOccupationCoefficient (W:QRows s r) (A:Finset (Fin s)):ℂ :=
  coeff (subsetExponent A) (occupationPoly W)
theorem subsetExponent_injective {I:Type*} [Fintype I] [DecidableEq I]:
    Function.Injective (subsetExponent (I:=I)) := by
  intro A B h
  ext i
  have hh:=congrArg (fun z:I→₀ℕ=>z i) h
  change subsetExponent A i=subsetExponent B i at hh
  rw [subsetExponent_apply,subsetExponent_apply] at hh
  by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [ha,hb] at *
theorem occupation_as_pairedPolynomial (W:QRows s r):
    occupationPoly W=pairedPolynomial (pairedOccupationCoefficient W) := by
  ext e
  unfold pairedPolynomial
  simp only [coeff_sum,coeff_monomial]
  by_cases h:∃ A:Finset (Fin s),e=subsetExponent A
  · obtain ⟨A,rfl⟩:=h
    rw [Finset.sum_eq_single A]
    · simp [pairedOccupationCoefficient]
    · intro B _ hb
      have hn:subsetExponent B≠subsetExponent A:=subsetExponent_injective.ne hb
      simp [hn,Ne.symm hn]
    · simp
  · rw [occupationPoly_support W e (fun he=>h (by obtain ⟨A,_,he⟩:=he; exact ⟨A,he⟩))]
    symm
    apply Finset.sum_eq_zero
    intro B _
    have hn:e≠subsetExponent B:=fun he=>h ⟨B,he⟩
    simp [hn,Ne.symm hn]
theorem paired_occupation_coeff_wrong_size (W:QRows s r) (A:Finset (Fin s)) (h:A.card≠r):
    pairedOccupationCoefficient W A=0 := by
  unfold pairedOccupationCoefficient
  apply occupationPoly_support
  intro he
  obtain ⟨B,hB,he⟩:=he
  exact h (by rw [subsetExponent_injective he,hB])
theorem paired_occupation_coeff_nonnegative (W:QRows s r) (h:qRect W=W) (A:Finset (Fin s)):
    0≤pairedOccupationCoefficient W A:=occupationPoly_nonnegative_coeff W h _
theorem occupation_subset_eval (W:QRows s r) (A:Finset (Fin s)) (hA:A.card=r):
    eval (fun i=>if i∈A then (1:ℂ) else 0) (occupationPoly W)=pairedOccupationCoefficient W A := by
  rw [occupation_as_pairedPolynomial]
  unfold pairedPolynomial
  rw [map_sum]
  simp only [eval_monomial]
  rw [Finset.sum_eq_single A]
  · have hprod:(subsetExponent A).prod (fun i n=>(if i∈A then (1:ℂ) else 0)^n)=1 := by
      unfold subsetExponent
      rw [←Finsupp.prod_finset_sum_index (fun a=>pow_zero _) (fun a b c=>pow_add _ _ _)]
      apply Finset.prod_eq_one
      intro i hi
      simp [hi]
    rw [hprod,mul_one]
  · intro B _ hb
    by_cases hB:B.card=r
    · have hn:¬B⊆A := by
        intro hs
        exact hb (Finset.eq_of_subset_of_card_le hs (by omega))
      obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp hn
      have hprod:(subsetExponent B).prod (fun i n=>(if i∈A then (1:ℂ) else 0)^n)=0 := by
        unfold subsetExponent
        rw [←Finsupp.prod_finset_sum_index (fun a=>pow_zero _) (fun a b c=>pow_add _ _ _)]
        apply Finset.prod_eq_zero hi
        simp [hn]
      rw [hprod,mul_zero]
    · rw [paired_occupation_coeff_wrong_size W B hB,zero_mul]
  · simp
theorem paired_occupation_square_restricted (W:QRows s r) (tested fixed:Finset (Fin s))
    (hd:Disjoint tested fixed):
    coeff (requiredExponent tested fixed) (occupationPoly W^2)=
      ∑ A∈(Finset.univ.filter fun A:Finset (Fin s)=>A\tested=fixed),
        pairedOccupationCoefficient W A*pairedOccupationCoefficient W (fixed∪(tested\A)) := by
  have he:=restricted_square_full_coefficient (pairedOccupationCoefficient W) tested fixed hd
  rw [←occupation_as_pairedPolynomial W] at he
  exact he
#print axioms subsetExponent_injective
#print axioms occupation_as_pairedPolynomial
#print axioms paired_occupation_coeff_wrong_size
#print axioms paired_occupation_coeff_nonnegative
#print axioms occupation_subset_eval
#print axioms paired_occupation_square_restricted
end
end XuGap.ActualU2OccupationSubsetCoefficient
