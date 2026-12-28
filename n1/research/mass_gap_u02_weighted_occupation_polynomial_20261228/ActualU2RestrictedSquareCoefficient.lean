import XuGap.ActualU2SquareCoefficient
namespace XuGap.ActualU2RestrictedSquareCoefficient
noncomputable section
open scoped BigOperators
open Finset
open ActualU2SquareCoefficient
variable {I:Type*} [Fintype I] [DecidableEq I]
def requiredExponent (tested fixed:Finset I):I→₀ℕ:=subsetExponent tested+subsetExponent fixed+subsetExponent fixed
theorem requiredExponent_apply (tested fixed:Finset I) (i:I):requiredExponent tested fixed i=
    (if i∈tested then 1 else 0)+(if i∈fixed then 1 else 0)+(if i∈fixed then 1 else 0) := by
  simp [requiredExponent,Finsupp.add_apply,subsetExponent_apply]
theorem restricted_complement_characterization (tested fixed A B:Finset I) (hd:Disjoint tested fixed):
    subsetExponent A+subsetExponent B=requiredExponent tested fixed ↔
      A\tested=fixed ∧ B=fixed∪(tested\A) := by
  constructor
  · intro h
    have hh (i:I):(if i∈A then 1 else 0)+(if i∈B then 1 else 0)=requiredExponent tested fixed i := by
      have he:=congrArg (fun z:I→₀ℕ=>z i) h
      simpa [Finsupp.add_apply,subsetExponent_apply] using he
    have hf (i:I) : i∈fixed → i∉tested := fun hi ht=>Finset.disjoint_left.mp hd ht hi
    constructor
    · ext i
      have he:=hh i
      rw [requiredExponent_apply] at he
      by_cases ht:i∈tested <;> by_cases hf0:i∈fixed <;> by_cases ha:i∈A <;> by_cases hb:i∈B <;>
        simp [ht,hf0,ha,hb] at *
    · ext i
      have he:=hh i
      rw [requiredExponent_apply] at he
      by_cases ht:i∈tested <;> by_cases hf0:i∈fixed <;> by_cases ha:i∈A <;> by_cases hb:i∈B <;>
        simp [ht,hf0,ha,hb] at *
  · rintro ⟨ha,rfl⟩
    ext i
    have he:=congrArg (fun S:Finset I=>i∈S) ha
    change (i∈A\tested)=(i∈fixed) at he
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,requiredExponent_apply]
    have hf: i∈fixed→i∉tested := fun h1 h2=>Finset.disjoint_left.mp hd h2 h1
    by_cases ht:i∈tested <;> by_cases hf0:i∈fixed <;> by_cases ha0:i∈A <;> simp [ht,hf0,ha0] at *
theorem restricted_square_full_coefficient (P:Finset I→ℂ) (tested fixed:Finset I) (hd:Disjoint tested fixed):
    MvPolynomial.coeff (requiredExponent tested fixed) (pairedPolynomial P^2)=
      ∑ A∈(Finset.univ.filter fun A:Finset I=>A\tested=fixed),P A*P (fixed∪(tested\A)) := by
  rw [pow_two]
  unfold pairedPolynomial
  simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases ha:A\tested=fixed
  · rw [if_pos ha,Finset.sum_eq_single (fixed∪(tested\A))]
    · have he:subsetExponent A+subsetExponent (fixed∪(tested\A))=requiredExponent tested fixed:=
        (restricted_complement_characterization tested fixed A _ hd).mpr ⟨ha,rfl⟩
      simp [he,add_comm (subsetExponent (fixed∪(tested\A))) (subsetExponent A),mul_comm]
    · intro B _ hb
      have hn:subsetExponent A+subsetExponent B≠requiredExponent tested fixed:=fun he=>hb ((restricted_complement_characterization tested fixed A B hd).mp he).2
      have hn':subsetExponent B+subsetExponent A≠requiredExponent tested fixed:=by rw [add_comm]; exact hn
      simp [hn,Ne.symm hn,hn',Ne.symm hn']
    · simp
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro B _
    have hn:subsetExponent A+subsetExponent B≠requiredExponent tested fixed:=fun he=>ha ((restricted_complement_characterization tested fixed A B hd).mp he).1
    have hn':subsetExponent B+subsetExponent A≠requiredExponent tested fixed:=by rw [add_comm]; exact hn
    simp [hn,Ne.symm hn,hn',Ne.symm hn']
#print axioms requiredExponent_apply
#print axioms restricted_complement_characterization
#print axioms restricted_square_full_coefficient
end
end XuGap.ActualU2RestrictedSquareCoefficient
