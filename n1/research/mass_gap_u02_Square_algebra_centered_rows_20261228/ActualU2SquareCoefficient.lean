import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Complex.Basic
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2SquareCoefficient
noncomputable section
open scoped BigOperators
open Finset
variable {I:Type*} [Fintype I] [DecidableEq I]
def subsetExponent (A:Finset I):I→₀ℕ:=∑ i∈A,Finsupp.single i 1
theorem subsetExponent_apply (A:Finset I) (i:I):subsetExponent A i=if i∈A then 1 else 0 := by
  simp [subsetExponent,Finsupp.finset_sum_apply,Finsupp.single_apply]
theorem complement_exponent (A B:Finset I):
    subsetExponent A+subsetExponent B=subsetExponent univ ↔ B=univ\A := by
  constructor
  · intro h
    ext i
    have hh:=congrArg (fun z:I→₀ℕ=>z i) h
    change (subsetExponent A+subsetExponent B) i=subsetExponent univ i at hh
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,subsetExponent_apply] at hh
    simp only [Finset.mem_univ,if_true] at hh
    by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [ha,hb] at *
  · intro h
    subst B
    ext i
    rw [Finsupp.add_apply,subsetExponent_apply,subsetExponent_apply,subsetExponent_apply]
    by_cases ha:i∈A <;> simp [ha]
def pairedPolynomial (P:Finset I→ℂ):MvPolynomial I ℂ :=
  ∑ A:Finset I,MvPolynomial.monomial (subsetExponent A) (P A)
theorem square_full_coefficient (P:Finset I→ℂ):
    MvPolynomial.coeff (subsetExponent (univ:Finset I)) (pairedPolynomial P^2)=
      ∑ A:Finset I,P A*P (univ\A) := by
  rw [pow_two]
  unfold pairedPolynomial
  simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_eq_single (univ\A)]
  · have he:subsetExponent A+subsetExponent (univ\A)=subsetExponent univ := (complement_exponent _ _).mpr rfl
    rw [add_comm] at he
    simp [he,mul_comm]
  · intro B _ hB
    have hn:subsetExponent A+subsetExponent B≠subsetExponent univ:=fun h=>hB ((complement_exponent _ _).mp h)
    have hn' : subsetExponent B+subsetExponent A≠subsetExponent univ:=by rw [add_comm]; exact hn
    simp [hn,Ne.symm hn,hn',Ne.symm hn']
  · simp
#print axioms subsetExponent_apply
#print axioms complement_exponent
#print axioms square_full_coefficient
end
end XuGap.ActualU2SquareCoefficient
