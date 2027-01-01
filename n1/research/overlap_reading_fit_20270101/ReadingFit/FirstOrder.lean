import ReadingFit.Taylor

/-! On a linear monomial only the diagonal and exactly one derivative remain. The derivative is taken in the argument of the occupied symbol. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

theorem first_ne (μ : Fin 4) : first μ ≠ 0 := by
  intro e
  have h := first_order μ
  rw [e,mass_zero] at h
  contradiction

theorem first_lower (μ : Fin 4) :
    (Finset.Iic (first μ)).erase 0 = {first μ} := by
  ext b
  rw [Finset.mem_erase,Finset.mem_Iic,Finset.mem_singleton]
  constructor
  · rintro ⟨h,v⟩
    have e : b μ ≠ 0 := by
      intro z
      apply h
      funext j
      by_cases q : j = μ
      · exact q.symm ▸ z
      · exact Nat.eq_zero_of_le_zero (by simpa [first,q] using v j)
    have a : b μ = 1 := by
      have x := v μ
      simp [first] at x
      omega
    funext j
    by_cases q : j = μ
    · simp [first,q,a]
    · exact le_antisymm (v j) (by simp [first,q])
  · rintro rfl
    exact ⟨first_ne μ,le_rfl⟩

theorem linear_monomial (μ : Fin 4) : monomial (first μ) (first μ) = -Complex.I := by
  have e : (∏ i, (((first μ i).descFactorial (first μ i)):ℂ)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    by_cases k : i = μ <;> simp [first,k]
  rw [monomial,first_order,e,mul_one,pow_one]

end ReadingFit

#print axioms ReadingFit.first_ne
#print axioms ReadingFit.first_lower
#print axioms ReadingFit.linear_monomial
