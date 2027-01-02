import TargetThinAnnihilator.Functional

/-! A fixed list of raw words on the Wilson support. Its coefficients may depend on the full field. No measurable choice of expansions is needed. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {ι : Type*} (s : Finset ι) (p : ι → List (Component N)) (b : ι → ℝ)

def represents (β : ℝ) (c : SU2 → ℝ) (A : Observable N) : Prop :=
  ∀ U, wilsonWeight β c U ≠ 0 →
    ∃ u : ι → ℂ, (∀ i ∈ s, ‖u i‖ ≤ b i) ∧ A U = ∑ i ∈ s, u i • word (p i)

theorem densitySum {A : Observable N} (h : represents s p b β c A)
    (l : List (Component N)) (U : Links N) :
    ‖density β c (fun V => word l * A V) U‖ ≤
      ∑ i ∈ s, b i * ‖density β c (fun _ => word (l ++ p i)) U‖ := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [density, hw]
  obtain ⟨u,hu,hA⟩ := h U hw
  rw [← physical_test]
  have he : physical β c A U (word l) =
      ∑ i ∈ s, u i * density β c (fun _ => word (l ++ p i)) U := by
    rw [physical_test]
    simp only [density, hA, word_append, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm]
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu i hi) (norm_nonneg _)

theorem variationSum (hc : IsCutoff c) {A : Observable N} (ha : Tame A)
    (h : represents s p b β c A) (l : List (Component N)) :
    variation β c (fun V => word l * A V) ≤
      ∑ i ∈ s, b i * variation β c (fun _ => word (l ++ p i)) := by
  have hs (i : ι) (_hi : i ∈ s) :=
    (density_integrable hc β (tame_const (word (l ++ p i)))).norm.const_mul (b i)
  have ht := integral_mono (density_integrable hc β ((tame_const (word l)).mul ha)).norm
    (integrable_finsetSum s hs) (densitySum s p b h l)
  rw [integral_finsetSum s hs] at ht
  simp only [integral_const_mul] at ht
  exact ht

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.represents
#print axioms TargetThinAnnihilator.densitySum
#print axioms TargetThinAnnihilator.variationSum
