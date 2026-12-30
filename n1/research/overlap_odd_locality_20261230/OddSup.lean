import OddScale
import OddBound

/-!
# One support-preserving error bound for any finite seminorm family
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance

theorem sup_bound (χ f : Test) (c : ∀ x, ‖x‖ ≤ 1 → χ x = 1) (S : Finset (ℕ × ℕ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, ∀ ha : 0 < a, a ≤ 1 →
      S.sup (schwartzSeminormFamily ℂ E4 ℂ) (f - cut χ f a ha) ≤ a * K := by
  let b := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ (i.1+1) i.2 f + cost χ f (i.1+1) i.2
  have h : ∀ i ∈ S, 0 ≤ |b i| := fun _ _ => abs_nonneg _
  have n := Finset.sum_nonneg h
  refine ⟨_,n,fun a ha up => Seminorm.finset_sup_apply_le (mul_nonneg ha.le n) ?_⟩
  rintro ⟨k,j⟩ hj
  apply (cut_bound χ f a ha up c k j).trans
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self (b (k,j))).trans (Finset.single_le_sum h hj)) ha.le

#print axioms OddLocal.sup_bound
end OddLocal
