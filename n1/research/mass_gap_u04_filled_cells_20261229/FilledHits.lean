import XuGap.FilledBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums over marked hits

After the flags have been paid, retain any selection of the
allowed words at a template. The costs at different hits can be
charged at different roots. Removing square-free constraints
only increases the absolute sum.
-/

noncomputable section
namespace XuGap.Filled

variable {ι : Type} {k : ℕ} {D P : ℝ}

theorem paid_words (s : Fin k → Finset ι) (w : Fin k → ι → ℝ)
    (hw : ∀ j, ∀ i ∈ s j, 0 ≤ w j i)
    (hc : ∀ j, ∑ i ∈ s j, w j i ≤ D)
    (t : Finset (Fin k → ι)) (ht : t ⊆ Fintype.piFinset s)
    (f : (Fin k → ι) → ℝ) (hP : 0 ≤ P)
    (hf : ∀ v ∈ t, f v ≤ P * ∏ j, w j (v j)) :
    ∑ v ∈ t, f v ≤ P * D ^ k := by
  classical
  calc
    _ ≤ ∑ v ∈ t, P * ∏ j, w j (v j) := Finset.sum_le_sum hf
    _ ≤ ∑ v ∈ Fintype.piFinset s, P * ∏ j, w j (v j) :=
      Finset.sum_le_sum_of_subset_of_nonneg ht fun v hv _ => mul_nonneg hP
        (Finset.prod_nonneg fun j _ => hw j (v j) (Fintype.mem_piFinset.mp hv j))
    _ = P * ∏ j, ∑ i ∈ s j, w j i := by rw [← Finset.mul_sum, ← Finset.prod_univ_sum]
    _ ≤ P * ∏ _j : Fin k, D := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun j _ => Finset.sum_nonneg <| hw j) (fun j _ => hc j)) hP
    _ = _ := by simp

/-- There may be many supports, trees and flag choices with this arity.
The constant is charged once over those choices. -/
theorem templates {J : Type} (s : Finset J) (c f : J → ℝ)
    (hD : 0 ≤ D) (hc : ∑ j ∈ s, c j ≤ P)
    (hf : ∀ j ∈ s, f j ≤ c j * D ^ k) : ∑ j ∈ s, f j ≤ P * D ^ k := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hD _)

theorem pays_union {Λ : Type} [DecidableEq Λ] (labels : Fin k → Finset Λ)
    (h : (Finset.univ : Finset (Fin k)).toSet.PairwiseDisjoint labels) (r : ℝ) :
    r ^ (Finset.univ.biUnion labels).card = ∏ j, r ^ (labels j).card := by
  rw [Finset.card_biUnion h, Finset.prod_pow_eq_pow_sum]

#print axioms XuGap.Filled.paid_words
#print axioms XuGap.Filled.templates
#print axioms XuGap.Filled.pays_union

end XuGap.Filled
