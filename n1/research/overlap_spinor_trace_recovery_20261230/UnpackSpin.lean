import ContractionRows
import ContractionColumns

/-!
# The six spin components detect every alternating matrix entry
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

def Seen (T : Theory) (W : Fin 4 → Fin 4 → T.L)
    (x : Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ) : Prop :=
  test T (x 0 0) W = 0 ∧ test T (x 1 1) W = 0 ∧
    test T (x 0 1) W + test T (x 1 0) W = 0

theorem recover_skew (T : Theory) (W : Fin 4 → Fin 4 → T.L)
    (r : Seen T W row) (c : Seen T W col) :
    skew T W 0 1 = 0 ∧ skew T W 0 2 = 0 ∧ skew T W 0 3 = 0 ∧
    skew T W 1 2 = 0 ∧ skew T W 1 3 = 0 ∧ skew T W 2 3 = 0 := by
  obtain ⟨r₀,r₁,r₂⟩ := r
  obtain ⟨c₀,c₁,c₂⟩ := c
  rw [expand_row00] at r₀
  rw [expand_row11] at r₁
  rw [expand_row01, expand_row10] at r₂
  rw [expand_col00] at c₀
  rw [expand_col11] at c₁
  rw [expand_col01, expand_col10] at c₂
  have n : (4:ℂ) ≠ 0 := by norm_num
  have ni := mul_ne_zero n Complex.I_ne_zero
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply smul_right_injective _ ni
    dsimp only
    linear_combination (norm := module) r₀ - r₁ + c₀ - c₁
  · apply smul_right_injective _ n
    dsimp only
    linear_combination (norm := module) c₀ + c₁ - r₀ - r₁
  · apply smul_right_injective _ ni
    dsimp only
    linear_combination (norm := module) -r₂ - c₂
  · apply smul_right_injective _ ni
    dsimp only
    linear_combination (norm := module) r₂ - c₂
  · apply smul_right_injective _ n
    dsimp only
    linear_combination (norm := module) -r₀ - r₁ - c₀ - c₁
  · apply smul_right_injective _ ni
    dsimp only
    linear_combination (norm := module) c₀ - c₁ - r₀ + r₁

#print axioms TraceBalance.Seen
#print axioms TraceBalance.recover_skew
end TraceBalance
