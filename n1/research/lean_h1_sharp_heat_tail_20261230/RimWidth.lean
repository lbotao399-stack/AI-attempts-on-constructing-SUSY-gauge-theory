import EnergyClaim

/-!
# Fitting each interval to the next cutoff
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

def width (h : ℝ) (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => h
  | n+1 => min h (A (n+1))⁻¹

theorem sizes {h : ℝ} (hh : 0 < h) {A : ℕ → ℝ} (ha : ∀ n, 0 < A n) :
    (∀ n, 0 < width h A n) ∧ (∀ n, width h A n ≤ h) ∧ width h A 0 = h := by
  refine ⟨?_,?_,rfl⟩
  · rintro (_|n)
    · exact hh
    · exact lt_min hh (inv_pos.mpr (ha _))
  · rintro (_|n)
    · exact le_rfl
    · exact min_le_left _ _

theorem small {h t : ℝ} {A : ℕ → ℝ} (ha : ∀ n, 0 < A n) (n : ℕ)
    (a : 0 ≤ t) (g : t < A (n+1)) : t * width h A (n+1) ≤ 1 := by
  rw [width]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) a).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (ha _),one_mul]
  exact g.le

#print axioms GoT.SlowEdge.width
#print axioms GoT.SlowEdge.sizes
#print axioms GoT.SlowEdge.small
end GoT.SlowEdge
