import MarkedProduct.Placement

/-! Cancel the common terminal segment only after proving it has nonzero weight on the second representation. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

variable {v w : ℕ → ℝ} {q N : ℕ}

structure Joint (v w : ℕ → ℝ) (q N : ℕ) : Prop where
  reach : q ≤ N
  regular : ∀ j < N, w j ≠ 0
  base : Placement v w 0 N
  probe : Placement v w q N

theorem last_pos (t : Joint v w q N) : 0 < |last w q N| := by
  apply abs_pos.mpr
  intro p
  have y := join w t.reach
  rw [p, mul_zero] at y
  exact first_ne t.regular y.symm

theorem compare (t : Joint v w q N) :
    (9/25)*|first w q| ≤ |first v q| ∧ |first v q| ≤ (25/9)*|first w q| := by
  obtain ⟨a,b⟩ := ratio t.base
  rw [from_zero,from_zero,← join v t.reach, ← join w t.reach,abs_mul,abs_mul] at a b
  obtain ⟨c,d⟩ := ratio t.probe
  have p := last_pos t
  have r := abs_nonneg (first v q)
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [a,mul_le_mul_of_nonneg_left d r]
  · apply le_of_mul_le_mul_right _ p
    linarith only [b,mul_le_mul_of_nonneg_left c r]

theorem cost_bounds (t : Joint v w q N) :
    (9/25)*Real.exp (chargeCost w q) ≤ |first v q| ∧
    |first v q| ≤ (25/9)*Real.exp (chargeCost w q) := by
  rw [exp_prefix (fun j h => t.regular j (lt_of_lt_of_le h t.reach))]
  exact compare t

theorem positive (t : Joint v w q N) : 0 < |first v q| :=
  (mul_pos (by norm_num : (0:ℝ) < 9/25) (Real.exp_pos _)).trans_le (cost_bounds t).1

end MarkedProduct

#print axioms MarkedProduct.last_pos
#print axioms MarkedProduct.compare
#print axioms MarkedProduct.cost_bounds
#print axioms MarkedProduct.positive
