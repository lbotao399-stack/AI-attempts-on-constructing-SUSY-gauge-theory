import Step08ArbitraryOddCellSign
namespace Paper
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Squared root-coordinate estimate for a direct odd b-cell with actual
coisometric coefficient b^-2. Constants are explicit in b, not uniform in b. -/
theorem oddGeneralCell_poincare {b : ℕ} (hb : Odd b)
    (s : Fin 4 → Fin b → ℤ) (hs : ∀ i j, s i j=1 ∨ s i j= -1)
    (v : (Fin 4 → Fin b) → E) (r : E) (B : ℝ)
    (hv : ∀ d, ‖v d-r‖≤B) :
    (∑ d, ‖v d‖^2) ≤
      4*(b:ℝ)^8*‖unsignedGeneralOddRow s v‖^2+
      (4*(b:ℝ)^12+2*(b:ℝ)^4)*B^2 := by
  have card : (Finset.univ : Finset (Fin 4 → Fin b)).card=b^4 := by simp
  have hsum : (∑ d, ‖v d-r‖) ≤ (b:ℝ)^4*B := by
    calc
      _ ≤ ∑ _d : Fin 4 → Fin b, B := Finset.sum_le_sum (fun d _ => hv d)
      _ = _ := by rw [Finset.sum_const,card,nsmul_eq_mul]; push_cast; rfl
  have hr : ‖r‖ ≤ (b:ℝ)^2*‖unsignedGeneralOddRow s v‖+(b:ℝ)^4*B :=
    (odd_general_cell_root_bound hb s hs v r).trans (by linarith)
  have hr2 : ‖r‖^2 ≤ 2*(b:ℝ)^4*‖unsignedGeneralOddRow s v‖^2+2*(b:ℝ)^8*B^2 := by
    have z := pow_le_pow_left₀ (norm_nonneg r) hr 2
    nlinarith [sq_nonneg ((b:ℝ)^2*‖unsignedGeneralOddRow s v‖-(b:ℝ)^4*B)]
  have hpoint (d : Fin 4 → Fin b) : ‖v d‖^2 ≤ 2*B^2+2*‖r‖^2 := by
    have z : ‖v d‖ ≤ B+‖r‖ := (norm_le_norm_sub_add (v d) r).trans (by linarith [hv d])
    have z2 := pow_le_pow_left₀ (norm_nonneg (v d)) z 2
    nlinarith [sq_nonneg (B-‖r‖)]
  calc
    _ ≤ ∑ _d : Fin 4 → Fin b, (2*B^2+2*‖r‖^2) :=
      Finset.sum_le_sum (fun d _ => hpoint d)
    _ = (b:ℝ)^4*(2*B^2+2*‖r‖^2) := by
      rw [Finset.sum_const,card,nsmul_eq_mul]; push_cast; rfl
    _ ≤ (b:ℝ)^4*(2*B^2+
      2*(2*(b:ℝ)^4*‖unsignedGeneralOddRow s v‖^2+2*(b:ℝ)^8*B^2)) := by gcongr
    _ = _ := by ring

/-- Sum the exact local odd-cell bounds across disjoint physical owner cells.
The actual signed tree path bounds supply B per cell, not duplicate reads. -/
theorem oddGeneralCell_global_poincare {b : ℕ} (hb : Odd b)
    {Cell : Type*} [Fintype Cell]
    (s : Cell → Fin 4 → Fin b → ℤ) (hs : ∀ c i j, s c i j=1 ∨ s c i j= -1)
    (v : Cell → (Fin 4 → Fin b) → E) (r : Cell → E) (B : Cell → ℝ)
    (hv : ∀ c d, ‖v c d-r c‖≤B c) :
    (∑ c, ∑ d, ‖v c d‖^2) ≤
      4*(b:ℝ)^8*(∑ c, ‖unsignedGeneralOddRow (s c) (v c)‖^2)+
      (4*(b:ℝ)^12+2*(b:ℝ)^4)*(∑ c, (B c)^2) := by
  calc
    _ ≤ ∑ c, (4*(b:ℝ)^8*‖unsignedGeneralOddRow (s c) (v c)‖^2+
      (4*(b:ℝ)^12+2*(b:ℝ)^4)*(B c)^2) :=
      Finset.sum_le_sum fun c _ => oddGeneralCell_poincare hb (s c) (hs c) (v c) (r c) (B c) (hv c)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]

#print axioms oddGeneralCell_poincare
#print axioms oddGeneralCell_global_poincare
end
end Paper
