import TargetThinPressure.Probe

/-! Compare the two empty words using one orientation and a right factor that inverts only the massive direction. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

theorem probe_empty {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ × Bool ≃ ι)
    (hr : C.map star = C) (hs : Cᵀ = -C) (h₂ : C * C = -1)
    (hc : pfaffian e C ≠ 0) (hd : Dᵀ = -D) (hi : R * D = 1)
    (ha : Aᵀ = -A) {b : ι → ℝ} (hb : ∀ k, 1 ≤ b k)
    (he : ∀ k, ‖vec (A * R) k‖ ≤ b k) :
    ‖probe A []‖ ≤ Real.sqrt (∏ k, b k) * ‖probe D []‖ := by
  have a : 0 ≤ ∏ k, b k := Finset.prod_nonneg fun i _ => zero_le_one.trans (hb i)
  have r : (A * R) * D = A := by rw [mul_assoc,hi,mul_one]
  have d : ‖A.det‖ ≤ (∏ k, b k) * ‖D.det‖ := by
    calc
      _ = ‖(A * R).det‖ * ‖D.det‖ := by rw [← norm_mul, ← det_mul,r]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (det_rows (A * R) b (fun k => zero_lt_one.trans_le (hb k)) he)
        (norm_nonneg _)
  simp only [probe,word,List.map_nil,List.prod_nil,mul_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt a,square_abs e hr hs h₂ hc ha,square_abs e hr hs h₂ hc hd,← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (sq_nonneg _)

end
end TargetThinPressure

#print axioms TargetThinPressure.probe_empty
