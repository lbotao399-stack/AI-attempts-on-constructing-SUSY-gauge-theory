import BoundaryWords.Regroup

/-! One lower bound for each positive harmonic is enough. No upper bound on those readings enters. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open ThermalWords Finset
variable {d i j k l : ℕ} {B : ℝ}
variable {F : ℕ → ℝ} {u : ℝ}

theorem one_sided (h : F 0 = 0) (p : 0 ≤ B) (hu : 0 ≤ u)
    (a : ∀ k, 0 < k → k ≤ d → -(((k:ℝ)+1)*B) ≤ F k) :
    signedRead u d F ≤ 16*u*B := by
  have e : -(4*B) ≤ ∑ j ∈ range d, spectralWeight d j * F (j+1) := by
    calc
      _ ≤ -((∑ j ∈ range d, spectralWeight d j * (((j+1:ℕ):ℝ)+1))*B) :=
        neg_le_neg (mul_le_mul_of_nonneg_right (spectral_area _) p)
      _ ≤ _ := by
        rw [sum_mul,← sum_neg_distrib]
        refine sum_le_sum fun j hj => ?_
        rw [mul_assoc,← mul_neg]
        exact mul_le_mul_of_nonneg_left (a _ (Nat.succ_pos _) (mem_range.mp hj))
          (spectral_nonneg (mem_range.mp hj))
  rw [grouped h]
  exact (mul_le_mul_of_nonpos_left e (by simp; positivity : -(4*u) ≤ 0)).trans_eq (by ring)

#print axioms BoundaryWords.one_sided

end BoundaryWords
end
