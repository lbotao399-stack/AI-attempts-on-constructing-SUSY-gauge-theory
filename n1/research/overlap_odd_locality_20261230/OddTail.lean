import OddTaper

/-!
# A seminorm gain for a Schwartz test vanishing on a growing ball
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open Set
theorem tail_gain (w : Test) (a : ℝ) (ha : 0 < a)
    (h : tsupport w ⊆ {x : E4 | 1 ≤ a * ‖x‖}) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n w ≤ a * SchwartzMap.seminorm ℂ (k+1) n w := by
  refine SchwartzMap.seminorm_le_bound ℂ k n w (by positivity) fun x => ?_
  by_cases u : x ∈ tsupport w
  · have z : 1 ≤ a * ‖x‖ := h u
    calc _ ≤ a * ‖x‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n w x‖) :=
          le_mul_of_one_le_left (by positivity) z
      _ = a * (‖x‖ ^ (k+1) * ‖iteratedFDeriv ℝ n w x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (k+1) n w x) ha.le
  · have z := image_eq_zero_of_nmem_tsupport
      (show x ∉ tsupport (iteratedFDeriv ℝ n w) from fun v =>
        u (tsupport_iteratedFDeriv_subset n v))
    rw [z, norm_zero, mul_zero]
    positivity

#print axioms OddLocal.tail_gain
end OddLocal
