import XuGap.WilsonWord

/-!
# Integration in both separation directions

The outward motion has positive derivative with respect to log r.
For the inward motion from unit distance use t = -log r. Both
formulas use the same two linear maps on the weighted fields.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace XuGap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ H] [CompleteSpace H]
  (p q : E →L[ℂ] H)

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ H] [CompleteSpace H] in
theorem tested_integrable {f : ℝ → E} {x y : ℝ}
    (h : IntervalIntegrable f volume x y) :
    IntervalIntegrable (fun t => p (f t)) volume x y :=
  ⟨p.integrable_comp h.1, p.integrable_comp h.2⟩

theorem log_displacement (U : ℝ → H) (V Z : ℝ → E) (x y : ℝ)
    (hv : IntervalIntegrable V volume x y) (hz : IntervalIntegrable Z volume x y)
    (h : ∀ t ∈ Set.uIcc x y, HasDerivAt U (p (V t) + q (Z t)) t) :
    U y - U x = p (∫ t in x..y, V t) + q (∫ t in x..y, Z t) := by
  have a := tested_integrable p hv
  have b := tested_integrable q hz
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt h (a.add b),
    intervalIntegral.integral_add a b, p.intervalIntegral_comp_comm hv,
    q.intervalIntegral_comp_comm hz]

end XuGap
