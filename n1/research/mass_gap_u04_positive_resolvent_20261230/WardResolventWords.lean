import XuGap.WardResolventFisher
import XuGap.WardResolventCancel
import XuGap.WardGramIntegral

/-!
# From a local probability budget to original undivided words

All comparisons concern the actual normalized reading at m. The
comparison probability is used only to prove the scalar bound.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Sea (total total_cast)
namespace XuGap.WardResolvent

variable {n k : ℕ} [NeZero n] (β m t A : ℝ)

theorem from_history (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (hz : 0 < total n β m) {b d v : ℝ}
    (h : |residual β m t A n 0| ≤ b)
    (h' : |deriv (residual β m t A n) 0| ≤ d)
    (htree : budget (n := n) β m t Set.univ v) :
    normalized β m 2 (bottom 1 t) n ≤ cost (slotCount n) t * Real.exp (b+d+v) := by
  rw [Real.exp_add (b+d)]
  exact forward β m t e hm hm' ht hz (le_trans (le_abs_self _) (cancel β m t A e ht h h'))
    (root β m t e ht htree)

theorem physical_word (e : Even n) (hm : 0 ≤ m) (hm' : m ≤ 1) (ht : 0 < t)
    (hz : 0 < total n β m) {b d v : ℝ}
    (h : |residual β m t A n 0| ≤ b)
    (h' : |deriv (residual β m t A n) 0| ≤ d)
    (htree : budget (n := n) β m t Set.univ v)
    (f : Config n → Fin k → Slot n → ℂ) (hf : Continuous f)
    {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ U, gaugeDensity β U ≠ 0 → WardGram.cost (bottom 1 t) (f U) ≤ C) :
    ‖expectation β m k f‖ ≤ cost (slotCount n) t * Real.exp (b+d+v) * C := by
  refine (WardGram.actual_bound β m 2 (bottom 1 t) e hm (by decide)
    (bottom_pos _ ht) f hf hC).trans ?_
  rw [← total_cast β m e, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (from_history β m t A e hm hm' ht hz h h' htree) hc

#print axioms XuGap.WardResolvent.from_history
#print axioms XuGap.WardResolvent.physical_word

end XuGap.WardResolvent
