import TermSplit
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000


open Finset

theorem cancel_primary (a b Z q : ℝ) (hz : Z ≠ 0) (hq : q ≠ 0) :
    b - b/(Z*q) * (q*Z) = 0 ∧
      a - b/(Z*q) * (-Z) = a + b/q := by
  constructor <;> field_simp <;> ring

theorem coefficient_scale (a b Z q : ℝ) (hz : Z ≠ 0) (hq : q ≠ 0)
    (he : a+b/q ≠ 0) :
    Z/(a+b/q) * (a-b/(Z*q)*(-Z)) = Z := by
  rw [(cancel_primary a b Z q hz hq).2, div_mul_cancel₀ _ he]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def gauge (q : ℝ) (R L : E) := -q⁻¹ • (R + L)

theorem current (q : ℝ) (hq : q ≠ 0) (R L : E) :
    -L - q • gauge q R L = R := by
  rw [gauge, neg_smul, smul_neg, smul_inv_smul₀ hq]
  abel

theorem changed_current (q : ℝ) (hq : q ≠ 0) (R L K : E) :
    -(L - q • K) - q • (gauge q R L + K) = R := by
  rw [smul_add]
  calc
    _ = -L - q • gauge q R L := by abel
    _ = R := current q hq R L

theorem original_difference (q : ℝ) (L G K : E) :
    (L - q • K) + (G + K) = L + G + (1-q) • K := by
  rw [sub_smul, one_smul]
  abel

theorem ordered_breaking {ι : Type*} [Fintype ι] (q : ℝ) (e : ι → ℝ)
    (he : ∑ i, e i = q-1) (b : ι → E) (L G K : E) :
    (∑ i, (b i - e i • K)) - ((L - q • K) + (G+K)) =
      (∑ i, b i) - (L+G) := by
  rw [sum_sub_distrib, ← sum_smul, he, sub_smul, one_smul]
  abel

theorem normalization (q c : ℝ) (L G : E) :
    - (c • L) - q • (c • G) = c • (-L - q • G) := by
  rw [smul_sub, smul_neg, smul_comm q]

#print axioms Overlap.PhysicalDraw.cancel_primary
#print axioms Overlap.PhysicalDraw.coefficient_scale
#print axioms Overlap.PhysicalDraw.gauge
#print axioms Overlap.PhysicalDraw.current
#print axioms Overlap.PhysicalDraw.changed_current
#print axioms Overlap.PhysicalDraw.original_difference
#print axioms Overlap.PhysicalDraw.ordered_breaking
#print axioms Overlap.PhysicalDraw.normalization

end Overlap.PhysicalDraw
