import XuGap.Sprint22CompensatedPair
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-! Interface from evaluated scalar or operator rows to the summed
quantities in normalized_period_pair. The order and phase of the product
are supplied by the source. We neither reorder operators nor infer a sign. -/
noncomputable section
namespace XuGap.Sprint22
open Finset

structure Rows (R : Type*) [NormedAddCommGroup R] (p m B C : ℕ) (E : ℝ) where
  layer : Layer p m B C E 1
  entry : Site p → ℕ → R
  bound : ∀ o n, ‖entry o n‖ ≤ layer.fee o n

namespace Rows
variable {R : Type*} [NormedAddCommGroup R] [CompleteSpace R]
  {p m B C : ℕ} [NeZero p] {E : ℝ} (r : Rows R p m B C E)

def collect := ∑ o, ∑' n, r.entry o n

theorem sum_at (hm : 0 < m) (o : Site p) : Summable (r.entry o) :=
  Summable.of_norm_bounded _ (r.layer.at_root hm o) (r.bound o)

theorem norm_collect (hm : 0 < m) : ‖r.collect‖ ≤ r.layer.total := by
  unfold collect Layer.total
  refine (norm_sum_le _ _).trans (sum_le_sum fun o _ => ?_)
  exact (r.sum_at hm o).hasSum.norm_le_of_bounded (r.layer.at_root hm o).hasSum (r.bound o)

theorem period_bound (hm : 0 < m) :
    ‖r.collect‖ ≤ coverPrice B C * (m : ℝ) ^ 4 * E := by
  simpa only [mul_one] using (r.norm_collect hm).trans (r.layer.total_le hm)

end Rows

def terminalPrice (B C m : ℕ) (Kc K₁ K₂ : ℝ) : ℝ :=
  let c := coverPrice B C * (m : ℝ) ^ 4
  c * Kc + (c * K₁) * (c * K₂)

/-- At level zero one gain belongs to the connected term and one to
the first factor in the disconnected product. The factor order is fixed. -/
theorem terminal_period_bound {R : Type*} [NormedRing R] [NormedSpace ℂ R] [CompleteSpace R]
    {p m B C : ℕ} [NeZero p] {Kc K₁ K₂ ε : ℝ} (hm : 0 < m)
    (c : Rows R p m B C (Kc * ε)) (u : Rows R p m B C (K₁ * ε))
    (v : Rows R p m B C K₂) (phase : ℂ) (hphase : ‖phase‖ = 1) :
    ‖c.collect + phase • (u.collect * v.collect)‖ ≤ terminalPrice B C m Kc K₁ K₂ * ε := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hphase, one_mul]
  have hu := u.period_bound hm
  have hv := v.period_bound hm
  refine (add_le_add (c.period_bound hm) ((norm_mul_le _ _).trans
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)))).trans_eq ?_
  unfold terminalPrice
  ring

/-- Pointwise supplier for the operator hypothesis of normalized_period_pair.
The rows may be chosen separately at each configuration where the estimates hold. -/
theorem terminal_action {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {p m B C : ℕ} [NeZero p] {Kc K₁ K₂ ε : ℝ} (hm : 0 < m)
    (c : Rows (H →L[ℂ] H) p m B C (Kc * ε)) (u : Rows (H →L[ℂ] H) p m B C (K₁ * ε))
    (v : Rows (H →L[ℂ] H) p m B C K₂) (phase : ℂ) (hphase : ‖phase‖ = 1) (w : H) :
    ‖(c.collect + phase • (u.collect * v.collect)) w‖ ≤
      terminalPrice B C m Kc K₁ K₂ * ε * ‖w‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (terminal_period_bound hm c u v phase hphase) (norm_nonneg _))

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.Rows.sum_at
#print axioms XuGap.Sprint22.Rows.norm_collect
#print axioms XuGap.Sprint22.Rows.period_bound
#print axioms XuGap.Sprint22.terminal_period_bound
#print axioms XuGap.Sprint22.terminal_action
