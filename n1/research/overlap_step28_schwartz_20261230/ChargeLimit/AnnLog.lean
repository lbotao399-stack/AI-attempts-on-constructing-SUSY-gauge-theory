import ChargeLimit.AnnBoundary
import ChargeLimit.AnnMidpoint

/-! The bounded remainder in the AP sum of the actual homogeneous angular polynomial. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

def charge := 4 * Real.pi^2/3

lemma charge_pos : 0 < charge := by unfold charge; positivity

theorem logarithm (e : i ≠ j) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ+, 4 ≤ N.val →
    |(∑ k : Lattice N, lead i j (index k)) + charge * Real.log N.val| ≤ C := by
  obtain ⟨C,hC,h⟩ := midpoint i j
  have hp := charge_pos
  have hl : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + 48 * (2 * Real.pi^2 * Real.log 8) + charge * Real.log 2,by positivity,?_⟩
  intro N n
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have he := boundary n i j
  have ha : ∫ x in shell N, lead i j x =
      -charge * (Real.log 2 + Real.log N.val) := by
    rw [shell,angular (double_le N) e,Real.log_mul (by norm_num) hn.ne',charge]
  rw [ha] at he
  have hc := abs_le.mp (h N)
  have hb := abs_le.mp he
  rw [abs_le]
  constructor <;> nlinarith only [hc.1,hc.2,hb.1,hb.2,mul_pos hp hl']

end ChargeLimit.Annulus
