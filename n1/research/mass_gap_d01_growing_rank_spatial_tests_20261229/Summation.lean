import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

/-- The minimum over the pair is summed only once. This is the exact
convergence criterion for its scalar upper bound. -/
theorem pair_series (ε γ : ℝ) :
    Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^(2-2*ε-γ)) ↔ 2*ε+γ < 1 := by
  have h := Real.summable_one_div_nat_add_rpow 1 (2-2*ε-γ)
  have a : ∀ n : ℕ, |(n:ℝ)+1| = (n:ℝ)+1 := fun _ => abs_of_pos (by positivity)
  simp_rw [a] at h
  rw [h]
  constructor <;> intro <;> linarith

theorem open_margin (γ : ℝ) (h : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ 2*ε+γ < 1 ∧
        Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^(2-2*ε-γ)) := by
  refine ⟨(1-γ)/4,by linarith,by linarith,?_⟩
  exact (pair_series _ _).mpr (by linarith)

/-- Every nonpaired vertex still pays one positive power of width.
Its remaining log exponent is nonpositive at the same choice of ε. -/
theorem single_series (ε γ : ℝ) (ep : 0 ≤ ε) (room : 2*ε + γ < 1) :
    Summable (fun n : ℕ => (1/2:ℝ)^n * ((n:ℝ)+1)^(-1+ε+γ)) := by
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  apply Summable.of_nonneg_of_le (by intro n; positivity) _ geo
  intro n
  have hb : ((n:ℝ)+1)^(-1+ε+γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  exact mul_le_of_le_one_right (by positivity) hb

theorem excluded_endpoint (ε : ℝ) (ep : 0 ≤ ε) :
    ¬ Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^(2-2*ε-(1:ℝ))) := by
  rw [pair_series]
  linarith

#print axioms Overlap.Spatial.pair_series
#print axioms Overlap.Spatial.open_margin
#print axioms Overlap.Spatial.single_series
#print axioms Overlap.Spatial.excluded_endpoint

end Overlap.Spatial
