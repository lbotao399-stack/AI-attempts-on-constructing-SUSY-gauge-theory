import XuGap.WardGramMoment
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A closed sharp threshold from two continuous trace probes

At an exact tie the unshifted probe tends to one half. Its partner
tends to two thirds. The signed combination counts the tie once.
-/

noncomputable section
open Filter
open scoped Topology
namespace XuGap.WardDefect

def probe (x c : ℝ) (p : ℕ) := c / (x^p + c)

theorem probe_inside {x c : ℝ} (hx : 0 ≤ x) (hl : x < 1) (hc : 0 < c) :
    Tendsto (probe x c) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hx hl
  have hh := (tendsto_const_nhds (x := c) (f := atTop (α := ℕ))).div
    (h.add_const c) (by simpa using hc.ne')
  simpa only [zero_add,div_self hc.ne'] using hh

theorem probe_outside {x c : ℝ} (hx : 1 < x) (hc : 0 < c) :
    Tendsto (probe x c) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt hx
  exact (tendsto_const_nhds (x := c)).div_atTop (tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right hc.le) h)

def gate (x : ℝ) (p : ℕ) := 3 * probe x 2 p - 2 * probe x 1 p

theorem gate_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (gate x) atTop (𝓝 (if x ≤ 1 then 1 else 0)) := by
  rcases lt_trichotomy x 1 with h|h|h
  · rw [if_pos h.le]
    have he := ((probe_inside hx h (show (0:ℝ) < 2 by norm_num)).const_mul 3).sub
      ((probe_inside hx h zero_lt_one).const_mul 2)
    norm_num at he
    exact he
  · subst x
    unfold gate probe
    norm_num
  · rw [if_neg (not_le.mpr h)]
    have he := ((probe_outside h (show (0:ℝ) < 2 by norm_num)).const_mul 3).sub
      ((probe_outside h zero_lt_one).const_mul 2)
    simp only [mul_zero,sub_zero] at he
    exact he

#print axioms XuGap.WardDefect.probe
#print axioms XuGap.WardDefect.probe_inside
#print axioms XuGap.WardDefect.probe_outside
#print axioms XuGap.WardDefect.gate
#print axioms XuGap.WardDefect.gate_limit

end XuGap.WardDefect
