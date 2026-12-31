import TargetReconstruction.Energy.Real.Chain
import TargetReconstruction.Energy.Real.Values
import TargetReconstruction.Energy.Slope.Speed

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Speed.lean` (#2558, Guo Shaoyang).

 The clipped speed is computed before choosing any new cutoff sequence. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

theorem pure_conversion (g : RealData X) (i N : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    (p : 0 < X.rat i N x) :
    speed X i N x = (4 * Real.pi ^ 2 / 3) * X.rat i N x /
      ((X.rat i N x + (offset X i N + 1)) * (X.rat i N x + offset X i N)) * sensed X i N x := by
  have d := (rat_deriv g i N hx).differentiableAt.hasDerivAt
  rw [real_speed_eq g i N hx d, sensed, logDeriv_apply]
  simpa only [inv_one, mul_one] using
    convert_formula (u := deriv (X.rat i N) x) (v := X.V i) p (offset_pos X i N) one_pos

theorem real_speed_limit (g : RealData X) (hc : StrictMono c)
    (i : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    (t : Seen X x i c (deficit X D i x) (share D P i x) (reading X D P 1 i x)) :
    Tendsto (fun j => speed X i (c j) x) atTop (𝓝 (velocity X D P 1 i x)) := by
  have p := t.pos
  have u := (real_offset_limit g i).comp hc.tendsto_atTop
  have a := t.ratio
  have v := ((a.const_mul (4 * Real.pi ^ 2 / 3)).div
    ((a.add (u.add_const 1)).mul (a.add u)) (by positivity)).mul t.sensed
  have k := v.congr' (show (fun j => _ ) =ᶠ[atTop] fun j => speed X i (c j) x from by
    filter_upwards [a.eventually (lt_mem_nhds p)] with j hj
    exact (pure_conversion g i (c j) hx hj).symm)
  simpa only [add_zero, zero_add, mul_div_mul_right _ _ p.ne', velocity, factor,
    Pi.one_apply, Complex.one_re, mul_one] using k

theorem unit_bounds (i : ℕ) {x : ℝ}
    (p : 0 < share D P i x) (q : share D P i x ≤ 1) :
    4 * Real.pi ^ 2 / 3 / 2 ≤ factor D P 1 i x ∧
      factor D P 1 i x ≤ 4 * Real.pi ^ 2 / 3 := by
  have u : 0 < 4 * Real.pi ^ 2 / 3 := by positivity
  simp only [factor, Pi.one_apply, Complex.one_re, mul_one]
  refine ⟨?_, div_le_self u.le (by linarith)⟩
  exact div_le_div_of_nonneg_left u.le (by positivity) (by linarith)

end RealSlopes
