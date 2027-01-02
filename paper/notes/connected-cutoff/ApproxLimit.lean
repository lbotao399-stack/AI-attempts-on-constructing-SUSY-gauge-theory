import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Convergence from arbitrarily accurate convergent approximations -/
namespace Paper.Occupied
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The approximating sequence, its limit and the start of the tail
may all depend on the tolerance. -/
theorem approx_cauchySeq (x : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (y : ℕ → E) (z : E),
      Tendsto y atTop (𝓝 z) ∧ ∀ᶠ n in atTop, ‖x n - y n‖ ≤ ε) :
    CauchySeq x := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hp : 0 < ε/2/2 := half_pos (half_pos hε)
  obtain ⟨y,z,hy,he⟩ := h (ε/2/2) hp
  have hs : ∀ᶠ n in atTop, dist (x n) z < ε/2 := by
    filter_upwards [he,Metric.tendsto_nhds.mp hy _ hp] with n hn hd
    rw [← dist_eq_norm] at hn
    exact (dist_triangle _ (y n) _).trans_lt
      ((add_lt_add_of_le_of_lt hn hd).trans_eq (add_halves _))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  refine ⟨N, fun m hm n hn => ?_⟩
  exact (dist_triangle_right _ _ z).trans_lt
    ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves _))

theorem approx_limit [CompleteSpace E] (x : ℕ → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (y : ℕ → E) (z : E),
      Tendsto y atTop (𝓝 z) ∧ ∀ᶠ n in atTop, ‖x n - y n‖ ≤ ε) :
    ∃ z : E, Tendsto x atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete (approx_cauchySeq x h)

/-- The eventual error bound survives the limit without enlargement. -/
theorem approx_limit_error {x y : ℕ → E} {w z : E} {ε : ℝ}
    (hx : Tendsto x atTop (𝓝 w)) (hy : Tendsto y atTop (𝓝 z))
    (h : ∀ᶠ n in atTop, ‖x n - y n‖ ≤ ε) : ‖w - z‖ ≤ ε :=
  le_of_tendsto (hx.sub hy).norm h

end Paper.Occupied
