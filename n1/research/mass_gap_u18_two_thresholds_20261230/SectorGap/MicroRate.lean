import GoT.Compat

/-!
# What remains after normalizing a dimension-three pair

The scalar coefficient is common. The first possible label has
dimension three. Thus at output weight twelve its matrix element
is bounded by d^(-4+δ). A weight bounded by d^4 suffices.
-/

noncomputable section
open scoped Topology
open Filter

namespace SectorGap.Micro

theorem normalized {d δ C B : ℝ} (hd : 0 < d) (d1 : d ≤ 1)
    (hc : 0 ≤ C) {w x u : ℂ} (hw : ‖w‖ ≤ d^4)
    (e : ‖x-u‖ ≤ 2 * (C * d^δ)) (b : ‖u‖ ≤ B * d^((-4:ℝ)+δ)) :
    ‖w*x‖ ≤ (2*C+B) * d^δ := by
  have p : d^4 * d^((-4:ℝ)+δ) = d^δ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hd]
    congr 1
    push_cast
    ring
  have t : ‖x‖ ≤ ‖x-u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-u) u
  have f : d^4 ≤ 1 := pow_le_one₀ hd.le d1
  rw [norm_mul,add_mul]
  calc
    _ ≤ d^4 * (2 * (C*d^δ) + B * d^((-4:ℝ)+δ)) :=
      mul_le_mul hw (t.trans (add_le_add e b)) (norm_nonneg _) (by positivity)
    _ = d^4 * (2*C*d^δ) + B * d^δ := by
      rw [mul_add,← mul_assoc 2,mul_left_comm (d^4) B,p]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (by positivity) f) le_rfl

theorem vanish {d : ℕ → ℝ} {δ C B : ℝ} {w x u : ℕ → ℂ}
    (p : 0 < δ) (hc : 0 ≤ C)
    (hd : ∀ n, 0 < d n) (z : Tendsto d atTop (𝓝 0)) (hw : ∀ n, ‖w n‖ ≤ d n ^ 4)
    (e : ∀ᶠ n in atTop, ‖x n-u n‖ ≤ 2 * (C * d n^δ))
    (b : ∀ᶠ n in atTop, ‖u n‖ ≤ B * d n^((-4:ℝ)+δ)) :
    Tendsto (fun n => w n * x n) atTop (𝓝 0) := by
  have t : Tendsto (fun n => (2*C+B) * d n^δ) atTop (𝓝 0) := by
    have a := (Real.continuous_rpow_const p.le).continuousAt.tendsto.comp z
    simpa only [Function.comp_apply, Real.zero_rpow p.ne', mul_zero] using a.const_mul (2*C+B)
  apply squeeze_zero_norm' _ t
  filter_upwards [e,b,z.eventually_le_const zero_lt_one] with n en bn hn
  exact normalized (hd n) hn hc (hw n) en bn

end SectorGap.Micro

#print axioms SectorGap.Micro.normalized
#print axioms SectorGap.Micro.vanish
