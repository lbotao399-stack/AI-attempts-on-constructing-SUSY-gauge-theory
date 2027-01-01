import TargetChargedProduct.Cost
import TargetChargedProduct.TailError

/-! The uniform interval estimates of Tangent control arbitrary joins of plateaus. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {s : Scales} {x B : ℝ} {sites β m : ℕ → ℝ}

theorem drift_limit
    (width : ∀ᶠ i in atTop, Real.log (referenceSize s x i)^4 ≤ sites i)
    (bound : ∀ᶠ i in atTop, ∀ q, ∀ e : i ≤ q, |drift β m ⟨i,q,e⟩| ≤ B * cost s x sites i) :
    Tendsto (drift β m) late (𝓝 0) := by
  have t := ((cost_zero width).const_mul B).comp first_late
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  rw [uniform]
  exact bound.mono fun i hi q e => by rw [Real.norm_eq_abs]; exact hi q e

theorem ceil_side {y n : ℝ} (hn : (⌈y^2⌉₊:ℝ)^2 ≤ n) : y^4 ≤ n := by
  refine le_trans ?_ hn
  rw [show y^4 = (y^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (Nat.le_ceil _) _

theorem cost_vanish (s : Scales) (x : ℝ) (N : ℕ → ℕ)
    (hn : ∀ᶠ i in atTop, ⌈Real.log (referenceSize s x i)^2⌉₊^2 ≤ N i) :
    Tendsto (cost s x (fun i => (N i : ℝ))) atTop (𝓝 0) := by
  apply cost_zero
  filter_upwards [hn] with i h
  exact ceil_side (by exact_mod_cast h)

end
end TargetReconstruction.ShortTest.Charged
