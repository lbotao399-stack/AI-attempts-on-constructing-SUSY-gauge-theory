import FamilyCompact
import FieldSchwinger

/-! # Positive-half families with overlapping time projections

The period can be fixed or tend to infinity. Compact support and
a common distance inside the far plane suffice for the sampling.
-/
namespace Paper.Reflection
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (f : ∀ i, 𝓢(Fin (k i) → Space,ℂ))
    (hf : ∀ i, HasCompactSupport (f i))
    (N : ℕ → ℕ+) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hz : Tendsto a atTop (𝓝 0)) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (hp : ∀ i, ∀ y ∈ tsupport (f i), ∀ j, 0 < y j 3 ∧ y j 3 ≤ R)
    (hv : ∀ᶠ n in atTop, 2*R + δ ≤ ((N n).val:ℝ) * a n)

include ha hz hR hδ hv in
theorem broad_side_grows : Tendsto (fun n => (N n).val) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  have he := (hz.const_mul (r:ℝ))
  rw [mul_zero] at he
  filter_upwards [hv,he.eventually (gt_mem_nhds hδ)] with n hvn he'
  have hr : (r:ℝ) ≤ ((N n).val:ℝ) := by
    apply (mul_le_mul_iff_left₀ (ha n)).mp
    linarith only [hR,hvn,he']
  exact_mod_cast hr

omit [Fintype ι] in
include ha hz hδ hp hv in
theorem broad_window :
    ∀ᶠ n in atTop, ∀ i, positiveWindow (N n) (a n) (f i) := by
  filter_upwards [hv,hz.eventually (gt_mem_nhds (show 0 < δ/3 by linarith))] with n hn hs
  intro i y hy j
  have hp' := hp i y (subset_tsupport _ hy) j
  have he : ((N n).val : ℝ) ≤ 2 * (↑((N n).val/2) : ℝ) + 1 := by
    exact_mod_cast (show (N n).val ≤ 2*((N n).val/2) + 1 by omega)
  exact ⟨hp'.1.le,by linarith only [hp'.2,hs,hn,mul_le_mul_of_nonneg_right he (ha n).le]⟩

include hf ha hz in
theorem broad_weight :
    let g : ∀ i, (Fin (k i) → Space) → ℂ := fun i => f i
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      ∑ x ∈ familySupport g (a n) (N n), ‖familyWeight g (a n) x‖ ≤ A := by
  intro g
  obtain ⟨A,hA,h⟩ := familyWeight_compact g (fun i => (f i).continuous) hf
  refine ⟨A,hA,?_⟩
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with n hu
  exact h (N n) (a n) (ha n) hu.le

end
end Paper.Reflection
