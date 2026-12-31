import ChargeLimit.SeparatedSign

/-! Passing from measured band readings to the outward flux.
A fixed positive lower bound on the normalization suffices for
the sign. No limit or upper bound on it is used there. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}
variable {α E : ℕ → ℝ}

def flux (g₄ : Current) (P : ℝ → ℝ) := -response (read fixed g₄) P 1 2

structure Calibration (α E : ℕ → ℝ) (g₄ : Current) (P : ℝ → ℝ) : Prop where
  lower : ∃ k : ℝ, 0 < k ∧ ∀ᶠ i in atTop, k ≤ α i
  bands : ∀ a b : ℝ, 0 < a → a < b → Tendsto (fun i => -(2*α i*E i)) atTop
    (𝓝 (response (read fixed g₄) P a b))

namespace Calibration
variable (h : Calibration α E g₄ P)
include h

theorem limit : Tendsto (fun i => 2*α i*E i) atTop (𝓝 (flux g₄ P)) := by
  simpa only [flux,neg_neg] using (h.bands 1 2 zero_lt_one one_lt_two).neg

theorem weak (ha : 0 < a) (hab : a < b) :
    response (read fixed g₄) P a b = -flux g₄ P :=
  tendsto_nhds_unique (h.bands a b ha hab) h.limit.neg

theorem sign (hp : 0 ≤ flux g₄ P) (he : Tendsto E atTop (𝓝 e)) : 0 ≤ e := by
  by_contra! hn
  obtain ⟨k,hk,ha⟩ := h.lower
  have hu : flux g₄ P ≤ 2*k*e := by
    refine le_of_tendsto_of_tendsto h.limit (he.const_mul (2*k)) ?_
    filter_upwards [ha,he.eventually (gt_mem_nhds hn)] with i hi hx
    exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hi (by norm_num)) hx.le
  exact (mul_neg_of_pos_of_neg (by positivity : 0 < 2*k) hn).not_ge (hp.trans hu)

theorem zero (hp : 0 ≤ flux g₄ P) (he : Tendsto E atTop (𝓝 0))
    (hu : ∃ K : ℝ, ∀ᶠ i in atTop, α i ≤ K) : flux g₄ P = 0 := by
  obtain ⟨k,hk,ha⟩ := h.lower
  obtain ⟨K,hK⟩ := hu
  have ht := he.abs.const_mul (2*K)
  rw [abs_zero,mul_zero] at ht
  refine le_antisymm (le_of_tendsto_of_tendsto h.limit ht ?_) hp
  filter_upwards [ha,hK] with i hi hj
  have hv := hk.trans_le hi
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 2*α i)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (abs_nonneg _))

end Calibration
end ChargeLimit.VacuumSign
