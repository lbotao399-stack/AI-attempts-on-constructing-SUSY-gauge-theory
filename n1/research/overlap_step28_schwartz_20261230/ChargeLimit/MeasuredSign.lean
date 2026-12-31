import ChargeLimit.FluxCalibration

/-! All measured quantities are indexed by the same boxes.
Their small errors are required only at each fixed smooth test. -/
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

structure Measurements where
  coeff : ℝ
  band : ℝ → ℝ → ℝ
  gram : ℝ → (ℝ → ℝ) → ℝ
  error : ℝ → (ℝ → ℝ) → ℝ

structure Measured (Y : ℕ → Measurements) (E : ℕ → ℝ) (g₄ : Current)
    (P : ℝ → ℝ) (n : ℕ) (C D : ℝ) : Prop where
  order : 5 ≤ n
  inversion : Inversion g₄
  near : Growth g₄ C
  far : Regular n g₄ D
  side : Continuous P
  positive : ∃ k : ℝ, 0 < k ∧ ∀ᶠ i in atTop, k ≤ (Y i).coeff
  band : ∀ a b : ℝ, 0 < a → a < b → Tendsto (fun i => (Y i).band a b) atTop
    (𝓝 (response (read fixed g₄) P a b))
  ward : ∀ a b : ℝ, 0 < a → a < b → Tendsto
    (fun i => (Y i).band a b + 2*(Y i).coeff*E i) atTop (𝓝 0)
  gram : ∀ R, 1 ≤ R → ∀ k, TimeTest k → Tendsto (fun i => (Y i).gram R k) atTop
    (𝓝 (cross (reflectedPair (normalized fixed) g₄ R) k k))
  error : ∀ R, 1 ≤ R → ∀ k, TimeTest k →
    Tendsto (fun i => (Y i).error R k) atTop (𝓝 0)
  lower : ∀ R, 1 ≤ R → ∀ k, TimeTest k →
    ∀ᶠ i in atTop, -(Y i).error R k ≤ (Y i).gram R k

namespace Measured
variable {Y : ℕ → Measurements} (h : Measured Y E g₄ P n C D)
include h

theorem calibration : Calibration (fun i => (Y i).coeff) E g₄ P := by
  refine ⟨h.positive,fun a b ha hab => ?_⟩
  have he := (h.band a b ha hab).sub (h.ward a b ha hab)
  simpa only [sub_zero,sub_add_cancel_left] using he

theorem separated : Separated n fixed g₄ P (flux g₄ P) C D :=
  ⟨h.order,fixed_local,fixed_even,h.inversion,h.near,h.far,h.side,
    fun _ _ ha hab => h.calibration.weak ha hab⟩

theorem reflected : Reflection (normalized fixed) g₄ :=
  reflection_limit (fun i => (Y i).gram) (fun i => (Y i).error) h.error h.gram h.lower

theorem nonnegative : 0 ≤ flux g₄ P := h.separated.sign h.reflected fixed_shape

theorem sign (he : Tendsto E atTop (𝓝 e)) : 0 ≤ e :=
  h.calibration.sign h.nonnegative he

theorem zero (he : Tendsto E atTop (𝓝 0)) (hu : ∃ K : ℝ, ∀ᶠ i in atTop, (Y i).coeff ≤ K) :
    flux g₄ P = 0 := h.calibration.zero h.nonnegative he hu

theorem decay (he : Tendsto E atTop (𝓝 0)) (hu : ∃ K : ℝ, ∀ᶠ i in atTop, (Y i).coeff ≤ K)
    (hj : Jet (n-1) P (Icc 0 n) J) :
    ∃ K : ℝ, ∀ R, 1 ≤ R → ∀ t, 1 ≤ t →
      0 ≤ panel (corr (normalized fixed)) g₄ R t ∧
        panel (corr (normalized fixed)) g₄ R t ≤ K / R^(exponent n 3) := by
  simpa only [h.zero he hu,zero_div,zero_add] using h.separated.rate h.reflected fixed_shape hj

end Measured
end ChargeLimit.VacuumSign
