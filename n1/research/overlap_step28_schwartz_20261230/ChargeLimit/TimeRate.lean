import ChargeLimit.TimeScale

/-! Quantitative version. The constants need not be uniform
in the number of time derivatives. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R : ℝ} {A : ℝ → ℝ → ℝ} {H : ℝ → ℝ}

variable {J : ℝ}

def exponent (n N : ℕ) : ℝ := (↑(2*n-3*N : ℕ) : ℝ) / ↑(n+N : ℕ)

lemma exponent_eq (ho : 3*N < 2*n) :
    exponent n N = 2 - 5*(N:ℝ)/(n+N) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold exponent
  rw [Nat.cast_sub ho.le]
  push_cast
  field_simp
  ring

namespace Balance
variable (a : Balance n N A H L M)
include a

theorem estimate (hj : ∀ h ∈ Ioc (0:ℝ) 1, |Δ n h H 0| ≤ J*h^n)
    (hs : 1 ≤ s) (ht : (s^5)⁻¹ ≤ t) :
    A (s^(n+N)) t ≤ H 0 + (J + (L + (2^n-1)*M)) / s^(2*n-3*N) := by
  have hh := step_mem hs
  have h₀ : 0 ≤ J := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hj _ hh)) (pow_pos hh.1 _)
  have hb : J*((s^5)⁻¹)^n ≤ J / s^(2*n-3*N) := by
    rw [← scaled_far hs a.order]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₀
      (one_le_pow₀ (one_le_pow₀ hs))) (pow_nonneg hh.1.le _)
  have he := (abs_le.mp ((hj _ hh).trans hb)).1
  have hx := a.scaled hs ht
  rw [predict] at hx
  rw [add_div]
  linarith only [he,hx]

theorem rate (hj : ∀ h ∈ Ioc (0:ℝ) 1, |Δ n h H 0| ≤ J*h^n)
    (hR : 1 ≤ R) (ht : 1 ≤ t) :
    0 ≤ A R t ∧ A R t ≤ H 0 + (J + (L + (2^n-1)*M)) / R^(exponent n N) := by
  let s := R^((↑(n+N : ℕ) : ℝ)⁻¹)
  have hs : 1 ≤ s := Real.one_le_rpow hR (by positivity)
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  have hn : n+N ≠ 0 := by have := a.order_pos; omega
  have hu : s^(n+N) = R := Real.rpow_inv_natCast_pow h₀ hn
  have hv : R^(exponent n N) = s^(2*n-3*N) := by
    rw [exponent,div_eq_mul_inv,mul_comm,Real.rpow_mul_natCast h₀]
  refine ⟨(a.positive R hR).nonneg (zero_lt_one.trans_le ht),?_⟩
  have he := a.estimate hj hs ((step_mem hs).2.trans ht)
  rwa [hu,← hv] at he

end Balance
end ChargeLimit.VacuumSign
