import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! The inverse mass is allowed to grow faster than every polynomial
and still be paid any fixed number of times. -/

open Filter Topology

theorem width_margin {u v K : ℕ} (hv : 32*(K+1) ≤ v) (hu : (v-1)^2 ≤ u) :
    K*v + v ≤ u/8 := by
  have hbig : 2 ≤ v := by omega
  have ha : v ≤ 2 * (v - 1) := by omega
  have hb : v^2 ≤ (2 * (v-1))^2 := Nat.pow_le_pow_left ha 2
  have hc : 32*(K+1)*v ≤ v*v := Nat.mul_le_mul_right _ hv
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 8)]
  nlinarith

theorem spend_floor {L : ℝ} (hL : 1 < L) (u v K : ℕ)
    (hv : 32*(K+1) ≤ v) (hu : (v-1)^2 ≤ u) :
    (L^v)^K / L^(u/8) ≤ 1 / L^v := by
  have h : 0 < L := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add,
    Nat.mul_comm v K]
  exact pow_le_pow_right₀ hL.le (width_margin hv hu)

theorem absorb_polynomial {L : ℝ} (hL : 1 < L) (u v : ℕ → ℕ)
    (hv : Tendsto v atTop atTop) (hu : ∀ᶠ n in atTop, (v n - 1)^2 ≤ u n)
    (D : ℕ) (hD : ∀ᶠ n in atTop, n ≤ (v n)^D) (P K : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^P * ((L^(v n))^K / L^(u n/8))) atTop (𝓝 0) := by
  have h : 0 < L := by linarith
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
    ((tendsto_pow_const_div_const_pow_of_one_lt (D*P) hL).comp hv)
  filter_upwards [hD, hu, hv.eventually (eventually_ge_atTop (32*(K+1)))] with n hn hmin hlarge
  change (n : ℝ)^P * ((L^(v n))^K / L^(u n/8)) ≤
    (v n : ℝ)^(D*P) / L^(v n)
  rw [pow_mul, div_eq_mul_one_div (((v n : ℝ)^D)^P)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) P)
    (spend_floor hL _ _ _ hlarge hmin) (by positivity) (by positivity)

theorem normalized_decay {L : ℝ} (hL : 1 < L) (v : ℕ → ℕ)
    (hv : Tendsto v atTop atTop) (D : ℕ) (hD : ∀ᶠ n in atTop, n ≤ (v n)^D) (P : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^P / L^(v n)) atTop (𝓝 0) := by
  have h : 0 < L := by linarith
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_
    ((tendsto_pow_const_div_const_pow_of_one_lt (D*P) hL).comp hv)
  filter_upwards [hD] with n hn
  change _ ≤ (v n : ℝ)^(D*P) / L^(v n)
  rw [pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hn) P) (by positivity)

#print axioms Overlap.SeaMass.width_margin
#print axioms Overlap.SeaMass.spend_floor
#print axioms Overlap.SeaMass.absorb_polynomial
#print axioms Overlap.SeaMass.normalized_decay

end Overlap.SeaMass
