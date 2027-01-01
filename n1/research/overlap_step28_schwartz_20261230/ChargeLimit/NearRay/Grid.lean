import ChargeLimit.NearRay.Step

/-! The samples lie within 1/(D+1) of the actual amplitudes. The extrapolation constant grows only linearly in D per degree. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open DiskJet (Region coefficient)
variable {n m k j D : ℕ} {A B M d : ℝ} {x : ℂ} {f : ℂ → ℂ}

lemma reach (hd : 0 < D) : (1+1/(D:ℝ))^D ≤ 3 := by
  have ht := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/(D:ℝ))) D
  rw [← Real.exp_nat_mul,mul_one_div,div_self (by positivity)] at ht
  rw [add_comm]
  exact ht.trans Real.exp_one_lt_three.le

lemma across (hd : 0 < D) (hz : (fwdDiff 1)^[n] f = 0) (ha : 0 ≤ A)
    (h : ∀ j : ℕ, j < n → ‖f (x + ↑(D*n) + j)‖ ≤ A) :
    ‖f x‖ ≤ (12*(D:ℝ))^n * A := by
  have hs : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  refine (backward hs hz ha h).trans (mul_le_mul_of_nonneg_right ?_ ha)
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (reach hd)
    (by positivity : 0 ≤ 4*(D:ℝ))).trans_eq (by ring)) _

def turn (D n j : ℕ) : ℝ := ((D:ℝ)*n + j) / ((D+1:ℝ)*n)

lemma bounds (hd : 0 < D) (hj : j < n) :
    1-1/((D:ℝ)+1) ≤ turn D n j ∧ turn D n j ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl : (j:ℝ) < n := by exact_mod_cast hj
  have h := (by positivity : 0 < ((D:ℝ)+1)*n)
  rw [turn,le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · rw [← mul_assoc,sub_mul,one_div_mul_cancel (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  linarith only [hl]

end ChargeLimit.NearRay
