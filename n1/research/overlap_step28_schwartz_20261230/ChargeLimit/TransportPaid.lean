import ChargeLimit.TransportPower

/-! A deterministic price for normalization. Three factors cover both endpoints and the tail. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

open Finset

lemma price_step {m : ℕ} (hc : 1 ≤ C) (hl : 0 < L) (hm : m ≠ 0)
    (he : (4*C)^m ≤ L) :
    4 * Real.sqrt L * C^3 ≤ L ^ ((1/2:ℝ)+3/m) := by
  have cp : 0 < C := by linarith
  have hr := root_bound (by positivity) hm he
  have hc' := pow_le_pow_left₀ (by positivity) hr 3
  have ht : L ^ (3/(m:ℝ)) = (L ^ (m:ℝ)⁻¹)^3 := by
    rw [← Real.rpow_mul_natCast hl.le]
    congr 1
    push_cast
    ring
  rw [Real.rpow_add hl,← Real.sqrt_eq_rpow,ht]
  have hu : 4 * C^3 ≤ (4*C)^3 := by nlinarith [pow_nonneg cp.le 3]
  rw [mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.trans hc') (Real.sqrt_nonneg _)

def Prices.Paid (p : Prices) (N : ℕ) (δ K : ℝ) : Prop :=
  p.amplify 0 N * p.overhead 0 N ^ 3 ≤ K * p.ratio 0 N ^ ((1/2:ℝ)+δ)

theorem Estimates.paid (e : Estimates T p N) : p.Paid N (3/1000) 1 := by
  have hr (j : ℕ) (hj : j ∈ Ico 0 N) := (e.step j (mem_Ico.mp hj).2).ratio
  rw [Prices.Paid,Prices.amplify,Prices.overhead,Prices.ratio,
    one_mul,← prod_pow,← prod_mul_distrib,← Real.finsetProd_rpow _ _
      (fun j hj => (hr j hj).lpos.le)]
  refine prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
  · have := (hr j hj).cpos
    positivity
  simpa only [Nat.cast_ofNat] using
    price_step (hr j hj).one (hr j hj).lpos (by decide) (hr j hj).large

end ChargeLimit.Transport
