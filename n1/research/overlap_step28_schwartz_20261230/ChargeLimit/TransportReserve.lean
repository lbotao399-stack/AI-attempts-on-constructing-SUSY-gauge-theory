import ChargeLimit.TransportBudget

/-! After finitely many initial edges an arbitrary positive power absorbs every price. The initial reserve depends only on a fixed budget. -/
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
variable {δ : ℝ} {b : Budget} {k : ℕ}

lemma Budget.Covers.step (h : b.Covers p N) (e : Estimates T p N)
    (hδ : 0 < δ) (hk : ∀ j ≥ k, (3:ℝ) / b.m j ≤ δ)
    (j : ℕ) (hj : j < N) :
    4 * Real.sqrt (p.L j) * p.cost j ^ 3 ≤
      b.tax k j * p.L j ^ ((1/2:ℝ)+δ) := by
  have hr := (e.step j hj).ratio
  obtain ⟨hc,hm⟩ := h j hj
  rw [Budget.tax]
  split
  next _ =>
    have hc' := pow_le_pow_left₀ hr.cpos.le (hc.trans (le_max_right 1 _)) 3
    have ht := Real.rpow_le_rpow_of_exponent_le hr.base
      (by linarith : (1/2:ℝ) ≤ 1/2+δ)
    rw [← Real.sqrt_eq_rpow] at ht
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc' (by norm_num)) ht
      (Real.sqrt_nonneg _) (by have := hr.cpos; positivity)
  next h₀ =>
    rw [one_mul]
    exact (price_step hr.one hr.lpos (b.positive j) hm).trans
      (Real.rpow_le_rpow_of_exponent_le hr.base (by linarith [hk j (le_of_not_gt h₀)]))

theorem Budget.Covers.paid (h : b.Covers p N) (e : Estimates T p N)
    (hδ : 0 < δ) (hk : ∀ j ≥ k, (3:ℝ) / b.m j ≤ δ) :
    p.Paid N δ (b.reserve k) := by
  have hl := e.ratio_pos le_rfl 0
  rw [Prices.Paid,Prices.amplify,Prices.overhead,← prod_pow,← prod_mul_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right (b.reserve_le k N)
    (Real.rpow_nonneg hl.le ((1/2:ℝ)+δ)))
  rw [Prices.ratio,← Real.finsetProd_rpow _ _
    (fun j hj => (e.step j (mem_Ico.mp hj).2).ratio.lpos.le),← prod_mul_distrib]
  refine prod_le_prod ?_ (fun j hj => h.step e hδ hk j (mem_Ico.mp hj).2)
  intro j hj
  have := (e.step j (mem_Ico.mp hj).2).ratio.cpos
  positivity

end ChargeLimit.Transport
