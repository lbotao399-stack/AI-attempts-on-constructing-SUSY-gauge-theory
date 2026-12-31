import ChargeLimit.TransportOverhead

/-! Separate the explicit power of the scale ratio from each cost. This allows a variable schedule. -/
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

lemma decay_eq (C : ℝ) (hl : 0 < L) :
    decay C L = C * L ^ (-(3/2:ℝ)) := by
  rw [decay,Real.rpow_neg hl.le,show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hl,Real.rpow_one,← Real.sqrt_eq_rpow,div_eq_mul_inv]

lemma Estimates.tail_eq (e : Estimates T p N) (s : ℕ) :
    p.tail s N = p.overhead s N * p.ratio s N ^ (-(3/2:ℝ)) := by
  have hl (j : ℕ) (hj : j ∈ Ico s N) := (e.step j (mem_Ico.mp hj).2).ratio.lpos
  rw [Prices.tail,Prices.overhead,Prices.ratio,← Real.finsetProd_rpow _ _
    (fun j hj => (hl j hj).le),← prod_mul_distrib]
  exact prod_congr rfl fun j hj => decay_eq _ (hl j hj)

lemma Prices.ratio_split (p : Prices) (hs : s ≤ N) :
    p.ratio 0 N = p.ratio 0 s * p.ratio s N :=
  (prod_Ico_consecutive p.L (Nat.zero_le s) hs).symm

lemma Estimates.tail_le (e : Estimates T p N) (s : ℕ) :
    p.tail s N ≤ p.overhead 0 N * p.ratio s N ^ (-(3/2:ℝ)) := by
  rw [e.tail_eq]
  exact mul_le_mul_of_nonneg_right (e.overhead_le s)
    (Real.rpow_nonneg (zero_le_one.trans (e.scale le_rfl s)) _)

lemma Estimates.ratio_pos (e : Estimates T p N) (hs : s ≤ N) (i : ℕ) :
    0 < p.ratio i s := zero_lt_one.trans_le (e.scale hs i)

end ChargeLimit.Transport
