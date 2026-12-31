import ChargeLimit.TransportAmplify
import ChargeLimit.TransportCancel

/-! Pointwise bound on each inverse summand and its residual tail. -/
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

def Prices.loss (p : Prices) (i s : ℕ) :=
  ∏ j ∈ Ico i s, leak (p.cost j) (p.L j)

lemma Estimates.loss_eq (e : Estimates T p N) (hi : i ≤ s) (hs : s ≤ N) :
    p.amplify i s * p.tail i N = p.loss i s * p.tail s N := by
  simp only [Prices.amplify,Prices.tail,Prices.loss]
  rw [← prod_Ico_consecutive _ hi hs,← mul_assoc,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun j hj =>
    (e.step j ((mem_Ico.mp hj).2.trans_le hs)).ratio.recover

theorem Estimates.charge_bound (e : Estimates T p N) (hi : i < s) (hs : s ≤ N) (x : E N) :
    ‖T.charge N s i x‖ ≤ p.loss i s * (p.tail s N * ‖T.Q N N x‖) := by
  have hz := (le_add_of_nonneg_left (norm_nonneg (T.Q N i x))).trans
    (e.high_leak (hi.trans_le hs) x)
  apply (e.up_bound hi.le hs (T.z N i x)).trans
  apply (mul_le_mul_of_nonneg_left hz (p.amplify_nonneg i s)).trans
  rw [← mul_assoc,e.loss_eq hi.le hs,mul_assoc]

lemma Prices.loss_last (p : Prices) (h : i ≤ s) :
    p.loss i (s+1) = p.loss i s * leak (p.cost s) (p.L s) :=
  prod_Ico_succ_top h _

lemma Prices.loss_first (p : Prices) (h : i < s) :
    p.loss i s = leak (p.cost i) (p.L i) * p.loss (i+1) s :=
  prod_eq_prod_Ico_succ_bot h _

end ChargeLimit.Transport
