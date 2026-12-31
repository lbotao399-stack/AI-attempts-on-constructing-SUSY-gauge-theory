import ChargeLimit.TransportPath
import ChargeLimit.TransportTail

/-! Inverse product bounds without assuming that any two matrices commute. -/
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

def Prices.ratio (p : Prices) (i s : ℕ) := ∏ j ∈ Ico i s, p.L j

def Prices.amplify (p : Prices) (i s : ℕ) :=
  ∏ j ∈ Ico i s, 4 * Real.sqrt (p.L j)

lemma Prices.amplify_nonneg (p : Prices) (i s : ℕ) :
    0 ≤ p.amplify i s := prod_nonneg fun _ _ => by positivity

lemma Estimates.scale (e : Estimates T p N) (hs : s ≤ N) (i : ℕ) :
    1 ≤ p.ratio i s :=
  one_le_prod fun j hj => (e.step j ((mem_Ico.mp hj).2.trans_le hs)).ratio.base

lemma Estimates.up_bound (e : Estimates T p N) (hi : i ≤ s) (hs : s ≤ N) (x : Read) :
    ‖up (T.M N) i s x‖ ≤ p.amplify i s * ‖x‖ := by
  induction s, hi using Nat.le_induction with
  | base => simp [up_self,Prices.amplify]
  | succ j hj ih =>
    have hjN : j < N := hs
    rw [up_step _ hj,Prices.amplify,prod_Ico_succ_top hj,mul_comm _ (4 * _),mul_assoc]
    apply ((e.matrix hjN).inverse (e.step j hjN).ratio _).trans
    exact mul_le_mul_of_nonneg_left (ih hjN.le) (by positivity)

theorem Estimates.inverse_product (e : Estimates T p N) (hi : i ≤ s) (hs : s ≤ N)
    (x : Read) : ‖up (T.M N) i s x‖ ≤ p.ratio i s ^ ((1/2:ℝ)+1/1000) * ‖x‖ := by
  have h (j : ℕ) (hj : j ∈ Ico i s) := (e.step j ((mem_Ico.mp hj).2.trans_le hs)).ratio
  apply (e.up_bound hi hs x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Prices.ratio,← Real.finsetProd_rpow _ _ (fun j hj => (h j hj).lpos.le)]
  exact prod_le_prod (fun _ _ => by positivity) (fun j hj => (h j hj).inverse_cost)

end ChargeLimit.Transport
