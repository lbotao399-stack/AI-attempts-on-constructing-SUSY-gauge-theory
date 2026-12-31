import ChargeLimit.TransportAmplify

/-! The entire product of pre-ratio costs controls the endpoint prices and every subproduct. -/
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

def Prices.overhead (p : Prices) (s N : ℕ) := ∏ j ∈ Ico s N, p.cost j

lemma Estimates.one (e : Estimates T p N) (hs : s < N) : 1 ≤ p.cost s :=
  (e.step s hs).ratio.one

lemma Estimates.overhead_one (e : Estimates T p N) (s : ℕ) :
    1 ≤ p.overhead s N := one_le_prod fun _ hj => e.one (mem_Ico.mp hj).2

lemma Estimates.overhead_le (e : Estimates T p N) (s : ℕ) :
    p.overhead s N ≤ p.overhead 0 N :=
  prod_le_prod_of_subset_of_one_le
    (fun _ h => mem_Ico.mpr ⟨Nat.zero_le _,(mem_Ico.mp h).2⟩)
    (fun _ h => zero_le_one.trans (e.one (mem_Ico.mp h).2))
    (fun _ h _ => e.one (mem_Ico.mp h).2)

lemma Estimates.includes (e : Estimates T p N) (hs : s < N) : p.cost s ≤ p.overhead 0 N := by
  have he := (e.overhead_le s)
  rw [Prices.overhead,prod_eq_prod_Ico_succ_bot hs] at he
  exact (le_mul_of_one_le_right (zero_le_one.trans (e.one hs))
    (e.overhead_one (s+1))).trans he

lemma Estimates.cap (e : Estimates T p N) (hs : s < N) : p.B s ≤ p.cost s :=
  cost_raw ((e.step s hs).one (e.frame s hs.le))

lemma Estimates.endpoint (e : Estimates T p (N+1)) (hs : s ≤ N+1) :
    p.A s ≤ p.overhead 0 (N+1) := by
  rcases hs.eq_or_lt with rfl|ht
  · have hn := Nat.lt_succ_self N
    exact (e.step N hn).child.trans ((e.cap hn).trans (e.includes hn))
  exact (e.step s ht).parent.trans ((e.cap ht).trans (e.includes ht))

end ChargeLimit.Transport
