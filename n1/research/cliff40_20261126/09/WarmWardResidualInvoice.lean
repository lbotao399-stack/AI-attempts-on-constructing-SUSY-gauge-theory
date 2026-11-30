import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace WarmWardResidualInvoice
open scoped BigOperators

/-- Replace the guarded factors on the exact whole ticket, not on each
signed summand of a subsequently expanded ticket. -/
theorem whole_ticket_guard {A ι : Type*} [CommRing A] [DecidableEq ι]
    (ticket : A) (s : Finset ι) (a guard : ι → A)
    (h : ticket ≠ 0 → ∀ i ∈ s, guard i = 1) :
    ticket * (∏ i ∈ s, (1 + guard i*a i)) = ticket * (∏ i ∈ s, (1+a i)) := by
  by_cases ht : ticket = 0
  · simp [ht]
  · congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [h ht i hi,one_mul]

/-- Square-zero tag implies every higher selected power vanishes. -/
theorem squarezero_power {A : Type*} [Ring A] (a : A) (h : a*a=0) :
    ∀ k : ℕ, a^(k+2)=0 := by
  intro k
  induction k with
  | zero => simpa [pow_two] using h
  | succ k ih => rw [show k+1+2=k+2+1 by omega,pow_succ,ih,zero_mul]

/-- Actual Air read cardinality, independent of spatial footprint. -/
theorem held_union_card {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (old : Finset ι) (s : Finset κ) (reads : κ → Finset ι) (N : ℕ)
    (h : ∀ i ∈ s, (reads i).card ≤ N) :
    (old ∪ s.biUnion reads).card ≤ old.card + N*s.card := by
  calc
    _ ≤ old.card + (s.biUnion reads).card := Finset.card_union_le _ _
    _ ≤ old.card + ∑ i ∈ s, (reads i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ old.card + ∑ _i ∈ s, N := Nat.add_le_add_left (Finset.sum_le_sum h) _
    _ = _ := by simp [Nat.mul_comm]

/-- Factor the one projected-coordinate fee across new labels, keeping the
old event only once. -/
theorem coordinate_fee (C : ℝ) (hC : 0≤C) (t old N n : ℕ)
    (h : t ≤ old+N*n) :
    Real.exp (C*t) ≤ Real.exp (C*old)*(Real.exp (C*N))^n := by
  have h' : (t:ℝ) ≤ old+N*n := by exact_mod_cast h
  calc
    _ ≤ Real.exp (C*(old+N*n)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' hC)
    _ = _ := by rw [show C*((old:ℝ)+N*n)=C*old+n*(C*N) by ring,Real.exp_add,Real.exp_nat_mul]

/-- Fee plus amplitudes, not independent repeated suppression of same alarm. -/
theorem shared_event_payment (A P F C : ℝ) (a : ℕ → ℝ)
    (old N t n : ℕ) (hA : 0≤A) (hP : 0≤P) (hF : 0≤F) (hC : 0≤C)
    (ha : ∀ i ∈ Finset.range n, 0≤a i) (ht : t≤old+N*n) :
    A*P*F*(∏ i ∈ Finset.range n,a i)*Real.exp (C*t) ≤
      A*P*F*Real.exp (C*old)*(∏ i ∈ Finset.range n,a i*Real.exp (C*N)) := by
  have hp : 0 ≤ ∏ i ∈ Finset.range n,a i := Finset.prod_nonneg ha
  calc
    _ ≤ A*P*F*(∏ i ∈ Finset.range n,a i)*(Real.exp (C*old)*(Real.exp (C*N))^n) :=
      mul_le_mul_of_nonneg_left (coordinate_fee C hC t old N n ht)
        (mul_nonneg (mul_nonneg (mul_nonneg hA hP) hF) hp)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp; ring

/-- Root incidence: fixed per-fine-site tag count times fixed geometric
roster, before amplitudes and covariance margin. -/
theorem root_count_price {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (bound : ℝ) (n : ℕ)
    (hb : 0≤bound) (ha : ∀ i ∈ s, a i≤bound) (hn : s.card≤n) :
    (∑ i ∈ s,a i)≤n*bound := by
  calc
    _ ≤ ∑ _i ∈ s,bound := Finset.sum_le_sum ha
    _ = s.card*bound := by simp
    _ ≤ n*bound := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb

#print axioms whole_ticket_guard
#print axioms squarezero_power
#print axioms held_union_card
#print axioms coordinate_fee
#print axioms shared_event_payment
#print axioms root_count_price
end WarmWardResidualInvoice
