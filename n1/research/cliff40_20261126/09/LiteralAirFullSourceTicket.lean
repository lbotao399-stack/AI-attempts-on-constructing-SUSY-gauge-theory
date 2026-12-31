import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LiteralAirFullSourceTicket
open scoped BigOperators

theorem intact_ticket_cut {R : Type*} [CommRing R] (t chi M : R)
    (h : t ≠ 0 → chi=1) :
    t*(1+chi*M)=t*(1+M) := by
  by_cases ht : t=0
  · simp [ht]
  · rw [h ht, one_mul]

theorem marked_ticket_cut {R : Type*} [CommRing R] (t chi M : R)
    (h : t ≠ 0 → chi=1) :
    t*(chi*M)=t*M := by
  by_cases ht : t=0
  · simp [ht]
  · rw [h ht, one_mul]

theorem pf_once (f f0 Z : ℝ) (hf : f≠0) :
    f*(f0/f*Z)=f0*Z := by
  rw [div_eq_mul_inv]
  calc
    _ = f0*Z*(f*f⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hf,mul_one]

theorem marked_exponent_product {R : Type*} [CommRing R] (a b : R)
    (h : a*b=0) : (1+a)*(1+b)=1+a+b := by
  rw [show (1+a)*(1+b)=1+a+b+a*b by ring,h,add_zero]

theorem rooted_sum_finite {X : Type*} (s : Finset X) (v : X→ℝ) (M : ℝ)
    (h : ∀ i ∈ s, v i≤M) :
    ∑ i ∈ s, v i≤s.card*M := by
  calc
    _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

theorem raw_shift_reserve (a d k len : ℝ)
    (ha : 0≤a) (h : d≤k/4) (hl : 0≤len) :
    a * Real.exp (d*len) ≤ a * Real.exp (k*len/4) := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha
  have h' := mul_le_mul_of_nonneg_right h hl
  linarith

#print axioms intact_ticket_cut
#print axioms marked_ticket_cut
#print axioms pf_once
#print axioms marked_exponent_product
#print axioms rooted_sum_finite
#print axioms raw_shift_reserve
end LiteralAirFullSourceTicket
