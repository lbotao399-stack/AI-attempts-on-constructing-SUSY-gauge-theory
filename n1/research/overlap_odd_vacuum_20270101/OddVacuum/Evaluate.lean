import OddVacuum.Radius
import OddVacuum.Axis

/-! A finite estimate with a cost independent of the degree. The even coefficients vanish on the negative quarter-character stratum. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexOrder
open Polynomial SeaDisk
namespace OddVacuum

variable {P : ℂ[X]} {r : ℕ}

theorem eval_real (P : ℂ[X]) (m : ℝ) :
    (P.eval (m:ℂ)).re = ∑ i ∈ Finset.range (P.natDegree+1), entries P i * m^i := by
  rw [eval_eq_sum_range,Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,entries]

theorem local_price (s : Stride (entries P)) (p : Bright P)
    (z : ∀ i, entries P (2*i) = 0)
    (u : 0 < entries P (2*r+1))
    (h : entries P (2*r+1) ≤ 2 * entries P (2*r+1+2)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ (P.eval (m:ℂ)).re ≤
      2^(r+1) * entries P (2*r+1) * m^(2*r+1) := by
  obtain ⟨m,b,q,t⟩ := at_radius _ s (entries_nn p) z u h
  refine ⟨m,b,q,?_⟩
  rw [eval_real,mul_assoc]
  exact t _

end OddVacuum

#print axioms OddVacuum.eval_real
#print axioms OddVacuum.local_price
