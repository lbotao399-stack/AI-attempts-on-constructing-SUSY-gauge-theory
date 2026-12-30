import XuGap.WardResolventUniform
import XuGap.WardResolventMass
import XuGap.WardResolventTrace

/-!
# Physical mass response for the quadratic filter

The first logarithmic shift derivative includes an extensive
unit contribution. The affine subtraction makes every unit
slot have zero response, before centering or integration.
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardResolvent

def response (N : ℕ) (t y : ℝ) := (1+t^2)*y - (N:ℝ)*t^2/4

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (t : ℝ)

def ordinary := pressure A 1 t / factor (Fintype.card I) t

def tangent := ordinary A t * Real.exp (-response (Fintype.card I) t (penalty A 1 t))

theorem tangent_nn : 0 ≤ tangent A t :=
  mul_nonneg (div_nonneg (pressure_nonneg _ _ _) (factor_pos _ _).le) (Real.exp_pos _).le

theorem ordinary_power :
    ordinary A t ^ 4 = ∏ i, (levels A i + rising (mix t) (levels A i)) := by
  have h := pressure_pow A Nat.one_pos t
  simp only [mul_one, band, pow_one] at h
  rw [ordinary,div_pow,h,factor_four]
  simp_rw [shifted_level]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]

theorem response_sum (ht : 0 < t) :
    response (Fintype.card I) t (penalty A 1 t) =
      (∑ i, rising (mix t) (levels A i) /
        (levels A i + rising (mix t) (levels A i))) / 4 := by
  simp_rw [shift_fraction (levels_nonneg A _) ht]
  rw [response,first_count,count,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [fraction,band,mul_one,pow_one]
  ring

theorem tangent_power (ht : 0 < t) :
    tangent A t ^ 8 =
      ∏ i, compensated 1 (levels A i) (rising (mix t) (levels A i)) := by
  have h : (8:ℕ) * (-response (Fintype.card I) t (penalty A 1 t)) =
      ∑ i, -((2:ℝ) * (rising (mix t) (levels A i) /
        (levels A i + rising (mix t) (levels A i)))) := by
    rw [response_sum A t ht, Finset.sum_neg_distrib, ← Finset.mul_sum]
    push_cast
    ring
  rw [tangent, mul_pow,← Real.exp_nat_mul,h, Real.exp_sum,
    show (8:ℕ) = 4*2 by decide,pow_mul,ordinary_power,← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  norm_num [compensated,series]

#print axioms XuGap.WardResolvent.response
#print axioms XuGap.WardResolvent.ordinary
#print axioms XuGap.WardResolvent.tangent
#print axioms XuGap.WardResolvent.tangent_nn
#print axioms XuGap.WardResolvent.ordinary_power
#print axioms XuGap.WardResolvent.response_sum
#print axioms XuGap.WardResolvent.tangent_power

end XuGap.WardResolvent
