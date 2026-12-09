import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! R101: fractional inverse-moment budget with actual physical regulatory
floor. These statements certify the scalar estimates and finite spectral
majorization, not the actual Wilson spectral measure hypotheses or limit. -/
namespace D06InverseMoment

theorem crossover (L B d p : ℝ) (hL : 0 < L) (hB : 0 < B) (hd : 0 < d) :
    B * ((L/B)^(1/d))^(d-p) = L * ((L/B)^(1/d))^(-p) ∧
    L * ((L/B)^(1/d))^(-p) = B^(p/d)*L^(1-p/d) := by
  have hX : 0 < (L/B)^(1/d) := Real.rpow_pos_of_pos (div_pos hL hB) _
  have hxpow : ((L/B)^(1/d))^d=L/B := by
    rw [← Real.rpow_mul (div_nonneg hL.le hB.le)]
    have hd' : 1/d*d=1 := by field_simp
    rw [hd',Real.rpow_one]
  constructor
  · rw [show d-p=d+(-p) by ring,Real.rpow_add hX,hxpow]
    field_simp
  · rw [← Real.rpow_mul (div_nonneg hL.le hB.le)]
    rw [show 1/d*(-p)=-(p/d) by ring,Real.div_rpow hL.le hB.le]
    rw [Real.rpow_neg hL.le,Real.rpow_neg hB.le,Real.rpow_sub hL]
    rw [Real.rpow_one]
    have hLr : L^(p/d) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    have hBr : B^(p/d) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    field_simp

/-- Physical mesh floor: N^-1≤Ca and all shell endpoints x≥a. -/
theorem meshControl (x a m C d : ℝ) (ha : 0 ≤ a) (hax : a ≤ x)
    (hm : 0 ≤ m) (hmC : m ≤ C*a) (hC : 0 ≤ C) (hd : 0 ≤ d) :
    (x+m)^d ≤ (1+C)^d*x^d := by
  have H : x+m ≤ (1+C)*x := by nlinarith only [hmC,mul_nonneg hC (sub_nonneg.mpr hax)]
  have hX := ha.trans hax
  rw [← Real.mul_rpow (by linarith) hX]
  exact Real.rpow_le_rpow (add_nonneg hX hm) H hd

/-- No division by the actual gap h is needed, so h=0 is included. -/
theorem regularizedMajorant {a h q p : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (hq : 0 < q) (hfloor : q ≤ h+a) (hp : 0 ≤ p) :
    (h+a)^(-p) ≤ q^(-p) ∧ (h+a)^(-p) ≤ a^(-p) := by
  exact ⟨Real.rpow_le_rpow_of_nonpos hq hfloor (neg_nonpos.mpr hp),
    Real.rpow_le_rpow_of_nonpos ha (by linarith) (neg_nonpos.mpr hp)⟩

/-- Finite positive mass on an arbitrary low-energy interval, with bounded
signed observable; q=a for the lowest bin, q=x_* for the upper low bin. -/
theorem finiteBin {I : Type*} (T : Finset I) (m h w : I→ℝ)
    (F a q p C : ℝ) (ha : 0 < a) (hq : 0 < q) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hm : ∀ i∈T, 0 ≤ m i) (hh : ∀ i∈T, 0 ≤ h i)
    (hfloor : ∀ i∈T, q ≤ h i+a)
    (hw : ∀ i∈T, |w i| ≤ C) (hF : (∑ i∈T, m i) ≤ F) :
    |∑ i∈T, m i*w i*(h i+a)^(-p)| ≤ C*q^(-p)*F := by
  have hfactor : 0 ≤ C*q^(-p) := mul_nonneg hC (Real.rpow_nonneg hq.le _)
  calc
    _ ≤ ∑ i∈T, |m i*w i*(h i+a)^(-p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈T, C*q^(-p)*m i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_mul,abs_of_nonneg (hm i hi),
        abs_of_nonneg (Real.rpow_nonneg (add_nonneg (hh i hi) ha.le) _)]
      have hbound := (regularizedMajorant ha (hh i hi) hq (hfloor i hi) hp).1
      have htemp := mul_le_mul (hw i hi) hbound (Real.rpow_nonneg (add_nonneg (hh i hi) ha.le) _) hC
      calc
        _ = m i*(|w i| *(h i+a)^(-p)) := by ring
        _ ≤ m i*(C*q^(-p)) := mul_le_mul_of_nonneg_left htemp (hm i hi)
        _ = _ := by ring
    _ = C*q^(-p)*(∑ i∈T, m i) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hF hfactor

theorem dyadicShell (x d p B : ℝ) (hx : 0 < x) :
    B * x^d * (x/2)^(-p) = B * (2:ℝ)^p * x^(d-p) := by
  rw [Real.div_rpow hx.le (by norm_num : (0:ℝ) ≤ 2)]
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  rw [div_inv_eq_mul]
  rw [show d-p=d+(-p) by ring,Real.rpow_add hx]
  ring

/-- Algebra of the second crossover term in beta, with a fixed polylog factor
ignored here. This exact sign is the sufficient range, not a sharp endpoint. -/
theorem exponentThreshold (d p : ℚ) (hd : 0 < d) :
    -(11/10:ℚ)*(1-p/d)+p/(3*d)<0 ↔ p<33*d/43 := by
  have H : (-(11/10:ℚ)*(1-p/d)+p/(3*d))*d = -(11/10:ℚ)*d+(43/30:ℚ)*p := by
    field_simp
    ring
  rw [← mul_lt_mul_iff_of_pos_right hd,zero_mul,H]
  constructor <;> intro h <;> linarith

theorem strictOrders :
    (33/43:ℚ) < 1 ∧ (3:ℚ)<132/43 ∧ (132/43:ℚ)<4 ∧
    (132/43:ℚ)<6 := by norm_num

theorem thirdConePower : (-(11/10:ℚ)*(1-3/4)+3/(3*4)) = -1/40 := by norm_num

/-- h=0 tie convention enters through the k=0 bin only; a stays positive. -/
theorem tieWeight (a p : ℝ) : (0+a)^(-p)=a^(-p) := by rw [zero_add]

#print axioms crossover
#print axioms meshControl
#print axioms regularizedMajorant
#print axioms finiteBin
#print axioms dyadicShell
#print axioms exponentThreshold
#print axioms strictOrders
#print axioms thirdConePower
#print axioms tieWeight
end D06InverseMoment
