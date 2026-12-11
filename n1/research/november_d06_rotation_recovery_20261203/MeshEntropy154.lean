import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace D06MeshEntropy154

noncomputable def klTerm (p q : ℝ) : ℝ := q * ((p / q) * Real.log (p / q))

theorem klTerm_eq (p q : ℝ) (hq : q ≠ 0) :
    klTerm p q = p * Real.log (p / q) := by
  unfold klTerm
  field_simp

theorem mixtureTerm (p p' q t : ℝ) (hp : 0 < p) (hp' : 0 < p')
    (hq : 0 < q) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    klTerm (t*p+(1-t)*p') q ≤ t * klTerm p q + (1-t) * klTerm p' q := by
  let m := t*p+(1-t)*p'
  change klTerm m q ≤ _
  have hm : 0 < m := by
    dsimp [m]
    rcases lt_or_eq_of_le ht with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hp)
        (mul_nonneg (sub_nonneg.mpr ht') hp'.le)
    · simp [← h, hp']
  have hbase (x : ℝ) (hx : 0 < x) :
      x*Real.log (x/q) - x*Real.log (m/q) ≥ x-m := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hm hx)
    have z := mul_le_mul_of_nonneg_left hh hx.le
    have zz : x*(m/x - 1) = m-x := by field_simp
    rw [Real.log_div hm.ne' hx.ne', zz] at z
    rw [Real.log_div hx.ne' hq.ne', Real.log_div hm.ne' hq.ne']
    linarith only [z]
  have a := mul_le_mul_of_nonneg_left (hbase p hp) ht
  have b := mul_le_mul_of_nonneg_left (hbase p' hp') (sub_nonneg.mpr ht')
  simp only [klTerm_eq _ _ hq.ne']
  dsimp [m] at a b ⊢
  nlinarith only [a,b]

theorem chainTerm (p q u v : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hu : 0 < u) (hv : 0 < v) :
    p * q * Real.log ((p*q)/(u*v)) =
      q * (p * Real.log (p/u)) + p * (q * Real.log (q/v)) := by
  rw [show (p*q)/(u*v)=(p/u)*(q/v) by ring,
    Real.log_mul (div_ne_zero hp.ne' hu.ne') (div_ne_zero hq.ne' hv.ne')]
  ring

theorem splitJointKL {X Y : Type*} [Fintype X] [Fintype Y]
    (p u : X → ℝ) (q : X → Y → ℝ) (v : Y → ℝ)
    (hp : ∀ x, 0 < p x) (hu : ∀ x, 0 < u x) (hq : ∀ x y, 0 < q x y)
    (hv : ∀ y, 0 < v y) (hn : ∀ x, ∑ y, q x y = 1) :
    (∑ x, ∑ y, p x * q x y * Real.log ((p x * q x y)/(u x * v y))) =
      (∑ x, p x * Real.log (p x/u x)) +
        (∑ x, p x * ∑ y, q x y * Real.log (q x y/v y)) := by
  simp_rw [chainTerm _ _ _ _ (hp _) (hq _ _) (hu _) (hv _), Finset.sum_add_distrib,
    ← Finset.sum_mul, hn, one_mul, ← Finset.mul_sum]

theorem transferPoint (r l b eps eta : ℝ) (hr : 0 ≤ r)
    (hb : b ≤ eps) (hη : |r-1| ≤ eta) :
    r*(l+b) ≤ l + eta*|l| + r*eps := by
  have h1 : (r-1)*l ≤ |r-1| * |l| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 := mul_le_mul_of_nonneg_right hη (abs_nonneg l)
  have h3 := mul_le_mul_of_nonneg_left hb hr
  nlinarith only [h1, h2, h3]

theorem stapleThreshold (c₁ c₂ c₃ c₄ c₅ c₆ b : ℝ)
    (h₁ : 1/16 < c₁) (h₂ : 1/16 < c₂) (h₃ : 1/16 < c₃)
    (h₄ : 1/16 < c₄) (h₅ : 1/16 < c₅) (h₆ : 1/16 < c₆)
    (hb : c₁+c₂+c₃+c₄+c₅+c₆ ≤ b) : 3/8 < b := by linarith

theorem exponents : (1:ℚ)+1/16=17/16 ∧ (3:ℚ)+17/16=65/16 := by
  norm_num

#print axioms klTerm_eq
#print axioms mixtureTerm
#print axioms chainTerm
#print axioms splitJointKL
#print axioms transferPoint
#print axioms stapleThreshold
#print axioms exponents

end D06MeshEntropy154
