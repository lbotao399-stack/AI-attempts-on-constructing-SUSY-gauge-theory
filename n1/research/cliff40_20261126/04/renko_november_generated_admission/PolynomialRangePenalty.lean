import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace PolynomialRangePenalty

theorem slice_difference_zero (A : ℕ → ℝ) (R : ℕ)
    (h0 : A 1 = A 0)
    (hr : ∀ i, i+2 ≤ R → A (i+2)-A (i+1)=A (i+1)-A i) :
    ∀ i, i+1 ≤ R → A (i+1)=A i := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hnext := hr i (by omega)
    have hh : A (i+1+1)=A (i+1) := by
      simpa [Nat.add_assoc] using (show A (i+2)=A (i+1) by linarith)
    exact hh

theorem slice_half (a b : ℝ) (h1 : a=b) (h2 : 3*a-b=1) :
    a=1/2 := by linarith

theorem slice_average {ι : Type*} (I : Finset ι) (A : ι → ℝ) (M : ℝ)
    (hn : 0 < I.card) (hs : (∑ i ∈ I,A i)=1/2)
    (hm : ∀ i ∈ I,A i ≤ M) :
    1/(2*(I.card:ℝ)) ≤ M := by
  have h := Finset.sum_le_sum hm
  rw [hs] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  apply (div_le_iff₀ (by positivity : 0 < 2*(I.card:ℝ))).2
  nlinarith

theorem threshold_arithmetic (r C δ D p : ℝ)
    (hr : 0 < r) (hC : 0 < C) (hp : 0 ≤ p)
    (hδ : 1/(512*r^7) ≤ δ) (hD : D ≤ C*r^12)
    (hsmall : p ≤ 1/(1024*C*r^19)) :
    1/(1024*r^7) ≤ δ-p*D := by
  have hd : 0 ≤ C*r^12 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hD hp
  have h2 := mul_le_mul_of_nonneg_right hsmall hd
  have h3 : 1/(1024*C*r^19)*(C*r^12) = 1/(1024*r^7) := by
    field_simp
  rw [h3] at h2
  have h4 : 1/(512*r^7)=2*(1/(1024*r^7)) := by field_simp; ring
  rw [h4] at hδ
  linarith

theorem resistor_floor (r v denom : ℝ) (hr : 0 < r)
    (hv : 1/(8*r^3) ≤ v) (hd : 0 < denom) (hden : denom ≤ 8*r) :
    1/(512*r^7) ≤ v^2/denom := by
  have ha : 0 < 1/(8*r^3) := by positivity
  have hb : 0 ≤ v := ha.le.trans hv
  have hsq : (1/(8*r^3))^2 ≤ v^2 := by
    have h := mul_le_mul hv hv ha.le hb
    nlinarith only [h]
  have hcomp := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 1/(512*r^7))
  have hprod : 1/(512*r^7)*(8*r)=(1/(8*r^3))^2 := by
    field_simp; ring
  rw [hprod] at hcomp
  exact (le_div_iff₀ hd).2 (hcomp.trans hsq)

theorem edge_count (r : ℝ) (hr : 1 ≤ r) : 64*r^4+7*r ≤ 71*r^4 := by
  have hrr : r ≤ r^4 := by
    have h1 : 0 ≤ r := by linarith
    have h2 := mul_le_mul_of_nonneg_right hr h1
    have h3 := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
    have h4 := mul_le_mul_of_nonneg_right hr (pow_nonneg h1 3)
    nlinarith only [h2,h3,h4]
  linarith

theorem path_length (R z : ℤ) (hR : 0 ≤ R) (hz : -R ≤ z) :
    2+2*(R+1-z)+(2*R+3) ≤ 7*(R+1) := by omega

#print axioms slice_difference_zero
#print axioms slice_half
#print axioms slice_average
#print axioms threshold_arithmetic
#print axioms resistor_floor
#print axioms edge_count
#print axioms path_length
end PolynomialRangePenalty
