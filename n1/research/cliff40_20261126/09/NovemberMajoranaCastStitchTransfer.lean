import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite abstract operator and radius-price reductions for November
Send.Cast -> original Majorana local treatments. Not a full source port. -/
namespace NovemberMajoranaCast

theorem pair_operator_commute {R : Type*} [Ring R] (a b c d : R)
    (hbc : b*c = -(c*b)) (hac : a*c = -(c*a))
    (hbd : b*d = -(d*b)) (had : a*d = -(d*a)) :
    (a*b)*(c*d)=(c*d)*(a*b) := by
  calc
    (a*b)*(c*d) = a*(b*c)*d := by simp [mul_assoc]
    _ = -(a*c*b*d) := by rw [hbc]; simp [mul_assoc]
    _ = c*a*b*d := by rw [hac]; simp
    _ = -(c*a*d*b) := by rw [mul_assoc (c*a) b d,hbd]; simp [mul_assoc]
    _ = c*d*a*b := by
      rw [mul_assoc c a d,had]
      simp [mul_assoc]
    _ = (c*d)*(a*b) := by simp [mul_assoc]

theorem radius_extraction (τ h0 hin : ℝ) (n p : ℕ)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hh : 0 ≤ h0) (hi : 0 < hin)
    (h : h0 ≤ τ*hin) (hn : n ≤ p) :
    (h0/hin)^p / τ^n ≤ 1 := by
  have hratio : h0/hin ≤ τ := (div_le_iff₀ hi).2 h
  have hleft : (h0/hin)^p ≤ τ^p :=
    pow_le_pow_left₀ (div_nonneg hh hi.le) hratio p
  have hright : τ^p ≤ τ^n := pow_le_pow_of_le_one ht.le ht1 hn
  exact (div_le_one (pow_pos ht _)).2 (hleft.trans hright)

theorem word_excess (d D : ℝ) (hd : 0 ≤ d) (hD : d ≤ D) :
    Real.exp d-1 ≤ d*Real.exp D := by
  have h := Real.add_one_le_exp (-d)
  have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos d).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) hd
  linarith only [h1,h2]

theorem rooted_excess {ι : Type*} (s : Finset ι) (d w : ι → ℝ) (Dstar D τ : ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hw : ∀ i ∈ s, 0 ≤ w i) (hτ : 0 ≤ τ)
    (hh : ∀ i ∈ s, d i ≤ Dstar) (hs : (∑ i∈s,w i*d i) ≤ D) :
    (∑ i∈s,w i*(τ*(Real.exp (d i)-1))) ≤ τ*Real.exp Dstar*D := by
  have h1 : (∑ i∈s,w i*(τ*(Real.exp (d i)-1))) ≤
      ∑ i∈s,w i*(τ*(d i*Real.exp Dstar)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (word_excess _ _ (hd i hi) (hh i hi)) hτ) (hw i hi)
  calc
    _ ≤ _ := h1
    _ = τ*Real.exp Dstar*(∑ i∈s,w i*d i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hτ (Real.exp_pos _).le)

theorem grouped_root_geometric (q a : ℝ) (_h : 0 ≤ q) (hq : q < 1) (ha : 0 ≤ a) :
    a*q≤a := by nlinarith

#print axioms pair_operator_commute
#print axioms radius_extraction
#print axioms word_excess
#print axioms rooted_excess
#print axioms grouped_root_geometric
end NovemberMajoranaCast
