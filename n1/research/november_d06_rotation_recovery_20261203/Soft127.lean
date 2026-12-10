import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace D06R127Soft
open scoped BigOperators

-- Put s=q^(N/2-1); after midpoint antisymmetrization these are the two genuine arcs.
theorem folded_sewing (q s a b : ℝ) (hs : s ≠ 0) :
    q*(a-s*b)^2+q*s^2*(b-a/s)^2=2*q*(a-s*b)^2 := by
  field_simp
  ring

theorem folded_domination (q s a b : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : b ≤ 0) :
    2*q*a^2 ≤ 2*q*(a-s*b)^2 := by
  have hz : s*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hb
  have hab : a ≤ a-s*b := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (by positivity)

-- An invariant sector cannot carry an odd first jet; weights here can include its indicator.
theorem odd_sector {ι : Type*} [Fintype ι] (e : ι ≃ ι) (w f : ι → ℝ)
    (hw : ∀ x, w (e x)=w x) (hf : ∀ x, f (e x) = - f x) :
    (∑ x, w x*f x) = 0 := by
  have h := e.sum_comp (fun x => w x*f x)
  simp_rw [hw, hf, mul_neg, Finset.sum_neg_distrib] at h
  linarith

theorem reflected_terminal (fg e a b : ℝ) (h : 2*fg ≤ a+b)
    (ha : a=e) (hb : b=e) : fg ≤ e := by linarith

-- Sector conditioning can only increase explained energy; no conditioning on an unlikely atom in this comparison.
theorem sector_innovation (e en finer : ℝ) (he : 0 < e)
    (hm : en ≤ finer) : (e-finer)/e ≤ (e-en)/e :=
  div_le_div_of_nonneg_right (by linarith) he.le

theorem spectral_leakage (e loss slow ε : ℝ) (he : 0 < e) (hε : 0 < ε)
    (h : ε*slow ≤ loss) : slow/e ≤ (loss/e)/ε := by
  apply (le_div_iff₀ hε).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_div_iff_of_pos_right he).mpr (by linarith)

-- True score energy propagated through the layers; the supplied rates are lower bounds on fractional loss.
theorem layer_product (e d : ℕ → ℝ)
    (h : ∀ j, e (j+1) ≤ e j * (1-d j)) (hd : ∀ j, d j ≤ 1) (L : ℕ) :
    e L ≤ e 0 * ∏ j ∈ Finset.range L, (1-d j) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_right ih (by linarith [hd n]))

theorem layer_exponential (d : ℕ → ℝ) (hd : ∀ j, d j ≤ 1) (L : ℕ) :
    (∏ j ∈ Finset.range L, (1-d j)) ≤ Real.exp (- ∑ j ∈ Finset.range L, d j) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
    have h := Real.add_one_le_exp (-d n)
    exact mul_le_mul ih (by linarith) (by linarith [hd n]) (Real.exp_pos _).le

#print axioms folded_sewing
#print axioms folded_domination
#print axioms odd_sector
#print axioms reflected_terminal
#print axioms sector_innovation
#print axioms spectral_leakage
#print axioms layer_product
#print axioms layer_exponential
end D06R127Soft
