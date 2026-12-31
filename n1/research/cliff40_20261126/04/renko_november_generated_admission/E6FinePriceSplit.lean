import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace E6FinePriceSplit

theorem max_down_price (paths s : ℝ) :
    paths ≤ max paths s ∧ s ≤ max paths s := by
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem campaign_product (paths down top C : ℝ)
    (hstage : down=top) (hs : 0<top) (hC : 1≤C) :
    12*top ≤ max paths down*(12*C) := by
  rw [hstage]
  have hmax := le_max_right paths top
  have hc : 0≤12*C := by linarith
  have hh := mul_le_mul_of_nonneg_right hmax hc
  have hprod := mul_nonneg hs.le (sub_nonneg.mpr hC)
  nlinarith only [hh,hprod]

theorem exact_fine_gate (A s L tau : ℝ) (hs : 0<s) (hL : 0<L) :
    (2/s)*(A/L^2+tau)<1/4 ↔ A < (s/8-tau)*L^2 := by
  have hL2 : 0<L^2 := by positivity
  rw [div_mul_eq_mul_div,div_lt_iff₀ hs]
  constructor
  · intro h
    have hh : A/L^2 < s/8-tau := by linarith
    exact (div_lt_iff₀ hL2).mp hh
  · intro h
    have hh := (div_lt_iff₀ hL2).mpr h
    linarith

theorem L3_necessary (A s tau : ℝ) (hs : 0<s) (ht : 0<tau)
    (hf : (2/s)*(A/(3:ℝ)^2+tau)<1/4) :
    A < 9*s/8 := by
  have h := (exact_fine_gate A s 3 tau hs (by norm_num)).mp hf
  norm_num at h
  linarith

theorem split_L3_impossible (A s tau k : ℝ)
    (hs : 0<s) (hA : 12*s≤A) (ht : 0≤tau) (hk : 1/2≤k) :
    ¬ (2/s)*(k*A/(3:ℝ)^2+tau)<1/4 := by
  intro hf
  have h := (exact_fine_gate (k*A) s 3 tau hs (by norm_num)).mp hf
  norm_num at h
  have hA0 : 0≤A := by linarith
  have hmul := mul_le_mul_of_nonneg_right hk hA0
  nlinarith only [h,hA,ht,hmul,hs]

theorem split_tau32_exact (A s L : ℝ) (hs : 0<s) (hL : 0<L) :
    (2/s)*(A/L^2+s/32)<1/4 ↔ 32*A<3*s*L^2 := by
  rw [exact_fine_gate A s L (s/32) hs hL]
  constructor <;> intro h <;> nlinarith only [h]

theorem split_threshold (A s : ℝ) (L : ℕ) (hs : 0<s) (hA : 12*s≤A)
    (hL : 0<L) (hf : (2/s)*(A/(L:ℝ)^2+s/32)<1/4) :
    12≤L := by
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  have h := (split_tau32_exact A s L hs hl).mp hf
  by_contra! bad
  have hle : L≤11 := by omega
  have hlr : (L:ℝ)≤11 := by exact_mod_cast hle
  have hprod := mul_nonneg (sub_nonneg.mpr hlr) (show 0≤11+(L:ℝ) by linarith)
  have hsq : (L:ℝ)^2≤121 := by nlinarith only [hprod]
  have hh := mul_le_mul_of_nonneg_left hsq hs.le
  nlinarith only [h,hA,hh,hs]

#print axioms max_down_price
#print axioms campaign_product
#print axioms exact_fine_gate
#print axioms L3_necessary
#print axioms split_L3_impossible
#print axioms split_tau32_exact
#print axioms split_threshold
end E6FinePriceSplit
