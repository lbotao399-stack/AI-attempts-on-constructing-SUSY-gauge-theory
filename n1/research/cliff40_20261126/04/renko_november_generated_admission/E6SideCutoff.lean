import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace E6SideCutoff

def capacity (k paths s : ℝ) := (k+1)*paths+s

theorem capacity_strict (k paths s : ℝ) (hk : 0 ≤ k) (hp : 0 < paths) :
    s < capacity k paths s := by
  unfold capacity
  have h : 0 < (k+1)*paths := mul_pos (by linarith) hp
  linarith

theorem displayed_max_strict (top below C s : ℝ)
    (ht : s ≤ top) (hb : 0 < below) (hC : 0 ≤ C) (hs : 0 < s) :
    2*s < 2*(top+below)*(1+C) := by
  have hsum : 0 ≤ top+below := by linarith
  have hmul := mul_nonneg hsum hC
  nlinarith

theorem three_impossible (A s tau : ℝ)
    (hs : 0 < s) (hA : 2*s < A) (ht : 0 ≤ tau) :
    ¬ (2/s)*(A/(3:ℝ)^2+tau) < 1/4 := by
  intro h
  have hh : 2*(A/(3:ℝ)^2+tau) < s/4 := by
    rw [div_mul_eq_mul_div] at h
    have hh' := (div_lt_iff₀ hs).mp h
    linarith only [hh']
  norm_num at hh
  linarith

theorem fine_exact (A s L : ℝ) (hs : 0 < s) (hL : 0 < L) :
    (2/s)*(A/L^2+s/32) < 1/4 ↔ 32*A < 3*s*L^2 := by
  have hL2 : 0 < L^2 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
  constructor
  · intro h
    have h' : A/L^2 < 3*s/32 := by linarith
    have hh := (div_lt_iff₀ hL2).mp h'
    linarith
  · intro h
    have hh : A/L^2 < 3*s/32 := (div_lt_iff₀ hL2).mpr (by linarith)
    linarith

theorem source_linear_cutoff (A s : ℝ) (n : ℕ) (hs : 0 < s)
    (hA : 2*s < A) (hn : A/(s/32) < (n:ℝ)) :
    64 < n := by
  have ht : 0 < s/32 := by positivity
  have h1 : (64:ℝ) < A/(s/32) := (lt_div_iff₀ ht).mpr (by linarith)
  exact_mod_cast h1.trans hn

theorem square_root_cutoff (A s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (hA : 0 ≤ A) (hc : Real.sqrt (32*A/(3*s)) < L) :
    (2/s)*(A/L^2+s/32) < 1/4 := by
  have hden : 0 < 3*s := by positivity
  have hratio : 0 ≤ 32*A/(3*s) := by positivity
  have hsq := Real.sq_sqrt hratio
  have hroot := Real.sqrt_nonneg (32*A/(3*s))
  have hprod := mul_pos (sub_pos.mpr hc) (show 0 < L+Real.sqrt (32*A/(3*s)) by linarith)
  have hlt : 32*A/(3*s) < L^2 := by nlinarith only [hprod,hsq]
  have hh := (div_lt_iff₀ hden).mp hlt
  apply (fine_exact A s L hs hL).mpr
  linarith

theorem independent_max_cutoffs (N n M L : ℕ) (h : max N (max n M) ≤ L) :
    N ≤ L ∧ n ≤ L ∧ M ≤ L := by omega

theorem explicit_E03_max (a b d : ℝ) : 1 ≤ max 1 (max a (max b d)) := by
  exact le_max_left _ _

theorem displayed_max_strong (top below C s : ℝ)
    (ht : s ≤ top) (hb : 0 < below) (hC : 1 ≤ C) (hs : 0 < s) :
    4*s < 2*(top+below)*(1+C) := by
  have hsum : 0 ≤ top+below := by linarith
  have hmul := mul_nonneg hsum (sub_nonneg.mpr hC)
  nlinarith

theorem source_linear_cutoff_strong (A s : ℝ) (n : ℕ) (hs : 0 < s)
    (hA : 4*s < A) (hn : A/(s/32) < (n:ℝ)) :
    128 < n := by
  have ht : 0 < s/32 := by positivity
  have h1 : (128:ℝ) < A/(s/32) := (lt_div_iff₀ ht).mpr (by linarith)
  exact_mod_cast h1.trans hn

theorem exact_cutoff_strong (A s : ℝ) (L : ℕ) (hs : 0 < s)
    (hL : 0 < L) (hA : 4*s < A)
    (hf : (2/s)*(A/(L:ℝ)^2+s/32) < 1/4) :
    7 ≤ L := by
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have h := (fine_exact A s (L:ℝ) hs hLr).mp hf
  by_contra! hbad
  have hle : L ≤ 6 := by omega
  have hlr : (L:ℝ) ≤ 6 := by exact_mod_cast hle
  have hprod : 0 ≤ (6-(L:ℝ))*(6+(L:ℝ)) := mul_nonneg (sub_nonneg.mpr hlr) (by linarith)
  have hsq : (L:ℝ)^2 ≤ 36 := by nlinarith only [hprod]
  have hmul := mul_le_mul_of_nonneg_left hsq hs.le
  nlinarith only [h,hA,hmul,hs]

#print axioms explicit_E03_max
#print axioms displayed_max_strong
#print axioms source_linear_cutoff_strong
#print axioms exact_cutoff_strong
#print axioms capacity_strict
#print axioms displayed_max_strict
#print axioms three_impossible
#print axioms fine_exact
#print axioms source_linear_cutoff
#print axioms square_root_cutoff
#print axioms independent_max_cutoffs
end E6SideCutoff
