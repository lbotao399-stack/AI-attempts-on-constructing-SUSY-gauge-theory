import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CleanBlockWasserstein

/-- Actual entrywise inverse transport reserve after local derivative
column payment. The positive beta factor cancels. -/
theorem column_payment (beta k c d : ℝ) (hb : 0<beta) (hk : 0<k)
    (h : d≤c*beta) :
    4/(beta*k)*d≤4*c/k := by
  have h0 : 0≤4/(beta*k) := by positivity
  calc
    _ ≤ 4/(beta*k)*(c*beta) := mul_le_mul_of_nonneg_left h h0
    _ = _ := by field_simp

/-- A weighted dual budget for all nonnegative site weights includes
the total distance budget, and never uses cancellations. -/
theorem weighted_cost {ι : Type*} (s : Finset ι)
    (a d b : ι → ℝ) (ha : ∀ i, 0≤a i) (hd : ∀ i∈s, d i≤b i) :
    ∑ i ∈ s, a i*d i ≤ ∑ i ∈ s, a i*b i := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (ha i))

/-- Geometric boundary count: the update removes a volume proportion,
while harmonic transfer returns at most the paid surface proportion. -/
theorem surface_contraction (v N surf C D next : ℝ)
    (hN : 0<N) (hD : 0≤D) (hs : C*surf≤v/2)
    (h : next≤(1-v/N+C*surf/N)*D) :
    next≤(1-v/(2*N))*D := by
  have hs' : C*surf/N≤v/2/N := div_le_div_of_nonneg_right hs hN.le
  have ht : 1-v/N+C*surf/N≤1-v/(2*N) := by
    have he : v/(2*N)=v/2/N := by ring
    rw [he]
    have he' : v/N=v/2/N+v/2/N := by ring
    rw [he']
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right ht hD)

/-- Exact restoration of simultaneous coordinate coupling from the
same-V normalized inside event: min good mass leaves additive exits. -/
theorem restore_coupling (q r b diam : ℝ)
    (hq : 0≤q) (hr : 0≤r) (hqb : q≤1) (hrb : r≤1)
    (hb : 0≤b) (hd : 0≤diam) :
    min q r*b+(1-min q r)*diam ≤ b+diam*((1-q)+(1-r)) := by
  have hm : 0≤min q r := le_min hq hr
  have hm1 : min q r≤1 := (min_le_left q r).trans hqb
  have hb1 : min q r*b≤b := by
    simpa using mul_le_mul_of_nonneg_right hm1 hb
  have he : 1-min q r≤(1-q)+(1-r) := by
    by_cases hqr : q≤r
    · rw [min_eq_left hqr]; linarith
    · rw [min_eq_right (le_of_not_ge hqr)]; linarith
  have he1 := mul_le_mul_of_nonneg_left he hd
  nlinarith

/-- Fixed exponential triangle convolution payment. -/
theorem exp_convolve (k dij dik djk : ℝ) (hk : 0≤k)
    (h : dik≤dij+djk) :
    Real.exp (-k*dij) ≤ Real.exp (-k*dik)*Real.exp (k*djk) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h hk]

#print axioms column_payment
#print axioms weighted_cost
#print axioms surface_contraction
#print axioms restore_coupling
#print axioms exp_convolve

end CleanBlockWasserstein
