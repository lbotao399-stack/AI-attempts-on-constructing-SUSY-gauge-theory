import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace D06KilledFloor145
open Finset

/-- One-link antipodal half-support Poincare guard. -/
theorem hemisphere_invoices (m var mean energy gap : ℝ)
    (hg : 0 ≤ gap) (h : mean ≤ m/2) (hv : var=m-mean) (he : gap*var ≤ energy) :
    gap*m/2 ≤ energy := by nlinarith [mul_le_mul_of_nonneg_left h hg]

/-- Lower numerator and upper denominator on the zero-extended support only. -/
theorem conditional_transfer (E U e u a b k : ℝ) (ha : 0≤a) (hb : 0<b)
    (hk : 0≤k) (hE : a*e≤E) (hu : U≤b*u) (hr : k*u≤e) :
    (a*k/b)*U≤E := by
  calc
    (a*k/b)*U ≤ (a*k/b)*(b*u) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = a*(k*u) := by field_simp
    _ ≤ a*e := mul_le_mul_of_nonneg_left hr ha
    _ ≤ E := hE

/-- Each stored-link invoice is for the *same* full integrated mass, so they add. -/
theorem sum_incidence {ι : Type*} (s : Finset ι) (E : ι → ℝ) (k u : ℝ)
    (h : ∀ i ∈ s, k*u ≤ E i) :
    (s.card : ℝ)*(k*u) ≤ ∑ i ∈ s, E i := by simpa using Finset.sum_le_sum h

/-- Upper shoulder test carries no volume factor in its gradient bound. -/
theorem shoulder_trial (E M G rare : ℝ) (hE : E≤G*rare) (hM : 1/2≤M)
    (hG : 0≤G) (hR : 0≤rare) : E/M≤2*G*rare := by
  apply (div_le_iff₀ (by linarith : 0<M)).2
  nlinarith [mul_nonneg (mul_nonneg hG hR) (show 0≤M-1/2 by linarith)]

/-- Physical budget bookkeeping: V=N⁴ and beta=4 log N gives V exp(-6 beta)=N^-20.
An equivalent relabeling uses N=exp(s), avoiding a branch of the logarithm. -/
theorem exponential_calendar (s : ℝ) :
    Real.exp (4*s)*Real.exp (-(6*(4*s))) = Real.exp (-20*s) := by
  rw [← Real.exp_add]; congr 1; ring

/-- Exact exponential tangent supporting Jensen for the killed survival measure. -/
theorem heat_tangent (t x m : ℝ) :
    Real.exp (-t*m)*(1-t*(x-m)) ≤ Real.exp (-t*x) := by
  have e := Real.add_one_le_exp (-t*(x-m))
  have h := mul_le_mul_of_nonneg_left e (Real.exp_nonneg (-t*m))
  rw [← Real.exp_add] at h
  convert h using 1 <;> ring_nf

/-- Finite spectral Jensen: normalized positive weights, no assertion of exponential law. -/
theorem finite_survival_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (m t : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (hm : ∑ i ∈ s, w i*x i = m) :
    Real.exp (-t*m) ≤ ∑ i ∈ s, w i*Real.exp (-t*x i) := by
  have step : ∀ i ∈ s, Real.exp (-t*m)*(w i - t*(w i*x i-m*w i)) ≤ w i*Real.exp (-t*x i) := by
    intro i hi
    rw [show Real.exp (-t*m)*(w i - t*(w i*x i-m*w i)) =
      w i*(Real.exp (-t*m)*(1-t*(x i-m))) by ring]
    exact mul_le_mul_of_nonneg_left (heat_tangent t (x i) m) (hw i hi)
  have sum := Finset.sum_le_sum step
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hn, hm] at sum
  simpa using sum

#print axioms heat_tangent
#print axioms finite_survival_jensen
#print axioms hemisphere_invoices
#print axioms conditional_transfer
#print axioms sum_incidence
#print axioms shoulder_trial
#print axioms exponential_calendar
end D06KilledFloor145
