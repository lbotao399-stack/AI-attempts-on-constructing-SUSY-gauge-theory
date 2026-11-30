import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ReplicaSwitchPath

/-- Exact active/inactive splitting with the same positive pair weight. -/
theorem switch_split (w m : ℝ) (hw : 0<w) (hm : 0<m) (hmw : m≤w) :
    w=m+(w-m) ∧ 0≤1-m/w ∧ 1-m/w≤1 := by
  constructor
  · ring
  constructor
  · have h := (div_le_one hw).2 hmw
    linarith
  · have h := div_nonneg hm.le hw.le
    linarith

/-- Pointwise probability of a near active edge is bounded by a
small clean price and a compact price on its bad indicator. -/
theorem activate_bound (alpha A b : ℝ) (hA : 0≤A)
    (bad : Bool) (hgood : bad=false → alpha≤A) (hbad : alpha≤b) :
    alpha≤A+(if bad then b else 0) := by
  cases bad with
  | false => simpa using hgood rfl
  | true => simp; linarith

/-- Product expansion majorant from a bound on all subset moments.
The weights are nonnegative. Algebraic form independent of any
conditional independence assumption for bad events. -/
theorem subset_product_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b v : ι → ℝ)
    (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i)
    (_hv : ∀ i, 0≤v i)
    (mom : Finset ι → ℝ)
    (hm : ∀ t ∈ s.powerset, mom t≤∏ i ∈ t, v i) :
    (∑ t ∈ s.powerset, mom t*((∏ i ∈ s\t, a i)*(∏ i ∈ t, b i))) ≤
      ∑ t ∈ s.powerset, (∏ i ∈ t, v i)*((∏ i ∈ s\t, a i)*(∏ i ∈ t, b i)) := by
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_right (hm t ht)
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => ha i)) (Finset.prod_nonneg (fun i _ => hb i))

/-- Two-replica Cauchy use: if E1/E2 marginal probabilities are
bounded by powers, then a bound on their product pays the same
half-power. The square form avoids taking noninteger powers. -/
theorem replica_half_bound (p p1 p2 a b : ℝ)
    (_hp : 0≤p) (h1 : 0≤p1) (h2 : 0≤p2)
    (ha : p1≤a) (hb : p2≤b) (hc : p^2≤p1*p2) :
    p^2≤a*b := by
  exact hc.trans (mul_le_mul ha hb h2 (h1.trans ha))

/-- Weighted path bound multiplies diameter exponential factors. -/
theorem path_exp_payment {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (k sep : ℝ) (hk : 0≤k)
    (h : sep≤∑ i ∈ s, d i) :
    Real.exp (k*sep) ≤ ∏ i ∈ s, Real.exp (k*d i) := by
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hk)

/-- Each conditional partition product is evaluated under the
actual common positive denominator, with no division by a
globally integrated rare probability. Finite weight reduction. -/
theorem norm_cov_price (e f g : ℝ) (_he : 0≤e) (_hf : 0≤f) (_hg : 0≤g)
    (h : e≤4*f*g) : e/2≤2*f*g := by linarith

/-- A clean moving threshold with beta*t² large makes the
quadratic activation lower near one; here x is the paid exponent. -/
theorem clean_activation_bound (alpha x : ℝ)
    (h : 1-Real.exp (-x)≤alpha) : 1-alpha≤Real.exp (-x) := by linarith

#print axioms switch_split
#print axioms activate_bound
#print axioms subset_product_bound
#print axioms replica_half_bound
#print axioms path_exp_payment
#print axioms norm_cov_price
#print axioms clean_activation_bound

end ReplicaSwitchPath
