import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace NoiseLocalizationAlgebra

-- Conditional source numerator and density on the regular sector:
-- the denominator is not replaced by a new probability.
theorem regular_denominator (e n : ℝ) (he : 1/2 ≤ e) :
    n^2/e ≤ 2*n^2 := by
  have hp : 0 < e := by linarith
  apply (div_le_iff₀ hp).2
  have h : 0 ≤ n^2*(2*e-1) := mul_nonneg (sq_nonneg n) (by linarith)
  nlinarith

-- Markov on the bad reference set ell<1/2, and its weighted mass there.
theorem bad_reference (e : ℝ) (he : e ≤ 1/2) :
    1 ≤ 4*(e-1)^2 := by
  have h : 0 ≤ (1/2-e)*(3/2-e) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem bad_weighted (e : ℝ) (_he0 : 0 ≤ e) (he : e ≤ 1/2) :
    e ≤ 2*(e-1)^2 := by
  have h : 0 ≤ (1/2-e)*(2-e) := mul_nonneg (by linarith) (by linarith)
  nlinarith

-- Used only if the conditional bad-source squared moment receipt holds;
-- unconditional bad probability alone does not imply this receipt.
theorem conditional_split (good bad η v : ℝ)
    (hg : good ≤ 2*η*v) (hb : bad ≤ 6*η*v) :
    good+bad ≤ 8*η*v := by linarith

-- Orthogonality of distinct selected read sets with one independent,
-- centered output variable. These are finite fibre algebra identities.
theorem centered_factor {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (A : ℝ) (h : ∑ i ∈ s, w i*d i=0) :
    ∑ i ∈ s, A*(w i*d i)=0 := by
  rw [← Finset.mul_sum, h, mul_zero]

theorem product_orthogonal {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (A B : ℝ) (h : ∑ i ∈ s, p i*q i=0) :
    ∑ i ∈ s, (A*p i)*(B*q i)=0 := by
  calc
    _ = ∑ i ∈ s, (A*B)*(p i*q i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [← Finset.mul_sum,h,mul_zero]

theorem late_concentration (T u K : ℝ) (hT : 0<T) (hu : 0≤u)
    (h : T*u ≤ 3+K*Real.sqrt u) :
    u ≤ 6/T+K^2/T^2 := by
  have hs : (Real.sqrt u)^2=u := Real.sq_sqrt hu
  have hy : 0 ≤ (T*Real.sqrt u-K)^2 := sq_nonneg _
  have hm : 0 ≤ T*(3+K*Real.sqrt u-T*u) :=
    mul_nonneg hT.le (sub_nonneg.mpr h)
  have hbound : T^2*u ≤ 6*T+K^2 := by
    nlinarith [congrArg (fun x : ℝ => T^2*x) hs]
  have ht : 0 < T^2 := pow_pos hT _
  have he : 6/T+K^2/T^2=(6*T+K^2)/T^2 := by
    field_simp [ne_of_gt hT]
  rw [he]
  exact (le_div_iff₀ ht).2 (by nlinarith)

-- Finite early price in each two possible volume conventions.
theorem early_price_four (a M t e : ℝ) (ha : 0<a)
    (h : M*t^4=a^6*e) :
    (1/a^2)*M*(1/a^4)*t^4=e := by
  calc
    _ = (M*t^4)/a^6 := by field_simp [ne_of_gt ha]
    _ = e := by rw [h]; field_simp [ne_of_gt ha]

theorem early_price_eight (a M t e : ℝ) (ha : 0<a)
    (h : M*t^4=a^10*e) :
    (1/a^2)*M*(1/a^8)*t^4=e := by
  calc
    _ = (M*t^4)/a^10 := by field_simp [ne_of_gt ha]
    _ = e := by rw [h]; field_simp [ne_of_gt ha]

-- Geometric Dobrushin path sum in finite truncation.
theorem geometric_partial (r : ℝ) (hr : 0≤r) (hr' : r<1) (n : ℕ) :
    (∑ j ∈ Finset.range n, r^j) ≤ 1/(1-r) := by
  have hden : 0 < 1-r := sub_pos.mpr hr'
  apply (le_div_iff₀ hden).2
  have he : (∑ j ∈ Finset.range n, r^j)*(1-r)=1-r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [he]
  have hp : 0 ≤ r^n := pow_nonneg hr _
  linarith

-- Four selected nonempty leafless supports: total occurrences n, union k.
theorem fourth_union_exponent (k n : ℕ) (hk : 2*k ≤ n) (hn : 16 ≤ n) :
    max k 8 ≤ n/2 := by omega

theorem fourth_union_power (t : ℝ) (ht : 0≤t) (ht' : t≤1)
    (k n : ℕ) (hk : 2*k ≤ n) (hn : 16 ≤ n) :
    t^(n/2) ≤ t^(max k 8) :=
  pow_le_pow_of_le_one ht ht' (fourth_union_exponent k n hk hn)

-- Refined early budget if M V t⁴ = a² β ε_price, with no hidden volume factor.
theorem refined_price (a β M V t e : ℝ) (ha : 0<a) (hb : 0<β)
    (h : M*V*t^4 = a^2*β*e) :
    (1/a^2)*M*(V*t^4/β)=e := by
  calc
    _ = (M*V*t^4)/(a^2*β) := by field_simp [ne_of_gt ha,ne_of_gt hb]
    _ = e := by rw [h]; field_simp [ne_of_gt ha,ne_of_gt hb]

#print axioms regular_denominator
#print axioms bad_reference
#print axioms bad_weighted
#print axioms conditional_split
#print axioms centered_factor
#print axioms product_orthogonal
#print axioms late_concentration
#print axioms early_price_four
#print axioms early_price_eight
#print axioms geometric_partial
#print axioms fourth_union_exponent
#print axioms fourth_union_power
#print axioms refined_price

end NoiseLocalizationAlgebra
