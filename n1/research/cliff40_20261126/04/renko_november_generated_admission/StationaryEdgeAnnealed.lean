import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace StationaryEdgeAnnealed

/-- Four normalized box factors, each with increment at most delta. -/
theorem shell_product (a b c d a' b' c' d' p delta : ℝ)
    (hp : 0 ≤ p) (hδ : 0 ≤ delta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ a') (hb' : b ≤ b') (hc' : c ≤ c') (hd' : d ≤ d')
    (haP : a' ≤ p) (hbP : b' ≤ p) (hcP : c' ≤ p) (hdP : d' ≤ p)
    (haD : a'-a ≤ delta) (hbD : b'-b ≤ delta)
    (hcD : c'-c ≤ delta) (hdD : d'-d ≤ delta) :
    a'*b'*c'*d'-a*b*c*d ≤ 4*delta*p^3 := by
  have hA : 0 ≤ a' := le_trans ha ha'
  have hB : 0 ≤ b' := le_trans hb hb'
  have hC : 0 ≤ c' := le_trans hc hc'
  have hD : 0 ≤ d' := le_trans hd hd'
  have bound (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (ht : 0 ≤ t) (hxP : x ≤ p) (hyP : y ≤ p) (hzP : z ≤ p)
      (htD : t ≤ delta) : t*x*y*z ≤ delta*p^3 := by
    have h1 := mul_le_mul htD hxP hx hδ
    have h2 := mul_le_mul h1 hyP hy (mul_nonneg hδ hp)
    have h3 := mul_le_mul h2 hzP hz (mul_nonneg (mul_nonneg hδ hp) hp)
    nlinarith only [h3]
  have h1 := bound b' c' d' (a'-a) hB hC hD (sub_nonneg.mpr ha') hbP hcP hdP haD
  have h2 := bound a c' d' (b'-b) ha hC hD (sub_nonneg.mpr hb')
    (ha'.trans haP) hcP hdP hbD
  have h3 := bound a b d' (c'-c) ha hb hD (sub_nonneg.mpr hc')
    (ha'.trans haP) (hb'.trans hbP) hdP hcD
  have h4 := bound a b c (d'-d) ha hb hc (sub_nonneg.mpr hd')
    (ha'.trans haP) (hb'.trans hbP) (hc'.trans hcP) hdD
  have he : a'*b'*c'*d'-a*b*c*d =
      (a'-a)*b'*c'*d'+(b'-b)*a*c'*d'+(c'-c)*a*b*d'+(d'-d)*a*b*c := by ring
  rw [he]
  linarith only [h1,h2,h3,h4]

/-- A saturated or unsaturated interval contributes at most the common factor. -/
theorem normalized_factor (n l k : ℝ) (hn : 0 < n) (hl : 0 < l)
    (hk : 0 ≤ k) :
    min n (min n l+2*k)/min n l ≤ 1+2*k/l := by
  by_cases h : n ≤ l
  · rw [min_eq_left h, min_eq_left (by linarith : n ≤ n+2*k), div_self hn.ne']
    have h0 : 0 ≤ 2*k/l := by positivity
    linarith
  · have h' : l ≤ n := le_of_not_ge h
    rw [min_eq_right h']
    have hm : min n (l+2*k) ≤ l+2*k := min_le_right .. 
    apply (div_le_iff₀ hl).2 
    have he : (1+2*k/l)*l=l+2*k := by field_simp
    rw [he]
    exact hm

/-- Increment in one normalized factor, with zero contribution from saturation. -/
theorem normalized_increment (n l k : ℝ) (hn : 0 < n) (hl : 0 < l)
    (hk : 1 ≤ k) :
    min n (min n l+2*k)/min n l -
    min n (min n l+2*(k-1))/min n l ≤ 2/l := by
  by_cases h : n ≤ l
  · rw [min_eq_left h, min_eq_left (by linarith : n ≤ n+2*k),
       min_eq_left (by linarith : n ≤ n+2*(k-1)), div_self hn.ne']
    have h0 : 0 ≤ 2/l := by positivity
    linarith
  · have h' : l ≤ n := le_of_not_ge h
    rw [min_eq_right h']
    have hm : min n (l+2*k)-min n (l+2*(k-1)) ≤ 2 := by
      by_cases h1 : n ≤ l+2*(k-1)
      · rw [min_eq_left h1, min_eq_left (by linarith : n ≤ l+2*k)]
        linarith
      · have h2 : l+2*(k-1) ≤ n := le_of_not_ge h1
        rw [min_eq_right h2]
        have he : min n (l+2*k) ≤ l+2*k := min_le_right ..
        linarith
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hm hl.le

/-- Real normalized shell coefficient for four coordinate dimensions. -/
theorem shell_coefficient (l k : ℝ) (_hl : 0 < l) :
    4*(2/l)*(1+2*k/l)^3=(8/l)*(1+2*k/l)^3 := by ring

/-- Tiny-collar bad-event exponential budget. -/
theorem rough_exponent (omega l K beta b : ℝ)
    (hw : 0 ≤ omega) (hbeta : 0 ≤ beta)
    (hl : l ≤ (K+1)*beta) (hb : 16*omega*(K+1) ≤ b) :
    8*omega*l-b*beta ≤ -(b*beta)/2 := by
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*omega by positivity)
  have h2 := mul_le_mul_of_nonneg_right hb hbeta
  nlinarith only [h1,h2]

/-- Full unrestricted Pf far-tail exponential budget. -/
theorem far_exponent (omega alpha l : ℝ)
    (hl : 0 ≤ l) (ha : 0 ≤ alpha) (hw : 16*omega ≤ alpha) :
    (4*omega-(2*alpha-omega)/2)*l ≤ -(alpha*l)/2 := by
  have h1 : 4*omega-(2*alpha-omega)/2 ≤ -alpha/2 := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hl
  nlinarith only [h2]

/-- Transfer of a distance triangle to a fixed positive anchor weight. -/
theorem anchor_weight (omega di dj dij : ℝ)
    (hw : 0 ≤ omega) (h : di ≤ dj+dij) :
    Real.exp (omega*di) ≤ Real.exp (omega*dj)*Real.exp (omega*dij) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left h hw
  nlinarith only [h1]

/-- Annealed stationary single-edge bound, with the edge's existing weight w. -/
theorem one_step (N v w S : ℝ)
    (hN : 0 < N) (hw : 0 ≤ w) (hS : S ≤ v/2) :
    ((N-v)*w+w*S)/N ≤ (1-v/(2*N))*w := by
  apply (div_le_iff₀ hN).2
  have h1 := mul_le_mul_of_nonneg_left hS hw
  have h2 : (1-v/(2*N))*w*N = N*w-v*w/2 := by
    field_simp
  rw [h2]
  linarith only [h1]

#print axioms normalized_factor
#print axioms normalized_increment
#print axioms shell_product
#print axioms shell_coefficient
#print axioms rough_exponent
#print axioms far_exponent
#print axioms anchor_weight
#print axioms one_step
end StationaryEdgeAnnealed
