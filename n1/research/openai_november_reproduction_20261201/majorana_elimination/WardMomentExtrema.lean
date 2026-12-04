import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace WilsonMajorana.ThermalMoments

/-- Polynomial inequality for the independent forward endpoint. -/
theorem forward_extremum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 2 * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ 2 + n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      0 ≤ x * (2 * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ 2 + n) +
            (x - 1) ^ 2 * (((n : ℝ) + 2) * x + n + 1) :=
        add_nonneg (mul_nonneg hx ih) (mul_nonneg (sq_nonneg _) (by positivity))
      _ = _ := by
        simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
        ring

/-- Reciprocal inequality for the maximum positive thermal slope. -/
theorem reverse_extremum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (n : ℝ) * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ n + 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      0 ≤ ((n : ℝ) * x ^ (n + 2) - ((n : ℝ) + 2) * x ^ n + 2) +
            (x - 1) ^ 2 * x ^ n * (((n : ℝ) + 1) * x + n + 2) :=
        add_nonneg ih (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hx _)) (by positivity))
      _ = _ := by
        simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
        ring

#print axioms forward_extremum
#print axioms reverse_extremum

/-- Clearing the forward maximum's denominator after writing the node as u*x. -/
theorem forward_node (n : ℕ) {u x : ℝ} (hx : 0 ≤ x)
    (hu : (n : ℝ) * u ^ (n + 2) = 2) :
    ((n : ℝ) + 2) * (u*x)^2 ≤ (n : ℝ) * u^2 * (1 + (u*x)^(n+2)) := by
  rw [mul_pow u x (n+2), mul_pow u x 2]
  have h := mul_nonneg (sq_nonneg u) (forward_extremum n hx)
  nlinarith only [h, congrArg (fun y : ℝ => u^2 * x^(n+2) * y) hu]

/-- Clearing the reverse slope denominator at the stationary root r. -/
theorem reverse_node (n : ℕ) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hroot : ((n : ℝ) + 2)*r^2 + 2*r^(n+2) = n) :
    ((n : ℝ) + 2) * (r*x)^n * (1 - (r*x)^2)
      ≤ 2*r^n*(1 + (r*x)^(n+2)) := by
  rw [mul_pow r x (n+2), mul_pow r x n, mul_pow r x 2]
  have h := mul_nonneg (pow_nonneg hr n) (reverse_extremum n hx)
  have hr' := congrArg (fun y : ℝ => r^n*x^(n+2)*y) hroot
  simp only [pow_add] at h hr' ⊢
  nlinarith only [h, hr']

#print axioms forward_node
#print axioms reverse_node

/-- The first 2*k geometric terms pair into the earlier odd clock shifts. -/
theorem clock_pairs (q : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (2*k), q^j) = (1+q) * ∑ j ∈ Finset.range k, q^(2*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [pow_succ]
    ring

theorem clock_pairs_le (q : ℝ) (hq : 0 ≤ q) (k n : ℕ) (hk : 2*k ≤ n) :
    (1+q) * (∑ j ∈ Finset.range k, q^(2*j)) ≤ ∑ j ∈ Finset.range n, q^j := by
  rw [← clock_pairs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun j _ _ => pow_nonneg hq j)

#print axioms clock_pairs
#print axioms clock_pairs_le

/-- A unit-interval bound with the finite geometric sum kept at its endpoint. -/
theorem one_clock_geometric (r : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    ((r : ℝ) + 1) * (1-x) * x^r ≤ 1 - x^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1 : x^(r+1) ≤ 1) (sub_nonneg.mpr hx1)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h1 h2 ⊢
    nlinarith only [h1, h2]

/-- A certificate on the unit interval extends to every finite-energy node. -/
theorem one_clock_support (r : ℕ) {x c e : ℝ} (hx : 0 ≤ x)
    (he : 0 ≤ e) (hce : c + e ≤ 1)
    (unit : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (1-y)*(y^r-c) ≤ e*(2-y)) :
    (x^(r+1)-c)*(1-x) + (c+e)*(1-x)^2 ≤ e := by
  have bound : (1-x)*(x^r-c) ≤ e*(2-x) := by
    by_cases h : x ≤ 1
    · exact unit x hx h
    · have h1 : 1 ≤ x := le_of_lt (lt_of_not_ge h)
      have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (one_le_pow₀ h1 : 1 ≤ x^r))
      have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hce)
      nlinarith only [h2, h3, he]
  have h := mul_le_mul_of_nonneg_left bound hx
  rw [pow_succ]
  nlinarith only [h]

#print axioms one_clock_geometric
#print axioms one_clock_support

/-- Full and dominant-minus-minority losses in units of the forward dominant loss.
    The mixed Gram entry is real after taking its real part. -/
theorem forward_loss_pair {r u mixed reverseFull reverseContrast : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hu : u ≤ r^2) (hgram : mixed^2 ≤ u) :
    (1-r)^2 - reverseFull ≤ 1 + u + 2*mixed - reverseFull ∧
    1-r^2 - reverseContrast ≤ 1-u-reverseContrast := by
  have hm : |mixed| ≤ r := by
    simpa [abs_of_nonneg hr] using (sq_le_sq.mp (hgram.trans hu))
  have hshift : 1-r ≤ 1+mixed := by linarith [(abs_le.mp hm).1]
  have hsquare := mul_self_le_mul_self (sub_nonneg.mpr hr1) hshift
  constructor <;> nlinarith

/-- The reflected one-clock square completion before the two spin products. -/
theorem reflected_full_decrease {L V K u v s mixed norm : ℝ}
    (hm : norm^2 = u) (hK : K^2 ≤ 2*L-1+s^2) (hV : u-v ≤ V)
    (hGram : -(K*norm) ≤ mixed) :
    (1-s^2)/2-u-v ≤ L+V+2*mixed := by
  nlinarith [sq_nonneg (K-2*norm)]

/-- A numerator lower bound and a regular absolute determinant upper bound
    give a Ward mass floor even when the determinant is exponentially small. -/
theorem regular_ward_quotient {p m k K numerator delta : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hk : 0 ≤ k) (hK : 0 < K)
    (hnum : k*p*m ≤ -numerator) (hdet : |delta| ≤ K*(p+m)) (hreg : delta ≠ 0) :
    k/(2*K)*min p m ≤ |numerator/delta| := by
  rw [abs_div, le_div_iff₀ (abs_pos.mpr hreg)]
  have hsum : min p m*(p+m) ≤ 2*p*m := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right p m) hp,
      mul_le_mul_of_nonneg_right (min_le_left p m) hm]
  have hpositive : 0 ≤ k/(2*K)*min p m :=
    mul_nonneg (by positivity) (le_min hp hm)
  calc
    k/(2*K)*min p m*|delta| ≤ k/(2*K)*min p m*(K*(p+m)) :=
      mul_le_mul_of_nonneg_left hdet hpositive
    _ = (k/(2*K)*(2*K))*(min p m*(p+m))/2 := by ring
    _ = (k/2)*(min p m*(p+m)) := by rw [div_mul_cancel₀ _ (by positivity : 2*K ≠ 0)]; ring
    _ ≤ (k/2)*(2*p*m) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = k*p*m := by ring
    _ ≤ -numerator := hnum
    _ ≤ |numerator| := neg_le_abs _

#print axioms forward_loss_pair
#print axioms reflected_full_decrease
#print axioms regular_ward_quotient

/-- A zero after positive reweighting bounds the original signed margin.
    The error covers the omitted tails in each comparison. -/
theorem signed_clock_zero_bound {lower upper plus minus error : ℝ}
    (forward : lower * plus ≤ upper * minus + error)
    (reverse : lower * minus ≤ upper * plus + error) :
    (upper + lower) * |plus - minus| ≤
      (upper - lower) * (plus + minus) + 2 * error := by
  rcases le_total minus plus with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [forward]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [reverse]

#print axioms signed_clock_zero_bound

/-- Absolute row bounds control all real weights in an independent pair of
    three-field histories, including weights of opposite signs. -/
theorem three_field_signed_product {d₁ d₂ d₃ a b c γ x y z : ℝ}
    (h₁ : d₁ + abs a + abs b ≤ -γ) (h₂ : d₂ + abs a + abs c ≤ -γ)
    (h₃ : d₃ + abs b + abs c ≤ -γ) :
    d₁*x^2 + d₂*y^2 + d₃*z^2 + 2*a*x*y + 2*b*x*z + 2*c*y*z ≤
      -γ*(x^2+y^2+z^2) := by
  have cross (p u v : ℝ) : 2*p*u*v ≤ abs p*(u^2+v^2) := by
    have huv : 2*abs u*abs v ≤ u^2+v^2 := by
      nlinarith [sq_nonneg (abs u-abs v), sq_abs u, sq_abs v]
    calc
      2*p*u*v ≤ 2*abs (p*u*v) := by linarith [le_abs_self (p*u*v)]
      _ = abs p*(2*abs u*abs v) := by rw [abs_mul, abs_mul]; ring
      _ ≤ abs p*(u^2+v^2) := mul_le_mul_of_nonneg_left huv (abs_nonneg p)
  linarith [cross a x y, cross b x z, cross c y z,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg y),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg z)]

/-- Single-history discrepancy implied by the period-42 rational enclosures.
    Here n is the Euclidean norm of the three normalized signed weights. -/
theorem period42_single_history_error {n error : ℝ} (hn : 0 ≤ n)
    (hnorm : 1 ≤ 3*n^2) (he : 0 ≤ error)
    (price : 1414/10^18*n^2 ≤ 3974/10^9*error*n + 4*error^2) :
    2/10^10 < error := by
  have hnorm' : (4:ℝ)/7 < n := by
    by_contra! h
    have hs := mul_self_le_mul_self hn h
    nlinarith
  by_contra! h
  have hsmall : error ≤ 7/(2*10^10)*n := by linarith
  have hs := mul_self_le_mul_self he hsmall
  have hl := mul_le_mul_of_nonneg_right hsmall hn
  nlinarith [sq_nonneg n]

/-- Finite negative Ward numerator from the normalized supercurrent slopes,
    with an explicit allowance for the reflected thermal arc. -/
theorem diagonal_ward_numerator {U s₁ s₂ c ρ v : ℝ}
    (hu : 0 ≤ U) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/400)
    (hv : v^2 ≤ 9/8*U) (hs : s₂ ≤ U+2*v+13/8*ρ)
    (hc : |c| ≤ U+ρ) (hcone : 1/10 ≤ s₂-|s₁|) :
    (-s₂*U-s₁*c)/2 ≤ -1/20480 := by
  have hmass : 1/512 ≤ U := by
    by_contra! h
    have hv' : v ≤ 3/64 := by
      by_contra! hg
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3/64) hg.le]
    linarith [abs_nonneg s₁]
  have hprod : -(s₁*c) ≤ (abs s₁) *(U+ρ) := calc
    -(s₁*c) ≤ |s₁*c| := neg_le_abs _
    _ = (abs s₁) * (abs c) := abs_mul _ _
    _ ≤ (abs s₁) *(U+ρ) := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hnoise : 2*ρ*v ≤ U/25+(225/8)*ρ^2 := by
    nlinarith [sq_nonneg (8*v-225*ρ)]
  have habs : |s₁| ≤ U+2*v+13/8*ρ-1/10 := by linarith
  nlinarith only [hprod, hmass, hu, hr, hnoise,
    mul_le_mul_of_nonneg_right hcone hu,
    mul_le_mul_of_nonneg_right habs hr,
    mul_le_mul_of_nonneg_right hr' hu,
    mul_le_mul_of_nonneg_right hr' hr]

/-- An affine lower bound on the thermal slope from a single earlier drop. -/
theorem earlier_drop_support {x : ℝ} (hx : 0 ≤ x) (hone : x ≤ 1) :
    13 / 36 * (x * (1-x)) - 11 / 162 ≤ 2*x^4*(1-x)/(1+x) := by
  apply (le_div_iff₀ (by linarith : 0 < 1+x)).2
  have certificate : 0 ≤ (3*x-1)^2 *
      (11+(1-x)*(72*x^2+48*x+11)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (by norm_num)
      (mul_nonneg (sub_nonneg.mpr hone) (by positivity)))
  nlinarith only [certificate]

/-- Two polynomial forms of the finite geometric-series inequalities. -/
private theorem drop_power (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (1+q)*(1-q^n) ≤ (n:ℝ)*(1-q)*(1+q^n) ∧
    0 ≤ 1-q^n-(n:ℝ)*q^n*(1-q) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    constructor
    · nlinarith only [ih.1, mul_nonneg (sub_nonneg.mpr hq') ih.2]
    · nlinarith only [ih.2, mul_nonneg
        (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg hq n))
        (sq_nonneg (1-q))]

/-- The original centered forward thermal kernel at four integer clock gaps. -/
theorem earlier_drop_kernel (h : ℕ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    13/36*(q^h*(1-q^h))-11/162 ≤ (q^h)^4*(h:ℝ)*(1-q^2)/(2*q) := by
  have hx := pow_nonneg hq.le h
  have hx' : q^h ≤ 1 := pow_le_one₀ hq.le hq'
  have step := (drop_power h hq.le hq').1
  have hp : 4*q*(1-q^h) ≤ (h:ℝ)*(1-q^2)*(1+q^h) := by
    nlinarith only [mul_le_mul_of_nonneg_left step (by linarith : 0 ≤ 1+q),
      mul_nonneg (sq_nonneg (1-q)) (sub_nonneg.mpr hx')]
  calc
    _ ≤ 2*(q^h)^4*(1-q^h)/(1+q^h) := earlier_drop_support hx hx'
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by linarith : 0 < 1+q^h) (by positivity : 0 < 2*q)).2
      nlinarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg hx 4)]

#print axioms earlier_drop_kernel
#print axioms earlier_drop_support

#print axioms diagonal_ward_numerator
#print axioms three_field_signed_product
#print axioms period42_single_history_error

end WilsonMajorana.ThermalMoments
