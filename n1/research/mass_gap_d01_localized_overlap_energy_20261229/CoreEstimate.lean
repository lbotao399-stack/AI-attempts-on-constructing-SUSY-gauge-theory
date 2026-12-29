import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Real inequalities after the chiral spin and energy identities in
threshold.md and marked.md. These lemmas do not assume a score or
identify a numerical fixture with the lattice integral.
-/

namespace OverlapCore

/-- Bound on the squared spin-color expectations in Schmidt coordinates. -/
theorem spin_intensity {p a b c : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1 + 2*p*(1-p) - p^2*a - (1-p)^2*b - 2*p*(1-p)*c ≤ 3/2 := by
  have u := mul_nonneg (sq_nonneg p) ha
  have v := mul_nonneg (sq_nonneg (1-p)) hb
  have w := mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1)) hc
  nlinarith [sq_nonneg (p - 1/2)]

/-- Refined pointwise estimate with a nonzero complementary piece.
The bound a*b + c*d is Cauchy in the two projected subspaces. -/
theorem projected_direction {a b c d g : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (pa : a^2 = 3/4) (pc : c^2 = 1/4) (hg : g ≤ a*b + c*d) :
    g ≤ Real.sqrt 3/2 * b + d/2 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : a ≤ Real.sqrt 3 / 2 := by
    nlinarith [Real.sqrt_nonneg 3]
  have h2 : c ≤ 1/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 hb, mul_le_mul_of_nonneg_right h2 hd]

/-- The limiting inequalities, after division by h^2. Here S is
the Sobolev constant, x the normalized kinetic energy, f the norm of
one curvature projection and P the square of pi. -/
theorem one_duality {S x f P : ℝ}
    (s0 : 0 ≤ S) (hs : S^2 = 64*P/6)
    (hk : S ≤ 3/4 * x) (hw : x ≤ Real.sqrt 3 * f) :
    512 * P / 81 ≤ f^2 := by
  have h : S ≤ 3/4 * (Real.sqrt 3 * f) := by linarith
  have h' := mul_self_le_mul_self s0 h
  have sq3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq, ← sq, mul_pow, mul_pow, sq3] at h'
  linarith

theorem same_faces {P f g E : ℝ}
    (hp : 512 * P / 81 ≤ f^2) (hm : 512 * P / 81 ≤ g^2)
    (horth : f^2 + g^2 = 8 * E) : 128 * P / 81 ≤ E := by
  linarith

/-- Discard the clipped action before reserving the marked term. -/
theorem strong_residual {b t r : ℝ}
    (hb : b ≤ 1/8) (ht : 0 ≤ t) (hr : 8*t ≤ r) :
    (15/16 + 1/32) * (r^2/2) ≤ r^2/2 - b*t*r := by
  have hr0 : 0 ≤ r := by linarith
  have h1 := mul_le_mul_of_nonneg_right hb (mul_nonneg ht hr0)
  have h2 := mul_le_mul_of_nonneg_right hr hr0
  linarith

/-- Uniform strictly positive slack at both tests. -/
theorem reserve {j : ℝ} (hj : 0 < j) :
    17*j/8 < (15/16) * 3 * (62*j/81) ∧ 62*j/81 < 64*j/81 := by
  constructor <;> linarith

/-- One use of Cauchy for the two positive occupancy rosters. -/
theorem two_factors {U V A B t : ℝ}
    (hV : 0 ≤ V)
    (hs : t^2 ≤ U * V) (hu : U ≤ A^2) (hv : V ≤ B^2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) : t ≤ A * B := by
  have h : t^2 ≤ (A*B)^2 := by
    rw [mul_pow]
    exact hs.trans (mul_le_mul hu hv hV (sq_nonneg A))
  nlinarith [mul_nonneg ha hb]

/-- Weighted Cauchy after retaining the masks and the original divisor.
This is the finite sum step, and imposes no disjointness of supports. -/
theorem weighted_rosters {ι : Type*} (s : Finset ι) (w u v z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hz : ∀ i ∈ s, |z i| ≤ w i * Real.sqrt (u i * v i)) :
    (∑ i ∈ s, |z i|) ≤ Real.sqrt (∑ i ∈ s, w i * u i) *
        Real.sqrt (∑ i ∈ s, w i * v i) := by
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le s
    (fun i => mul_nonneg (hw i) (hu i)) (fun i => mul_nonneg (hw i) (hv i)))
  refine Finset.sum_le_sum fun i hi => (hz i hi).trans_eq ?_
  rw [← Real.sqrt_mul (mul_nonneg (hw i) (hu i)),
      show w i * u i * (w i * v i) = (w i)^2 * (u i * v i) by ring,
      Real.sqrt_mul (sq_nonneg (w i)), Real.sqrt_sq (hw i)]

#print axioms OverlapCore.spin_intensity
#print axioms OverlapCore.projected_direction
#print axioms OverlapCore.one_duality
#print axioms OverlapCore.same_faces
#print axioms OverlapCore.strong_residual
#print axioms OverlapCore.reserve
#print axioms OverlapCore.two_factors
#print axioms OverlapCore.weighted_rosters

end OverlapCore
