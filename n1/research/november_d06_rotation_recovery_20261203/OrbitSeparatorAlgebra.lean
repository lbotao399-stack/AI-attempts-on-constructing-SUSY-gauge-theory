import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite algebra only. No statement below assumes or establishes the analytic
posterior estimates, Wilson-source mixing, or a rotation-invariant limit. -/
namespace OrbitSeparatorAlgebra

-- Exact one-end cancellation after integration in one independent coordinate.
theorem centered_leaf {ι : Type*} (s : Finset ι) (k : ι → ℝ) (w : ℝ)
    (hz : ∑ i ∈ s, k i = 0) : ∑ i ∈ s, w * k i = 0 := by
  rw [← Finset.mul_sum, hz, mul_zero]

-- Three nonempty leafless replicas, with only twice/thrice-used edges retained.
theorem three_replica_degree (s₁ s₂ s₃ d₂ d₃ : ℕ)
    (a : 4 ≤ s₁) (b : 4 ≤ s₂) (c : 4 ≤ s₃)
    (h : s₁+s₂+s₃ = 2*d₂+3*d₃) :
    max (2*(d₂+d₃)) 12 ≤ s₁+s₂+s₃ := by
  apply max_le <;> omega

-- Expansion pays the *signed* cubic separately, not an absolute third moment.
theorem reciprocal (d : ℝ) (h : 1+d ≠ 0) :
    1/(1+d) = 1-d+d^2/(1+d) := by field_simp; ring

theorem good_quadratic (d z : ℝ) (hd : (1:ℝ)/2 ≤ 1+d) :
    z^2*d^2/(1+d) ≤ 2*z^2*d^2 := by
  have hp : 0 < 1+d := by linarith
  apply (div_le_iff₀ hp).2
  have hh : 0 ≤ z^2*d^2*(1+2*d) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
  linarith [show 2*z^2*d^2*(1+d)-z^2*d^2 = z^2*d^2*(1+2*d) by ring]

-- Three Haar quaternion second moments, one for each free edge.
theorem cycle_tensor_factor : ((1:ℚ)/4)^3 = 1/64 := by norm_num

-- If m2=E_lambda[(M'/M)^2] has leading coefficient 1/4 per t, the
-- observed Gram amplitude 4*m2^4 has leading coefficient 1/64.
theorem gram_coefficient (t : ℝ) : 4*(t/4)^4 = t^4/64 := by ring

-- Elementary exact exponent accounting. e is the positive factor a^epsilon;
-- an identity with eta=a*e doesn't assert an estimate on arbitrary eta.
theorem remainder_price (a M eta e : ℝ) (ha : a ≠ 0) (h : eta=a*e) :
    M*eta^2/a^2 = M*e^2 := by rw [h]; field_simp

theorem connected_price (a M v t : ℝ) :
    M*v*t^6/a^2 = (M/a^2)*(v*t^4)*t^2 := by ring

theorem curvature_price (a M v t β e : ℝ) (ha : a ≠ 0) (hb : β ≠ 0)
    (h : M*v*t^4 = a^2*β^2*e) :
    M*v*t^4/β^2/a^2 = e := by rw [h]; field_simp

theorem mesoscopic_price (a ell M : ℝ) (ha : a ≠ 0) :
    M*(a*ell)^4/a^2 = M*a^2*ell^4 := by field_simp

-- Geometric union estimate for a 4-axis grid (a link is counted once per axis
-- upper bound; four stored orientations per lattice site).
theorem four_axis_count (N w planes : ℕ) :
    4*(4*(w*planes*N^3))=16*w*planes*N^3 := by ring

-- A complete reader of diameter R cannot meet two interiors with a wider gap.
theorem separated_reader (x y kr ks R : ℤ)
    (h₁ : x ≤ kr) (h₂ : ks ≤ y) (h₃ : R < ks-kr) :
    R < y-x := by omega

-- General even-replica support price. Each nonempty leafless replica has
-- at least four edges; each surviving union edge occurs at least twice.
theorem even_replica_degree (p k n : ℕ) (h₁ : 2*k ≤ n)
    (h₂ : 4*(2*p) ≤ n) : max (2*k) (8*p) ≤ n := by omega

theorem small_component_price (s t : ℝ) (c p : ℕ)
    (hs : 1 ≤ s) (ht : 0 ≤ t) (hc : c ≤ p) :
    s^c * t^(4*p) ≤ (s*t^4)^p := by
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs hc) (pow_nonneg ht _)

theorem long_component_price (s t : ℝ) (k c : ℕ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hk : 4*c ≤ k) :
    s^c * t^k ≤ (s*t^4)^c := by
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht₁ hk) (pow_nonneg hs _)

-- Weighted finite projection inequality from the nonnegative residual
-- square identity (the Bessel/projection identity is an explicit premise).
theorem weighted_bessel {ι : Type*} (s : Finset ι)
    (coeff w : ι → ℝ) (energy residual M : ℝ)
    (hres : 0 ≤ residual) (hM : 0 ≤ M)
    (hw : ∀ i ∈ s, w i ≤ M)
    (hproj : (∑ i ∈ s, coeff i^2)+residual=energy) :
    ∑ i ∈ s, w i * coeff i^2 ≤ M*energy := by
  calc
    _ ≤ ∑ i ∈ s, M * coeff i^2 := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
    _ = M*(∑ i ∈ s, coeff i^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hM

-- On the actual joint calendar a P = 1/36, not a fixed-P convention.
theorem joint_good_price (a P z : ℝ) (ha : a ≠ 0) (hP : P ≠ 0)
    (h : a*P = 1/36) : (1/P^4)*z/a^2 = 36^4*a^2*z := by
  have h1 : 1/P=36*a := by
    apply (div_eq_iff hP).2
    linarith [show 36*a*P=36*(a*P) by ring]
  calc
    _ = (1/P)^4*z/a^2 := by ring
    _ = _ := by rw [h1]; field_simp

-- Exact sample of the arbitrary pδ>2 bad-event price: δ=1/2,p=6.
theorem joint_bad_price (a z : ℝ) (ha : a ≠ 0) (h : z^2=a) :
    z^6/a^2=a := by
  rw [show z^6=(z^2)^3 by ring, h]
  field_simp

theorem Fourier_trace_price {ι : Type*} (s : Finset ι)
    (b c : ι → ℝ) (U : ℝ) (hb : ∀ i ∈ s, b i ≤ U)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∑ i ∈ s, b i*c i ≤ U*(∑ i ∈ s, c i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hb i hi) (hc i hi)

end OrbitSeparatorAlgebra

#print axioms OrbitSeparatorAlgebra.centered_leaf
#print axioms OrbitSeparatorAlgebra.three_replica_degree
#print axioms OrbitSeparatorAlgebra.reciprocal
#print axioms OrbitSeparatorAlgebra.good_quadratic
#print axioms OrbitSeparatorAlgebra.cycle_tensor_factor
#print axioms OrbitSeparatorAlgebra.gram_coefficient
#print axioms OrbitSeparatorAlgebra.remainder_price
#print axioms OrbitSeparatorAlgebra.connected_price
#print axioms OrbitSeparatorAlgebra.curvature_price
#print axioms OrbitSeparatorAlgebra.mesoscopic_price
#print axioms OrbitSeparatorAlgebra.four_axis_count
#print axioms OrbitSeparatorAlgebra.separated_reader

#print axioms OrbitSeparatorAlgebra.even_replica_degree
#print axioms OrbitSeparatorAlgebra.small_component_price
#print axioms OrbitSeparatorAlgebra.long_component_price
#print axioms OrbitSeparatorAlgebra.weighted_bessel
#print axioms OrbitSeparatorAlgebra.joint_good_price
#print axioms OrbitSeparatorAlgebra.joint_bad_price
#print axioms OrbitSeparatorAlgebra.Fourier_trace_price
