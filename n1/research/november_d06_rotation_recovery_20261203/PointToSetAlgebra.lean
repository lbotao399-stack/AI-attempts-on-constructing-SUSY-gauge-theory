import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Downstream finite and real algebra only. Spectral interlacing, the entropy chain
rule, Gibbs locality and source estimates are inputs, not proved by these lemmas. -/
namespace D06R88
open Finset
open scoped BigOperators

/-- The two summands in Q-Q_cut have rank at most rank(D-D_cut). -/
theorem gramRankBudget {q s₁ s₂ k : ℕ} (h : q ≤ s₁+s₂) (a : s₁ ≤ k) (b : s₂ ≤ k) :
    q ≤ 2*k := by omega

/-- Discrete layer cake: a trace discrepancy is bounded by the CDF discrepancy
times the variation. Assumes a common ordered eigenvalue grid and its CDF bound. -/
theorem layers {ι : Type*} (s : Finset ι) (step count : ι → ℝ) (rk : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ step i) (bound : ∀ i ∈ s, |count i| ≤ rk) :
    |∑ i ∈ s, step i * count i| ≤ (∑ i ∈ s, step i) * rk := by
  calc
    _ ≤ ∑ i ∈ s, |step i * count i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, step i * rk := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (pos i hi)]
      exact mul_le_mul_of_nonneg_left (bound i hi) (pos i hi)
    _ = _ := by rw [Finset.sum_mul]

/-- Disintegrated KL = conditional MI + three nonnegative marginal penalties. -/
theorem conditionalMIle {d i u v w : ℝ} (chain : d = i + u + v + w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) : i ≤ d := by linarith

theorem pointToSetBudget {v B kl edge eps : ℝ} (hB : 0 ≤ B)
    (h : v ≤ 4*B*(kl+eps)) (hkl : kl ≤ edge) : v ≤ 4*B*(edge+eps) := by
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- Area / volume, with the core-volume factor kept outside the entropy bound. -/
theorem areaToVolume {v b C : ℝ} (hb : 0 < b) (h : b^4*v ≤ C*b^3) : v ≤ C/b := by
  apply (le_div_iff₀ hb).2
  have h3 := pow_pos hb 3
  apply (le_of_mul_le_mul_left ?_ h3)
  calc b^3*(v*b) = b^4*v := by ring
       _ ≤ C*b^3 := h
       _ = b^3*C := by ring

/-- Projection onto a smaller exterior cannot cost more squared norm. -/
theorem projectedVariance {small big diff : ℝ} (orth : big = small+diff)
    (sq : 0 ≤ diff) : small ≤ big := by linarith

/-- Two projections, each bounded in variance by F, give covariance at most F,
not merely sqrt(F). -/
theorem twoCube {c vx vy F : ℝ} (cs : c^2 ≤ vx*vy) (hx : vx ≤ F)
    (hy : vy ≤ F) (hx0 : 0 ≤ vx) (hy0 : 0 ≤ vy) : |c| ≤ F := by
  have hxy := mul_le_mul hx hy hy0 (hx0.trans hx)
  have hF : 0 ≤ F := hx0.trans hx
  have ht : |c|^2 ≤ F^2 := by simpa [sq_abs, pow_two] using cs.trans hxy
  nlinarith [abs_nonneg c]

/-- Test Bessel against its own finite far coefficient vector. -/
theorem farBessel {S M v : ℝ} (hs : 0 ≤ S) (hMv : 0 ≤ M*v)
    (h : S^2 ≤ (M*v)*S) : S ≤ M*v := by
  rcases eq_or_lt_of_le hs with h0|hp
  · linarith
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hp

/-- Finite direct integral of source bounds for one deterministic test. -/
theorem mixedSource {ι : Type*} (s : Finset ι) (w A M : ι → ℝ) (norm2 : ℝ)
    (p : ∀ i ∈ s, 0 ≤ w i) (bound : ∀ i ∈ s, A i ≤ M i * norm2) :
    ∑ i ∈ s, w i*A i ≤ (∑ i ∈ s, w i*M i)*norm2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (bound i hi) (p i hi)

/-- Atomwise density factorization when the reference obeys X ⟂ Y given B.
Taking the actual-law expectation of its logarithm gives the KL budget. -/
theorem markovReferenceRatio {p b bx byy qb qbx qby : ℝ}
    (hb : b ≠ 0) (hx : bx ≠ 0) (hy : byy ≠ 0)
    (hq : qb ≠ 0) (hqx : qbx ≠ 0) (hqy : qby ≠ 0) :
    p / (qbx*qby/qb) =
      (p*b/(bx*byy)) * (b/qb) * ((bx/b)/(qbx/qb)) * ((byy/b)/(qby/qb)) := by
  field_simp

/-- Pythagoras for a single conditional-projection fibre: g is constant there
and the finer residual has weighted mean zero. -/
theorem fibrePythagoras {ι : Type*} (s : Finset ι) (w h : ι → ℝ) (g : ℝ)
    (meanZero : ∑ i ∈ s, w i * (h i-g) = 0) :
    (∑ i ∈ s, w i * (h i)^2) =
       (∑ i ∈ s, w i * g^2) + (∑ i ∈ s, w i*(h i-g)^2) := by
  have hsum : (∑ i ∈ s, w i * (h i-g) * (2*g)) = 0 := by
    rw [← Finset.sum_mul, meanZero, zero_mul]
  calc
    _ = ∑ i ∈ s, ((w i*g^2 + w i*(h i-g)^2) + w i*(h i-g)*(2*g)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, add_zero]

#print axioms markovReferenceRatio
#print axioms fibrePythagoras
#print axioms gramRankBudget
#print axioms layers
#print axioms conditionalMIle
#print axioms pointToSetBudget
#print axioms areaToVolume
#print axioms projectedVariance
#print axioms twoCube
#print axioms farBessel
#print axioms mixedSource
end D06R88
