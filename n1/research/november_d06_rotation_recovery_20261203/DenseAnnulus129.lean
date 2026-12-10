import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06DenseAnnulus129

/-- Four link errors plus the actual magnetic plaquette chord. -/
theorem plaquetteChord (a b c d e : ℚ) :
    (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d), sq_nonneg (a-e),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (b-e), sq_nonneg (c-d),
    sq_nonneg (c-e), sq_nonneg (d-e)]

/-- The one-half price on each tree edge cancels; only the surface surplus remains. -/
theorem atlasCount (N : ℤ) :
    3*N^3-(N^3-1) - 2*(N-1)*N^2 = 2*N^2+1 ∧
    3*N^3 - (N^3-1) -3 = 2*N^3-2 := by
  constructor <;> ring

/-- Bound a positive-weight rare set by its positive exponential test; no commutation
or product law is assumed at the finite accounting step. -/
theorem tailTest {ι : Type*} (S : Finset ι) (p b : ι → ℚ) (r : ℚ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (h : ∀ i ∈ S, r ≤ b i) :
    r * (∑ i ∈ S, p i) ≤ ∑ i ∈ S, b i * p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (h i hi) (hp i hi))

/-- Surjective sign translations force a uniform measured law. -/
theorem fullSignOrbitUniform {G : Type*} [AddGroup G] [Fintype G] (p : G → ℚ)
    (inv : ∀ x a, p (x+a) = p x) (norm : ∑ x, p x = 1) (g : G) :
    (Fintype.card G : ℚ) * p g = 1 := by
  have eq (x : G) : p x = p g := by
    simpa using inv g (-g+x)
  calc
    (Fintype.card G : ℚ) * p g = ∑ _x : G, p g := by simp
    _ = ∑ x : G, p x := Finset.sum_congr rfl (fun x _ => (eq x).symm)
    _ = 1 := norm

/-- An observed Hamming-ball probability itself distinguishes the states. -/
theorem separatedLaws (a b u v : ℚ) (ha : 1-u ≤ a) (hb : b ≤ v) :
    1-u-v ≤ a-b := by linarith

/-- Two directions of a two-cycle count as two directed pairs, not two independent tests. -/
theorem freeMatchingQuota (pairs tree picked : ℤ)
    (greedy : pairs-2*tree ≤ 3*picked) : pairs ≤ 2*tree+3*picked := by linarith

/-- Product of noncommuting contractions: this estimates the amplitude error,
not the probability of a joint event. -/
theorem successiveContractions {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P T : E →L[ℝ] E) (contract : ∀ z, ‖P z‖ ≤ ‖z‖) (x : E) :
    ‖x - P (T x)‖ ≤ ‖x-P x‖ + ‖x-T x‖ := by
  calc
    ‖x-P (T x)‖ ≤ ‖x-P x‖ + ‖P x-P (T x)‖ := by
      simpa only [dist_eq_norm] using dist_triangle x (P x) (P (T x))
    _ = ‖x-P x‖ + ‖P (x-T x)‖ := by rw [map_sub]
    _ ≤ ‖x-P x‖ + ‖x-T x‖ := add_le_add_right (contract _) _

/-- Squared two-stage missed amplitudes cost at most three times the sum of
the original tail prices. -/
theorem twoStagePrice (a b : ℚ) :
    b^2 + (a+b)^2 ≤ 3*(a^2+b^2) := by nlinarith [sq_nonneg (a-b), sq_nonneg a]

/-- A measured entropy defect from J uniform bits costs only the signed-plaquette
entropy already present in the input; this is scalar bookkeeping, not data processing. -/
theorem coherenceCost (J h logTwo observed rel : ℚ)
    (hObs : observed ≤ J*h) (hRel : J*logTwo - observed ≤ rel) :
    J*(logTwo-h) ≤ rel := by linarith

#print axioms plaquetteChord
#print axioms atlasCount
#print axioms tailTest
#print axioms fullSignOrbitUniform
#print axioms separatedLaws
#print axioms freeMatchingQuota
#print axioms successiveContractions
#print axioms twoStagePrice
#print axioms coherenceCost
end D06DenseAnnulus129
