import XuGap.Sprint19JointEntropy
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# From marginal spectral bounds to a dimension-free entropy estimate

The only two spectral inputs are on the *covariance block*. The inverse
precision, its coercivity and its perturbation estimate are derived.
-/

noncomputable section
namespace XuGap.Sprint19
open Matrix
open scoped Matrix

variable {I : Type*} [Fintype I]

def frobSq (M : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, (M i j) ^ 2

theorem frobSq_transpose (M : Matrix I I ℝ) : frobSq Mᵀ = frobSq M := by
  unfold frobSq
  simp only [transpose_apply]
  exact Finset.sum_comm

theorem dot_nonneg (x : I → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The spectral interval is [1/k, u]. Neither endpoint depends on the
number of selected real coordinates. -/
structure Band (C : Matrix I I ℝ) (k u : ℝ) : Prop where
  kpos : 0 < k
  upos : 0 < u
  symm : Cᵀ = C
  floor : ∀ x : I → ℝ, x ⬝ᵥ x ≤ k * (x ⬝ᵥ C *ᵥ x)
  ceiling : ∀ x : I → ℝ, x ⬝ᵥ C *ᵥ x ≤ u * (x ⬝ᵥ x)

namespace Band
variable {C : Matrix I I ℝ} {k u : ℝ} (h : Band C k u)
include h

theorem nonneg (x : I → ℝ) : 0 ≤ x ⬝ᵥ C *ᵥ x :=
  nonneg_of_mul_nonneg_right ((dot_nonneg _).trans (h.floor x)) h.kpos

variable [DecidableEq I]

theorem unit_det : IsUnit C.det := by
  apply (isUnit_iff_isUnit_det C).mp
  apply mulVec_injective_iff_isUnit.mp
  intro x y e
  have r := h.floor (x - y)
  rw [mulVec_sub, e, sub_self, dotProduct_zero, mul_zero] at r
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (le_antisymm r (dot_nonneg _)))

theorem inverse_lower (v : I → ℝ) : 1 / u * (v ⬝ᵥ v) ≤ v ⬝ᵥ C⁻¹ *ᵥ v := by
  have hu := h.upos
  have e : (C⁻¹ *ᵥ v) ⬝ᵥ C *ᵥ v = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.symm, mulVec_mulVec,
      mul_nonsing_inv C h.unit_det, one_mulVec]
  have r := h.nonneg (v - u • (C⁻¹ *ᵥ v))
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec, mul_nonsing_inv C h.unit_det, one_mulVec,
    sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, e, dotProduct_comm (C⁻¹ *ᵥ v) v] at r
  simp only [smul_eq_mul] at r
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hu]
  apply le_of_mul_le_mul_left _ hu
  linarith only [h.ceiling v, r]

/-- Assemble the normalized chart from only the two-sided covariance bounds. -/
def chart (m : I → ℝ) : Chart I where
  C := C
  Q := C⁻¹
  m := m
  symm := h.symm
  qsymm := by rw [transpose_nonsing_inv, h.symm]
  left := nonsing_inv_mul _ h.unit_det
  right := mul_nonsing_inv _ h.unit_det
  lower := ⟨1 / u, one_div_pos.mpr h.upos, h.inverse_lower⟩

end Band

theorem pairing_bound {M N : Matrix I I ℝ} {r : ℝ} (hr : 0 < r)
    (h : frobSq M ≤ r ^ 2 * frobSq N) : pairing M N ≤ r * frobSq N := by
  have e : 0 ≤ frobSq M - 2 * r * pairing M N + r ^ 2 * frobSq N := by
    unfold frobSq pairing
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    linarith only [sq_nonneg (M i j - r * N i j)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [e, h]

namespace Chart
variable [DecidableEq I] {A P : Chart I} {k u : ℝ}

theorem precision_bound (h : Band A.C k u) (v : I → ℝ) :
    v ⬝ᵥ A.Q *ᵥ v ≤ k * (v ⬝ᵥ v) ∧
    (A.Q *ᵥ v) ⬝ᵥ (A.Q *ᵥ v) ≤ k ^ 2 * (v ⬝ᵥ v) := by
  have hk := h.kpos
  have e := h.floor (A.Q *ᵥ v)
  rw [mulVec_mulVec, A.right, one_mulVec, dotProduct_comm (A.Q *ᵥ v) v] at e
  have r := dot_nonneg (A.Q *ᵥ v - k • v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, dotProduct_comm (A.Q *ᵥ v) v] at r
  simp only [smul_eq_mul] at r
  constructor
  · apply le_of_mul_le_mul_left _ hk
    linarith only [e, r]
  · linarith only [e, r]

theorem precision_left (h : Band A.C k u) (M : Matrix I I ℝ) :
    frobSq (A.Q * M) ≤ k ^ 2 * frobSq M := by
  unfold frobSq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => M i j ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have e := (precision_bound (A := A) h (Mᵀ j)).2
  simpa only [dotProduct, mulVec, transpose_apply, Matrix.mul_apply, sq] using e

theorem precision_right (h : Band A.C k u) (M : Matrix I I ℝ) :
    frobSq (M * A.Q) ≤ k ^ 2 * frobSq M := by
  rw [← frobSq_transpose, transpose_mul, A.qsymm]
  exact (precision_left (A := A) h Mᵀ).trans_eq (by rw [frobSq_transpose])

theorem marginal_resolvent (A P : Chart I) : P.Q - A.Q = P.Q * (A.C - P.C) * A.Q := by
  rw [mul_sub, sub_mul, Matrix.mul_assoc, A.right, P.left, Matrix.mul_one, Matrix.one_mul]

theorem divergence_le (hA : Band A.C k u) (hP : Band P.C k u) {a : ℝ} (ha : 0 < a) :
    A.divergence P a ≤ k ^ 2 * frobSq (A.C - P.C) / 2 +
      a * k * ∑ i, (A.m i - P.m i) ^ 2 := by
  have hcov : pairing (P.Q - A.Q) (A.C - P.C) ≤ k ^ 2 * frobSq (A.C - P.C) := by
    apply pairing_bound (pow_pos hA.kpos 2)
    rw [marginal_resolvent, sq (k ^ 2), mul_assoc (k ^ 2)]
    exact (precision_right (A := A) hA _).trans
      (mul_le_mul_of_nonneg_left (precision_left (A := P) hP _) (sq_nonneg _))
  have hmean := add_le_add (precision_bound (A := P) hP (A.m - P.m)).1
    (precision_bound (A := A) hA (A.m - P.m)).1
  have hs : (A.m - P.m) ⬝ᵥ (A.m - P.m) = ∑ i, (A.m i - P.m i) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, sq]
  rw [hs] at hmean
  unfold divergence
  linarith only [hcov, mul_le_mul_of_nonneg_left hmean ha.le]

end Chart
end XuGap.Sprint19

#print axioms XuGap.Sprint19.frobSq_transpose
#print axioms XuGap.Sprint19.dot_nonneg
#print axioms XuGap.Sprint19.Band.nonneg
#print axioms XuGap.Sprint19.Band.unit_det
#print axioms XuGap.Sprint19.Band.inverse_lower
#print axioms XuGap.Sprint19.Band.chart
#print axioms XuGap.Sprint19.pairing_bound
#print axioms XuGap.Sprint19.Chart.precision_bound
#print axioms XuGap.Sprint19.Chart.precision_left
#print axioms XuGap.Sprint19.Chart.precision_right
#print axioms XuGap.Sprint19.Chart.marginal_resolvent
#print axioms XuGap.Sprint19.Chart.divergence_le
