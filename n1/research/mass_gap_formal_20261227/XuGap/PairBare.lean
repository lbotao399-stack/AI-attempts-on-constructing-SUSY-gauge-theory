import XuGap.MarkedHaar

/-!
# Bare coefficient of the two positive test profiles

The finite scale factor uses exactly the product over levels below N.
This proves the scaling of the actual finite Haar integral. Identification
of the reference transport with this scalar is a separate RG task.
-/

noncomputable section
open MeasureTheory
namespace XuGap

def pairBareFactor (N : ℕ) (a h L : ℝ) (lam : ℕ → ℝ) : ℝ :=
  a ^ 4 / h ^ 2 * (L ^ (3*N) / ∏ j ∈ Finset.range N, lam j)

theorem pairBareFactor_pos {N : ℕ} {a h L : ℝ} {lam : ℕ → ℝ} (ha : 0 < a)
    (hh : 0 < h) (hl : 0 < L) (hm : ∀ j < N, 0 < lam j) :
    0 < pairBareFactor N a h L lam :=
  mul_pos (div_pos (pow_pos ha _) (pow_pos hh _))
    (div_pos (pow_pos hl _) (Finset.prod_pos fun j hj => hm j (Finset.mem_range.mp hj)))

variable {n : ℕ} {f g : BoxSite n → ℝ}

theorem plusTests.scale (hf : plusTests f g) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    plusTests (r • f) (s • g) where
  left x := mul_nonneg hr (hf.left x)
  right x := mul_nonneg hs (hf.right x)
  apart x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, hf.apart, mul_zero]

variable [NeZero n]

theorem plusPairValue_scale (D : CBlock (FullSlot n)) (r s : ℝ) :
    plusPairValue D (r • f) (s • g) = r*s * plusPairValue D f g := by
  simp only [plusPairValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable (b : PairBoundary) (β r s : ℝ)

theorem PairBoundary.mark_scale (U : BoxGauge n) :
    b.mark β (r • f) (s • g) U = r*s * b.mark β f g U := by
  rw [mark, mark, plusPairValue_scale, mul_left_comm]

theorem PairBoundary.numerator_scale :
    b.numerator β (r • f) (s • g) = r*s * b.numerator β f g := by
  simp only [numerator, mark_scale, integral_const_mul]

theorem PairBoundary.mean_scale :
    b.pairMean β (r • f) (s • g) = r*s * b.pairMean β f g := by
  rw [pairMean, pairMean, numerator_scale, mul_div_assoc]

theorem PairBoundary.mean_bare (N : ℕ) (a h L : ℝ) (lam : ℕ → ℝ) :
    let k := pairBareFactor N a h L lam
    b.pairMean β (k • f) (k • g) = k^2 * b.pairMean β f g := by
  dsimp
  rw [mean_scale, sq]

end XuGap

#print axioms XuGap.pairBareFactor_pos
#print axioms XuGap.plusTests.scale
#print axioms XuGap.plusPairValue_scale
#print axioms XuGap.PairBoundary.mark_scale
#print axioms XuGap.PairBoundary.numerator_scale
#print axioms XuGap.PairBoundary.mean_scale
#print axioms XuGap.PairBoundary.mean_bare
