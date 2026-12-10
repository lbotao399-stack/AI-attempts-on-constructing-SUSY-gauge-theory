import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! R113 finite bookkeeping. The actual Haar divergence, R95 estimate, norm
interpolation, and source comparison are proofs in residual_candidate113.md,
not additional assumptions about the Wilson theory in Lean. -/
namespace D06.R113Residual
open scoped BigOperators

/-- Exact product-rule score plus explicit residual split, using b*β=sqrtβ. -/
theorem quadratic_score_split (u v p beta b root xe xf dh drift : ℝ)
    (hb : b * beta = root) :
    u*v - 4*p =
      (-4*b * (xf + v*(dh - beta*xe + drift))) +
      (v*(u - 4*root*xe) + 4*(b*xf-p) + 4*b*v*(dh+drift)) := by
  rw [← hb]
  ring

/-- Remove both genuinely exterior scores from the same finite pair. -/
theorem double_score_remove {ι : Type*} [Fintype ι]
    (w sx sy rx ry tx ty : ι → ℝ)
    (hx : ∀ i, tx i = sx i + rx i)
    (hy : ∀ i, ty i = sy i + ry i)
    (hxo : ∑ i, w i * sx i * ty i = 0)
    (hyo : ∑ i, w i * rx i * sy i = 0) :
    (∑ i, w i * tx i * ty i) = ∑ i, w i * rx i * ry i := by
  classical
  calc
    (∑ i, w i * tx i * ty i) =
        ∑ i, (w i * sx i * ty i + w i * rx i * ty i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hx i]
          ring
    _ = ∑ i, w i * rx i * ty i := by
      rw [Finset.sum_add_distrib, hxo, zero_add]
    _ = ∑ i, (w i * rx i * sy i + w i * rx i * ry i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hy i]
          ring
    _ = _ := by rw [Finset.sum_add_distrib, hyo, zero_add]

/-- One genuine exterior score removed with a different remote mark. -/
theorem mixed_score_remove {ι : Type*} [Fintype ι]
    (w e sy ry ty : ι → ℝ)
    (hy : ∀ i, ty i = sy i + ry i)
    (hyo : ∑ i, w i * e i * sy i = 0) :
    (∑ i, w i * e i * ty i) = ∑ i, w i * e i * ry i := by
  classical
  calc
    (∑ i, w i * e i * ty i) = ∑ i, (w i * e i * sy i + w i * e i * ry i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hy i]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hyo, zero_add]

/-- Pointwise power accounting for the interpolation estimate. -/
theorem interpolation_exponent (s M : ℝ) :
    -(s/16) + M*(1-s/2) = -(1/8) + (M+1/8)*(1-s/2) := by ring

theorem double_rate_exponent (η : ℝ) :
    (-1/8+η/2) + (-1/8+η/2) = -1/4+η := by ring

theorem mixed_rate_exponent (η : ℝ) :
    (-11/20) + (-1/8+η) = -27/40+η := by ring

/-- A normalized nonnegative soft kernel only pays the near set's cardinality
and the far additive floor. No decay or spectral gap is inferred. -/
theorem near_far_weighted {ι : Type*} [DecidableEq ι]
    (s u : Finset ι) (a f : ι → ℝ) (A B err : ℝ)
    (hs : s ⊆ u) (ha : ∀ i ∈ u, 0 ≤ a i)
    (hA : ∀ i ∈ s, a i ≤ A) (hf : ∀ i ∈ s, f i ≤ B) (hB : 0 ≤ B)
    (he : ∀ i ∈ u \ s, f i ≤ err) (herr : 0 ≤ err)
    (hn : ∑ i ∈ u, a i = 1) :
    (∑ i ∈ u, a i * f i) ≤ (s.card : ℝ)*A*B + err := by
  classical
  have hspl := Finset.sum_sdiff hs (f := fun i => a i * f i)
  have hnear : (∑ i ∈ s, a i * f i) ≤ (s.card : ℝ)*A*B := by
    calc
      (∑ i ∈ s, a i * f i) ≤ ∑ i ∈ s, A*B :=
        Finset.sum_le_sum fun i hi =>
          (mul_le_mul_of_nonneg_left (hf i hi) (ha i (hs hi))).trans
            (mul_le_mul_of_nonneg_right (hA i hi) hB)
      _ = _ := by simp [mul_assoc]
  have hwt : (∑ i ∈ u \ s, a i) ≤ 1 := by
    rw [← hn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun i hi _ => ha i hi)
  have hfar : (∑ i ∈ u \ s, a i * f i) ≤ err := by
    calc
      (∑ i ∈ u \ s, a i * f i) ≤ ∑ i ∈ u \ s, a i * err :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (he i hi) (ha i (Finset.mem_sdiff.mp hi).1)
      _ = (∑ i ∈ u \ s, a i) * err := by rw [Finset.sum_mul]
      _ ≤ err := by simpa using mul_le_mul_of_nonneg_right hwt herr
  rw [← hspl]
  exact (add_le_add hfar hnear).trans_eq (add_comm _ _)

#print axioms quadratic_score_split
#print axioms double_score_remove
#print axioms mixed_score_remove
#print axioms interpolation_exponent
#print axioms double_rate_exponent
#print axioms mixed_rate_exponent
#print axioms near_far_weighted
end D06.R113Residual
