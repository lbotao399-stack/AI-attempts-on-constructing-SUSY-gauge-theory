import XuGap.Sprint19PhysicalWindow

/-!
# Cost of changing the Gaussian normalizer

The mass is independent of the center. Testing one *centered* law against
the log of the other yields a one-sided trace estimate. This keeps a
square root of the real dimension in the weighted comparison.
-/

noncomputable section
namespace XuGap.Sprint19
open Real Matrix MeasureTheory
open scoped Matrix

variable {I : Type*} [Fintype I]

theorem log_gap {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q * (log p - log q) ≤ p - q := by
  rw [← log_div hp.ne' hq.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hq.le).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one]

theorem trace_price (N M : Matrix I I ℝ) :
    pairing N M ≤ √(frobSq M * frobSq N) := by
  apply optimize_price (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro t _
  unfold pairing frobSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    linarith only [sq_nonneg (M i j - t * N i j)]

namespace Chart
variable [DecidableEq I] {A P : Chart I} {b k u : ℝ}

theorem centered_log_mass (A P : Chart I) (hb : 0 < b) :
    log (A.mass b) - log (P.mass b) ≤ pairing (P.Q - A.Q) A.C / 2 := by
  let X : Chart I := { A with m := 0 }
  let Y : Chart I := { P with m := 0 }
  have h := integral_mono ((X.cross_log Y hb).1.sub (X.cross_log X hb).1)
    ((Y.pdf_integrable hb).sub (X.pdf_integrable hb)) (fun x => by
      simp only [Pi.sub_apply, ← mul_sub]
      exact log_gap (Y.pdf_pos hb x) (X.pdf_pos hb x))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (X.cross_log Y hb).1 (X.cross_log X hb).1,
    integral_sub (Y.pdf_integrable hb) (X.pdf_integrable hb),
    X.pdf_normalized hb, Y.pdf_normalized hb, (X.cross_log Y hb).2,
    (X.cross_log X hb).2] at h
  have eqA : X.mass b = A.mass b := by rw [X.centered_mass, A.centered_mass]
  have eqP : Y.mass b = P.mass b := by rw [Y.centered_mass, P.centered_mass]
  rw [eqA, eqP] at h
  simp only [X, Y, sub_self, zero_dotProduct, mul_zero, add_zero] at h
  have e : pairing (P.Q - A.Q) A.C = pairing P.Q A.C - pairing A.Q A.C := by
    simp only [pairing, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [e]
  linarith only [h]

theorem covariance_frob (hA : Band A.C k u) :
    frobSq A.C ≤ u ^ 2 * Fintype.card I := by
  have hq : Band A.Q u k := Slice.block_band (Function.Embedding.refl I) (A := A) hA
  have r (i : I) : ∑ j, A.C i j ^ 2 ≤ u ^ 2 := by
    have z := (precision_bound (A := hq.chart 0) hq (Pi.single i 1)).2
    change (A.Q⁻¹ *ᵥ _) ⬝ᵥ (A.Q⁻¹ *ᵥ _) ≤ _ at z
    rw [Matrix.inv_eq_left_inv A.right, Matrix.mulVec_single_one, A.symm,
      single_one_dotProduct, Pi.single_eq_same, mul_one] at z
    simpa only [dotProduct, sq] using z
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => r i).trans_eq ?_
  simp [mul_comm]

theorem log_mass_bound (hA : Band A.C k u) (hP : Band P.C k u) (hb : 0 < b)
    {c : ℝ} (hc : frobSq (A.C - P.C) ≤ c) :
    |log (A.mass b) - log (P.mass b)| ≤
      √((u ^ 2 * Fintype.card I) * (k ^ 4 * c)) / 2 := by
  have le (X Y : Chart I) (hx : Band X.C k u) (hy : Band Y.C k u)
      (hxy : frobSq (X.C - Y.C) ≤ c) :
      log (X.mass b) - log (Y.mass b) ≤
        √((u ^ 2 * Fintype.card I) * (k ^ 4 * c)) / 2 := by
    refine (X.centered_log_mass Y hb).trans (div_le_div_of_nonneg_right
      ((trace_price _ _).trans (sqrt_le_sqrt ?_)) (by norm_num))
    exact mul_le_mul (covariance_frob (A := X) hx)
      ((precision_change hx hy).trans (mul_le_mul_of_nonneg_left hxy (by positivity)))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hp : frobSq (P.C - A.C) ≤ c := by
    simpa only [frobSq, Matrix.sub_apply, ← neg_sub (A.C _ _) (P.C _ _), neg_sq] using hc
  exact abs_sub_le_iff.mpr ⟨le _ _ hA hP hc, le _ _ hP hA hp⟩

end Chart
end XuGap.Sprint19

#print axioms XuGap.Sprint19.log_gap
#print axioms XuGap.Sprint19.trace_price
#print axioms XuGap.Sprint19.Chart.centered_log_mass
#print axioms XuGap.Sprint19.Chart.covariance_frob
#print axioms XuGap.Sprint19.Chart.log_mass_bound
