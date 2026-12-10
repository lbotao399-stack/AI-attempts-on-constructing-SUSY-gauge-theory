import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace D06R127Plane

/-- Successive application of the two pointwise odd-clock bounds for one symbol. -/
theorem two_odd_averages {U S : Type*} (fu : Finset U) (fs : Finset S)
    (F : U → S → ℝ) (Au As C D : ℝ) (u : U) (s : S)
    (hAu : 0 ≤ Au) (hC : 0 ≤ C)
    (hu : F u s ≤ C * (Au * ∑ u' ∈ fu, F u' s))
    (hs : ∀ u' ∈ fu, F u' s ≤ D * (As * ∑ s' ∈ fs, F u' s')) :
    F u s ≤ C*D * (Au*As * ∑ u' ∈ fu, ∑ s' ∈ fs, F u' s') := by
  calc
    F u s ≤ C * (Au * ∑ u' ∈ fu, F u' s) := hu
    _ ≤ C * (Au * ∑ u' ∈ fu, D * (As * ∑ s' ∈ fs, F u' s')) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs) hAu) hC
    _ = _ := by
      simp_rw [← mul_assoc D As, ← Finset.mul_sum]
      ring

theorem shift_abs {x M : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ x+M) :
    |x| ≤ x+M+M := by exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The positive block Fourier profile dominates a soft-window sum. -/
theorem block_price {I : Type*} (all win : Finset I) (S f : I → ℝ)
    (K A : ℝ) (_hK : 0 ≤ K) (hwin : win ⊆ all)
    (hS : ∀ i ∈ all, 0 ≤ S i) (hf : ∀ i ∈ all, 0 ≤ f i)
    (hl : ∀ i ∈ win, K ≤ f i) (hA : ∑ i ∈ all, f i*S i ≤ A) :
    K*(∑ i ∈ win, S i) ≤ A := by
  calc
    K*(∑ i ∈ win, S i) = ∑ i ∈ win, K*S i := Finset.mul_sum ..
    _ ≤ ∑ i ∈ win, f i*S i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hl i hi) (hS i (hwin hi))
    _ ≤ ∑ i ∈ all, f i*S i :=
      Finset.sum_le_sum_of_subset_of_nonneg hwin (fun i hi _ => mul_nonneg (hf i hi) (hS i hi))
    _ ≤ A := hA

theorem block_error {W J B A κ M : ℝ} (hW : 0 ≤ W) (_hB : 0 ≤ B)
    (hA : A ≤ B*(1+κ)) (hJ : J ≤ 16*W^2*A) :
    W*J+M*W^3 ≤ (16*B*(1+κ)+M)*W^3 := by
  have h1 := mul_le_mul_of_nonneg_left hJ hW
  have h2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 16*W^3 by positivity)
  nlinarith

/-- Exact algebra behind the determinant's two reflection signs. -/
theorem flip_row (a b c d : ℝ) : c*b-d*a = -(a*d-b*c) := by ring
theorem flip_col (a b c d : ℝ) : b*c-a*d = -(a*d-b*c) := by ring

theorem square_near_one {c ε : ℝ} (_he : 0 ≤ ε) (hc : 1-ε ≤ c)
    (hc1 : c ≤ 1) (hc0 : 0 ≤ c) : |c^2-1| ≤ 2*ε := by
  rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (add_nonneg hc0 zero_le_one)])]
  nlinarith [sq_nonneg (c-1)]

/-- If the zero-frequency mass is L and the first off-zero price is B,
    a pointwise ratio price k forces the part of the zero mass in that gap
    regime below B/k. This retains any other ties outside the subset. -/
theorem ratio_weight {I : Type*} (win : Finset I) (D E : I → ℝ)
    (k B : ℝ) (h : ∀ i ∈ win, k*D i ≤ E i)
    (hB : (∑ i ∈ win, E i) ≤ B) :
    k*(∑ i ∈ win, D i) ≤ B := by
  rw [Finset.mul_sum]
  exact le_trans (Finset.sum_le_sum h) hB

theorem gap_ratio {g q X e : ℝ} (he : 0 ≤ e) (hg : e ≤ g)
    (_hq : 0 ≤ q) (hq1 : q ≤ 1) (hX : 0 ≤ X) :
    e^2*(g^2+q*X) ≤ g^2*(e^2+X) := by
  have h0 : 0 ≤ g := le_trans he hg
  have h2 : e^2 ≤ g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg) (add_nonneg he h0)]
  have h3 : e^2*q ≤ g^2 := by
    exact le_trans (mul_le_mul_of_nonneg_left hq1 (sq_nonneg e)) (by simpa using h2)
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) hX]

theorem target_min_power_gap {N a B : ℝ} (hN : 0 < N)
    (hL : a/N ≤ B/N^3) : a*N^2 ≤ B := by
  have h := mul_le_mul_of_nonneg_right hL (show 0 ≤ N^3 by positivity)
  have h1 : a / N * N^3 = a*N^2 := by field_simp
  have h2 : B / N^3 * N^3 = B := by field_simp
  simpa only [h1,h2] using h

#print axioms two_odd_averages
#print axioms shift_abs
#print axioms block_price
#print axioms block_error
#print axioms flip_row
#print axioms flip_col
#print axioms square_near_one
#print axioms ratio_weight
#print axioms gap_ratio
#print axioms target_min_power_gap
end D06R127Plane
