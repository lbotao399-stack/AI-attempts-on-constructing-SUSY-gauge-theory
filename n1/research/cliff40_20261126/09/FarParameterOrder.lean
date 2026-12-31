import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FarParameterOrder

/-- A common entrywise envelope for all selected principal inverses (including
zero extension) can be summed before taking the row bound. -/
theorem projected_entry_envelope {ι κ : Type*} (J : Finset ι) (K : Finset κ)
    (c e : ι → ℝ) (d f : ι → κ → ℝ) (z g : κ → ℝ)
    (hc : ∀ i ∈ J, |c i| ≤ e i)
    (hd : ∀ i ∈ J, ∀ j ∈ K, |d i j| ≤ f i j)
    (hz : ∀ j ∈ K, |z j| ≤ g j) :
    |∑ i ∈ J, c i * (∑ j ∈ K, d i j*z j)| ≤
       ∑ i ∈ J, e i * (∑ j ∈ K, f i j*g j) := by
  calc
    _ ≤ ∑ i ∈ J, |c i * (∑ j ∈ K, d i j*z j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ J, |c i| * |∑ j ∈ K, d i j*z j| := by
      simp only [abs_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hinner : |∑ j ∈ K, d i j*z j| ≤ ∑ j ∈ K, f i j*g j := by
        calc
          _ ≤ ∑ j ∈ K, |d i j*z j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ K, |d i j| * |z j| := by simp only [abs_mul]
          _ ≤ _ := Finset.sum_le_sum fun j hj =>
            mul_le_mul (hd i hi j hj) (hz j hj) (abs_nonneg _) ((abs_nonneg _).trans (hd i hi j hj))
      exact mul_le_mul (hc i hi) hinner (abs_nonneg _) ((abs_nonneg _).trans (hc i hi))

/-- Uniform entrywise difference envelope after subtracting the exact
projected covariance. -/
theorem residual_entry (c d ec ed : ℝ) (hc : |c| ≤ ec) (hd : |d| ≤ ed) :
    |c-d| ≤ ec+ed := by
  have h := (abs_add_le c (-d)).trans (add_le_add hc (by simpa using hd))
  simpa [sub_eq_add_neg] using h

/-- Actual source shift row contraction uses absolute entry prices including
the proof and physical source weights. -/
theorem shift_row {ι : Type*} (J : Finset ι) (c d : ι → ℝ) (M A : ℝ)
    (hc : ∀ j ∈ J, 0 ≤ c j)
    (hd : ∀ j ∈ J, d j ≤ A)
    (hM : ∑ j ∈ J, c j ≤ M) (hA : 0 ≤ A) :
    ∑ j ∈ J, c j*d j ≤ M*A := by
  calc
    _ ≤ ∑ j ∈ J, c j*A :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hd j hj) (hc j hj)
    _ = (∑ j ∈ J,c j)*A := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hA

/-- A common sufficient gate implies both earlier two separate numerical
gates, without equating each one to its upper estimate. -/
theorem simultaneous_gate (B a L r KT KQ eps q : ℝ)
    (hB : 1 ≤ B) (ha : 0 ≤ a) (_hL : 0 < L)
    (hKT : 0 < KT) (hKQ : 0 < KQ)
    (heps : eps ≤ KT * B^4 * a) (hq : q ≤ KQ * B^4 * a)
    (h1 : B^4*a ≤ 1/(8*L))
    (h2 : B^4*a ≤ (1-r)/(2*KT)) (h3 : B^4*a ≤ 1/KQ) :
    a ≤ 1/(8*L) ∧ eps ≤ (1-r)/2 ∧ q ≤ 1 := by
  have hB0 : 0 ≤ B := by linarith
  have hB4 : 1 ≤ B^4 := one_le_pow₀ hB
  have hsmall : a ≤ B^4*a := by
    simpa using mul_le_mul_of_nonneg_right hB4 ha
  have ht : (B^4*a)*(2*KT) ≤ 1-r :=
    (le_div_iff₀ (by positivity : 0 < 2*KT)).mp h2
  have hq' : (B^4*a)*KQ ≤ 1 := (le_div_iff₀ hKQ).mp h3
  exact ⟨hsmall.trans h1, by nlinarith, by nlinarith⟩

/-- Explicit radius-independent positive margin when all three constants are
fixed before the late variable. -/
theorem margin_pos (L r KT KQ : ℝ)
    (hL : 0 < L) (hr : r < 1) (hKT : 0 < KT) (hKQ : 0 < KQ) :
    0 < min (1/(8*L)) (min ((1-r)/(2*KT)) (1/KQ)) := by
  apply lt_min
  · positivity
  · apply lt_min
    · positivity
    · positivity

/-- Coarse box size at most B implies the stated four-dimensional census. -/
theorem box_bound (s B L : ℝ) (hs : s ≤ B) (hs0 : 0 ≤ s)
    (hB : 1 ≤ B) (hL : 0 ≤ L) :
    L^4*(4*s+2)^4 ≤ L^4*6^4*B^4 := by
  have hb : 4*s+2 ≤ 6*B := by linarith
  have ht := pow_le_pow_left₀ (show 0 ≤ 4*s+2 by positivity) hb 4
  calc
    _ ≤ L^4*(6*B)^4 := mul_le_mul_of_nonneg_left ht (pow_nonneg hL _)
    _ = L^4*6^4*B^4 := by ring

#print axioms projected_entry_envelope
#print axioms residual_entry
#print axioms shift_row
#print axioms simultaneous_gate
#print axioms margin_pos
#print axioms box_bound
end FarParameterOrder
