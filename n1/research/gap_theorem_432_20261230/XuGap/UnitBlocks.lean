import XuGap.SchwartzBlock
import XuGap.Transfer

/-!
# Xu C.1, both orders of the unit energy intervals

The generator on each interval is extended on the orthogonal complement
by the midpoint of the interval. Only the distance from the midpoint is
used. No gap is needed for the neighboring intervals.
-/

noncomputable section

open MeasureTheory Measure

open scoped SchwartzMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def UnitInterval (A : H →L[ℂ] H) (j : ℝ) : Prop :=
  ‖A - (↑(j + 1/2) : ℂ) • (1 : H →L[ℂ] H)‖ ≤ 1/2

theorem unit_separation {A B : H →L[ℂ] H} {j k : ℝ}
    (ha : UnitInterval A j) (hb : UnitInterval B k) (U : H →L[ℂ] H) :
    (|j-k|-1) * ‖U‖ ≤ ‖timeAction 1 A B U‖ := by
  let A' : H →L[ℂ] H := A - (↑(j+1/2) : ℂ) • (1 : H →L[ℂ] H)
  let B' : H →L[ℂ] H := B - (↑(k+1/2) : ℂ) • (1 : H →L[ℂ] H)
  have diff : (↑(j-k) : ℂ) • U = (A * U - U * B) - (A' * U - U * B') := by
    unfold A' B'
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      show (↑(j-k) : ℂ) = (↑(j+1/2) : ℂ) - (↑(k+1/2) : ℂ) by push_cast; ring, sub_smul]
    abel
  have h := norm_sub_le (A * U - U * B) (A' * U - U * B')
  rw [← diff, show ‖(↑(j-k) : ℂ) • U‖ = ‖(↑(j-k) : ℂ)‖ * ‖U‖ from norm_smul _ U,
    Complex.norm_real, Real.norm_eq_abs] at h
  have h₁ : ‖A' * U‖ ≤ 1/2 * ‖U‖ :=
    (norm_mul_le A' U).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₂ : ‖U * B'‖ ≤ ‖U‖ * (1/2) :=
    (norm_mul_le U B').trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [timeAction_norm _ _ _ _ zero_le_one, one_mul]
  linarith [norm_sub_le (A' * U) (U * B')]

variable [CompleteSpace H] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (ν : Measure X) [IsAddHaarMeasure ν]
  {v : X} {U : X → H →L[ℂ] H} {A B : H →L[ℂ] H} {M j k : ℝ}

theorem unit_transfer (f : 𝓢(X, ℂ)) (N : ℕ)
    (ha : UnitInterval A j) (hb : UnitInterval B k)
    (hu : Continuous U) (hm : ∀ x, ‖U x‖ ≤ M)
    (hd : ∀ x, HasLineDerivAt ℝ U (timeAction 1 A B (U x)) x v) :
    (1+|j-k|)^N * ‖∫ x, f x • U x ∂ν‖ ≤
      3^N * (weightIntegral ν * blockTest ν v N f * M) := by
  have hM := (norm_nonneg _).trans (hm 0)
  let g := ((LineDeriv.lineDerivOpCLM ℂ 𝓢(X, ℂ) v)^N) f
  have test : blockTest ν v N f = smearTest ν f + smearTest ν g := rfl
  have hw := weightIntegral_nonneg ν
  rcases le_total |j-k| 2 with h | h
  · have h₁ : (1+|j-k|)^N ≤ (3:ℝ)^N := by gcongr; linarith
    have hz : smearTest ν f ≤ blockTest ν v N f := by
      rw [test]; exact le_add_of_nonneg_right (apply_nonneg _ _)
    refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((convolution_L1 ν f f.integrable hm).trans
        (mul_le_mul_of_nonneg_right ((schwartz_L1 ν f).trans
          (mul_le_mul_of_nonneg_left hz hw)) hM)) (by positivity)
  · have h₁ : (1+|j-k|)^N ≤ (3 * (|j-k|-1))^N := by gcongr; linarith
    have hz : smearTest ν g ≤ blockTest ν v N f := by
      rw [test]; exact le_add_of_nonneg_left (apply_nonneg _ _)
    have h₂ := schwartz_transfer ν f (timeAction 1 A B) (by linarith : 0 ≤ |j-k|-1)
      (unit_separation ha hb) hu hm hd N
    rw [mul_pow] at h₁
    refine (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right
      ((schwartz_L1 ν g).trans (mul_le_mul_of_nonneg_left hz hw)) hM)) (by positivity)

theorem unit_smear (f : 𝓢(X, ℂ)) (N m : ℕ) {C : ℝ}
    (ha : UnitInterval A j) (hb : UnitInterval B k)
    (hu : Continuous U) (hm : ∀ x, ‖U x‖ ≤ C * (1+j+k)^m)
    (hd : ∀ x, HasLineDerivAt ℝ U (timeAction 1 A B (U x)) x v) :
    ‖∫ x, f x • U x ∂ν‖ ≤
      (3^N * weightIntegral ν * C) * (1+j+k)^m / (1+|j-k|)^N * blockTest ν v N f := by
  rw [← mul_div_right_comm, le_div_iff₀ (by positivity : 0 < (1+|j-k|)^N), mul_comm]
  exact (unit_transfer ν f N ha hb hu hm hd).trans (le_of_eq (by ring))

end XuGap
