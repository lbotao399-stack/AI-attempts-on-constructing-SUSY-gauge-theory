import ActualScalarPanel432
import Mathlib.Tactic

/-! Original (20) supplies a uniform subpower bound on every fixed
word price and a common Short remainder tending to zero. Since the
literal templates have at most 32 terms of modulus ≤1, the same
finite constants pay all seven rows before selecting any history. -/
namespace ChargeCalibration
open Filter Topology XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem zTemplate_coeff_bound (μ : Fin 4) :
    ‖-(gammaSpin μ * (-chargeSpin)) 0 3‖ ≤ 1 := by
  fin_cases μ <;> norm_num [gammaSpin,chargeSpin_literal,Matrix.mul_apply,
    Fin.sum_univ_succ,norm_neg,Complex.norm_I]

theorem nestedTemplate_coeff_bound (k l : CurrentKind)
    (j : Fin (nestedTemplate k l).n) :
    ‖(nestedTemplate k l).coeff j‖ ≤ 1 := by
  unfold nestedTemplate nestedCoeff
  split <;> simp

theorem coeffSum_le (r : ReadKind) :
    (∑ j, ‖(readTemplate r).coeff j‖) ≤ 32 := by
  have h (k l : CurrentKind) :
      (∑ j, ‖(nestedTemplate k l).coeff j‖) ≤ 32 := by
    calc
      _ ≤ ∑ _ : Fin (nestedTemplate k l).n, (1:ℝ) := by
        exact Finset.sum_le_sum fun j _ => nestedTemplate_coeff_bound k l j
      _ = 32 := by norm_num [nestedTemplate,NestedIndex]
  cases r
  · norm_num [readTemplate,divTemplate]
  · norm_num [readTemplate,divTemplate]
  · calc
      _ ≤ ∑ _ : Fin 4,(1:ℝ) := Finset.sum_le_sum fun j _ => zTemplate_coeff_bound j
      _ ≤ _ := by norm_num
  · exact h .S .S
  · exact h .S .T
  · exact h .T .S
  · exact h .T .T

theorem rowScale_uniform (p : Frame) (L C H : ℝ) (q : ℕ)
    (hL : 1 < L) (hC : 0 ≤ C) (hH : 1 ≤ H)
    (hs : p.S^2*p.h^2 ≤ C*(L^(2/5:ℝ))^q) (hh : p.h^4 ≤ H)
    (r : ReadKind) :
    |rowScale r p| ≤ (C*(H+1)+H)*(L^(2/5:ℝ))^q := by
  have hp : 1 ≤ (L^(2/5:ℝ))^q := one_le_pow₀
    (Real.one_le_rpow hL.le (by norm_num))
  have hCp : C ≤ C*(H+1)+H := by nlinarith
  have hHp : H ≤ C*(H+1)+H := by nlinarith
  have hCHp : C*H ≤ C*(H+1)+H := by nlinarith
  have hs' : 0 ≤ p.S^2*p.h^2 := by positivity
  have hH' : 0 ≤ H := zero_le_one.trans hH
  have hnest : p.S^2*p.h^6 ≤ (C*H)*(L^(2/5:ℝ))^q := by
    calc
      _ = (p.S^2*p.h^2)*p.h^4 := by ring
      _ ≤ (C*(L^(2/5:ℝ))^q)*H :=
        mul_le_mul hs hh (by positivity) (by positivity)
      _ = _ := by ring
  have hS : p.S^2*p.h^2 ≤ (C*(H+1)+H)*(L^(2/5:ℝ))^q :=
    hs.trans (mul_le_mul_of_nonneg_right hCp (by positivity))
  have hZ : p.h^4 ≤ (C*(H+1)+H)*(L^(2/5:ℝ))^q :=
    hh.trans (hHp.trans (le_mul_of_one_le_right (by positivity) hp))
  have hN := hnest.trans (mul_le_mul_of_nonneg_right hCHp (by positivity))
  cases r <;> simp only [rowScale] <;> rw [abs_of_nonneg (by positivity)] <;>
    first | exact hS | exact hZ | exact hN

theorem envelope_square (L : ℝ) (hL : 0 ≤ L) (q : ℕ) :
    ((L^(2/5:ℝ))^q)^2 = envelope L q := by
  rw [envelope,← pow_mul,← Real.rpow_mul_natCast hL]
  congr 1 <;> push_cast <;> ring

/-- Exact prices/remainders chosen uniformly from the original
fixed-geometry bounds. No bound on a normalized sum after cancellation
is used; every component is paid in the same way. -/
theorem estimates_of_uniform_word_bounds
    (r : ReadKind) (p : Frame) (L : ℝ) (q : ℕ) (W C P e H : ℝ)
    (hL : 1 < L) (hC : 0 ≤ C) (hP : 0 ≤ P) (he : 0 ≤ e) (hH : 1 ≤ H)
    (hs : p.S^2*p.h^2 ≤ C*(L^(2/5:ℝ))^q) (hh : p.h^4 ≤ H)
    (obs part wick : CalibrationWord → ℂ)
    (hobs : ∀ j : Fin (readTemplate r).n,
      ‖obs ((readTemplate r).word j)-part ((readTemplate r).word j)‖ ≤
        (P*(L^(2/5:ℝ))^q)*W/decay L q)
    (hfree : ∀ j : Fin (readTemplate r).n,
      ‖(rowScale r p:ℂ)*part ((readTemplate r).word j)-wick ((readTemplate r).word j)‖ ≤ e) :
    Estimates (templateExpansion r obs part wick
      (fun _ => P*(L^(2/5:ℝ))^q) (fun _ => e))
      (rowScale r p) L q W (32*(C*(H+1)+H)*P) (32*e) := by
  refine ⟨hobs,hfree,?_,?_⟩
  · simp only [templateExpansion]
    rw [← Finset.sum_mul]
    have hA := rowScale_uniform p L C H q hL hC hH hs hh r
    have hB := coeffSum_le r
    calc
      _ ≤ ((C*(H+1)+H)*(L^(2/5:ℝ))^q)*(32*(P*(L^(2/5:ℝ))^q)) := by
        apply mul_le_mul hA (mul_le_mul_of_nonneg_right hB (by positivity)) <;> positivity
      _ = _ := by
        rw [← envelope_square L hL.le q]
        ring
  · simp only [templateExpansion]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (coeffSum_le r) he

end
end ChargeCalibration

#print axioms ChargeCalibration.coeffSum_le
#print axioms ChargeCalibration.rowScale_uniform
#print axioms ChargeCalibration.estimates_of_uniform_word_bounds
