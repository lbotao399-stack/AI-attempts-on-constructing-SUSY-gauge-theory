import XuGap.Sprint171Finite
import XuGap.Sprint171NoVolume

/-! Entry point. Explicit one-tenth error test and a concrete probability
space witnessing the failure of any positive density inference. -/
noncomputable section
open Finset Filter Topology MeasureTheory XuGap.Sprint110
open scoped ENNReal
namespace XuGap.Sprint171

theorem finite_lower {α : Type*} {n : ℕ} (X : Finset α) (p : α → Split (Fin n))
    (e : α → ℝ) (hn : n ≤ 5) (hc : ∀ x ∈ X, CloseTable (p x).full (p x).root (e x))
    {C : ℝ} (hb : ∑ x ∈ X, ‖(p x).w univ‖ ≤ C) :
    (X.card : ℝ) * ‖plateau n‖ - (C + ∑ x ∈ X, error (e x) n) ≤
      ‖∑ x ∈ X, (p x).terminal univ‖ := by
  have hh := (norm_sum_le X (fun x => (p x).terminal univ - plateau n)).trans
    (finite_error X p e hn hc hb)
  rw [sum_sub_distrib, sum_const] at hh
  have ht := norm_sub_norm_le (X.card • plateau n) (∑ x ∈ X, (p x).terminal univ)
  rw [norm_sub_rev] at ht
  have hu := ht.trans hh
  rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hu
  linarith

theorem tenth {n : ℕ} (hn : n = 3 ∨ n = 5) (R : ℕ) (p : Point n → Split (Fin n))
    (hc : ∀ x ∈ box n R, CloseTable (p x).full (p x).root (1/10))
    {C : ℝ} (hb : ∑ x ∈ box n R, ‖(p x).w univ‖ ≤ C) :
    (2*(R : ℝ)+1)^(3*n) * (if n = 3 then 127/100 else 291/50) - C ≤
      ‖∑ x ∈ box n R, (p x).terminal univ‖ := by
  have hh := finite_lower (box n R) p (fun _ => 1/10) (by omega) hc hb
  rw [sum_const, nsmul_eq_mul, box_card] at hh
  push_cast at hh
  convert hh using 1
  rcases hn with rfl | rfl <;> norm_num [plateau, error] <;> ring

namespace Test

def signs : Measure ℂ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

theorem signs_prob : IsProbabilityMeasure signs := by
  constructor
  rw [signs, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem signs_sq : ∀ᵐ z ∂signs, z ^ 2 = (1 : ℂ) := by
  unfold signs
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  simp

theorem signs_mean : (∫ z, z ∂signs) = (0 : ℂ) := by
  rw [signs, integral_smul_measure, integral_add_measure integrable_dirac integrable_dirac]
  simp

/-- Every proposed fixed budget is exceeded, even as the density drops
below each positive constant, on the identical sequence of periods. -/
theorem counterexample {n : ℕ} (hn : n = 3 ∨ n = 5) :
    IsProbabilityMeasure signs ∧ Selected (truncated n 1) signs id ∧
    Nonempty (Charges (truncated n 1) half) ∧
    ∀ B c : ℝ, 0 < c → ∃ R : ℕ, ∀ᶠ i in atTop, ∀ᶠ j in atTop, R < half i ∧
      B < ‖∑ x ∈ box n R, terminalAt (truncated n 1) (i,j) x‖ ∧
      B < budget (truncated n 1) half (i,j) ∧
      budget (truncated n 1) half (i,j) < c * ((roster n (half i)).card : ℝ) := by
  letI := signs_prob
  exact ⟨signs_prob, selected (v := id) signs_sq signs_mean n, ⟨no_charges n 1 half_grows⟩,
    fun B _ hc => both_behaviors (v := id) signs_sq signs_mean one_ne_zero hn B hc⟩

end Test
end XuGap.Sprint171

#print axioms XuGap.Sprint171.finite_lower
#print axioms XuGap.Sprint171.tenth
#print axioms XuGap.Sprint171.Test.signs_prob
#print axioms XuGap.Sprint171.Test.signs_sq
#print axioms XuGap.Sprint171.Test.signs_mean
#print axioms XuGap.Sprint171.Test.counterexample
