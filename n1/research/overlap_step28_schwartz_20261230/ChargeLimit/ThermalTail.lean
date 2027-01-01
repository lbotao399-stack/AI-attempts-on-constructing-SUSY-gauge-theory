import ChargeLimit.ThermalScalar
import ChargeLimit.ThermalAbsorb

/-! Pointwise compensation of the exponential remainder by half of the original Gaussian decay. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

def major (ε β t : ℝ) (F : Space N) := β * D.l F ^ 2 + ε⁻¹ * D.b t F ^ 2

lemma small_increment (β : ℝ) (t : ℝ) (F : Space N) :
    D.increment β t F ^ 2 ≤ 2*size β t * (β * D.l F ^ 2 + size β t * D.b t F ^ 2) := by
  have he : (D.l F + t * D.b t F)^2 ≤ 2 * (D.l F^2 + (t * D.b t F)^2) :=
    by nlinarith only [sq_nonneg (D.l F - t * D.b t F)]
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (-β*t))
  unfold increment Phase.change size
  nlinarith only [hh]

lemma scaled_increment (hb : 0 < β) (hε : 0 < ε) (t : ℝ) (F : Space N) :
    D.increment β t F ^ 2 ≤ 2*size β t * (Real.exp (ε*size β t) * D.major ε β t F) := by
  have hs := size_nn hb t
  apply (D.small_increment β t F).trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [major,mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (rescale hε _) (sq_nonneg _)

lemma heat_shift (hb : 0 < β) {F : Space N}
    (ha : |D.change t F| ≤ action 1 F / 2 + ε * t^2) :
    Real.exp |D.increment β t F| * heat β F ≤ Real.exp (ε * size β t) * heat (β/2) F := by
  rw [increment,abs_mul,abs_neg,abs_of_pos hb,heat,heat,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,size]
  linarith only [mul_le_mul_of_nonneg_left ha hb.le]

theorem pointwise {M : ℝ} (hb : 0 < β) (hε : 0 < ε) {F : Space N} (hm : D.q t F ≤ M)
    (ha : |D.change t F| ≤ action 1 F / 2 + ε * t^2) :
    (D.q t F * Real.exp (D.increment β t F)) * heat β F ≤
      (D.q t F * (1 + D.increment β t F)) * heat β F +
      (size β t * Real.exp (2*(ε*size β t)) * (2*M)) *
        (D.major ε β t F * heat (β/2) F) := by
  have hq := D.sign t F
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_quad
    (D.increment β t F)) hq) (show 0 ≤ heat β F from (Real.exp_pos _).le)
  apply he.trans
  rw [mul_add (D.q t F),add_mul]
  apply add_le_add_right
  rw [mul_assoc (D.q t F),mul_assoc (D.increment β t F ^ 2)]
  have h := mul_le_mul (D.scaled_increment hb hε t F) (D.heat_shift hb ha)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    ((sq_nonneg _).trans (D.scaled_increment hb hε t F))
  apply (mul_le_mul hm h (mul_nonneg (sq_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) (hq.trans hm)).trans_eq
  rw [two_mul (ε*size β t),Real.exp_add]
  ring

end Expansion

end ChargeLimit.Thermal
