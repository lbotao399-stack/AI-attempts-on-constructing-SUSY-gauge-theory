import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import SectorGap.DiskTail

/-!
# A finite list from a fixed positive reference measure

The zeroth entry pays for the error. A radius bound is required only
at points with nonzero reference density. The order can be chosen
before inspecting any higher moments.
-/

noncomputable section
open MeasureTheory
namespace SectorGap.DiskTail
open ExpCut

structure Law (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω] where
  μ : Measure Ω
  w : Ω → ℝ
  Y : Ω → ℝ
  R : ℝ
  iw : Integrable w μ
  pos : ∀ x, 0 ≤ w x
  cont : Continuous Y
  bound : ∀ x, w x ≠ 0 → |Y x| ≤ R

namespace Law
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [CompactSpace Ω] (D : Law Ω)

def raw (j : ℕ) : ℝ := ∫ x, D.Y x ^ j * D.w x ∂D.μ
def exactValue (a β : ℂ) : ℂ := a * ∫ x, Complex.exp (β * D.Y x) * D.w x ∂D.μ
def value (m : ℕ) (a β : ℂ) : ℂ :=
  a * ∑ j ∈ Finset.range m, coef β j * D.raw j

def length (a β : ℂ) (ε : ℝ) : ℕ :=
  count 1 (‖β‖ * D.R) (‖a‖ * D.raw 0) (2 * ε)

def approx (a β : ℂ) (ε : ℝ) : ℂ := D.value (D.length a β ε) a β

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem zero : D.raw 0 = ∫ x, D.w x ∂D.μ := by
  simp [raw]

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem positive : 0 ≤ D.raw 0 := by
  rw [D.zero]
  exact integral_nonneg D.pos

theorem weighted {g : Ω → ℂ} (h : Continuous g) :
    Integrable (fun x => g x * (D.w x : ℂ)) D.μ := by
  apply D.iw.ofReal.bdd_mul h.aestronglyMeasurable
  obtain ⟨B,b⟩ := (isCompact_range h).isBounded.exists_norm_le
  exact ⟨B,fun x => b _ (Set.mem_range_self x)⟩

theorem integrate (β : ℂ) (m : ℕ) :
    ∑ j ∈ Finset.range m, coef β j * D.raw j =
      ∫ x, series m (β * D.Y x) * D.w x ∂D.μ := by
  let F (j : ℕ) (x : Ω) := coef β j * ((D.Y x : ℂ) ^ j * D.w x)
  have c := Complex.continuous_ofReal.comp D.cont
  have iw (j : ℕ) : Integrable (F j) D.μ := (D.weighted (c.pow j)).const_mul _
  have id (j : ℕ) : coef β j * D.raw j = ∫ x, F j x ∂D.μ := by
    unfold F
    rw [integral_const_mul,raw,← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [id]
  rw [← integral_finset_sum _ (fun j _ => iw j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [series,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [F,coef,mul_pow,div_eq_mul_inv]
  ring

theorem unscaled (β : ℂ) (m : ℕ) :
    ‖(∫ x, Complex.exp (β * D.Y x) * D.w x ∂D.μ) -
      ∑ j ∈ Finset.range m, coef β j * D.raw j‖ ≤
        Real.exp (Real.exp 1 * (‖β‖ * D.R) - m * 1) * D.raw 0 := by
  let B := Real.exp (Real.exp 1 * (‖β‖ * D.R) - m * 1)
  have c : Continuous (fun x => β * (D.Y x : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp D.cont)
  have d : Continuous (fun x => series m (β * D.Y x)) :=
    continuous_finset_sum _ fun j _ => (c.pow j).div_const _
  rw [D.integrate,← integral_sub (D.weighted c.cexp) (D.weighted d),D.zero,← integral_const_mul]
  refine norm_integral_le_of_norm_le (D.iw.const_mul B) (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : D.w x = 0
  · simp [h]
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.pos x)]
  apply mul_le_mul_of_nonneg_right _ (D.pos x)
  apply uniform
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (D.bound x h) (norm_nonneg _)

theorem certified (a β : ℂ) {ε : ℝ} (he : 0 < ε) :
    ‖D.exactValue a β - D.approx a β ε‖ ≤ ε := by
  rw [exactValue,approx,value,← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (D.unscaled β (D.length a β ε)) (norm_nonneg a)).trans
  rw [mul_left_comm]
  have h := budget (L := ‖β‖ * D.R) zero_lt_one
    (mul_nonneg (norm_nonneg a) D.positive) (show 0 < 2 * ε by positivity)
  exact h.trans_eq (by ring)

end Law
end SectorGap.DiskTail

#print axioms SectorGap.DiskTail.Law.zero
#print axioms SectorGap.DiskTail.Law.positive
#print axioms SectorGap.DiskTail.Law.weighted
#print axioms SectorGap.DiskTail.Law.integrate
#print axioms SectorGap.DiskTail.Law.unscaled
#print axioms SectorGap.DiskTail.Law.certified
