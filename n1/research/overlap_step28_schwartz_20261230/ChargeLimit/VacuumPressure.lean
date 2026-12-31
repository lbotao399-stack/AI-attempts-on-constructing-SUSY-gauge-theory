import ChargeLimit.NoRatioZero
import Mathlib.Tactic.Ring

/-! Vacuum selection on a real displacement interval. The pressure
is defined using the bare scalar ratio. The slope is the full
positive coefficient of the energy density, including the factor four. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}

structure Box (a b : ℝ) where
  ratio : ℝ → ℝ
  energy : ℝ → ℝ
  deficit : ℝ → ℝ
  size : ℝ
  slope : ℝ
  size_pos : 0 < size
  slope_pos : 0 < slope
  cap : ∀ x ∈ Icc a b, ratio x ≤ 1
  rate : LogRate ratio energy a b (-(slope*size))

namespace Box
variable (B : Box a b)

def pressure (x : ℝ) := -Real.log (B.ratio x) / B.size
def minus (x : ℝ) := max (-B.energy x) 0
def negative := ∫ s in Ioc a b, B.minus s
def mass := ∫ s in Ioc a b, |B.energy s|

lemma minus_nonneg (x : ℝ) : 0 ≤ B.minus x := le_max_right _ _
lemma negative_nonneg : 0 ≤ B.negative := integral_nonneg B.minus_nonneg
lemma mass_nonneg : 0 ≤ B.mass := integral_nonneg fun _ => abs_nonneg _

lemma minus_integrable : IntegrableOn B.minus (Ioc a b) :=
  B.rate.integrable.neg.sup (integrable_zero _ _ _)

lemma identity : B.mass = (∫ s in Ioc a b, B.energy s) + 2 * B.negative := by
  have he (s : ℝ) : |B.energy s| = B.energy s + 2 * B.minus s := by
    rcases le_total (B.energy s) 0 with h|h
    · rw [abs_of_nonpos h,minus,max_eq_left (neg_nonneg.mpr h)]
      ring
    rw [abs_of_nonneg h,minus,max_eq_right (neg_nonpos.mpr h)]
    ring
  simp_rw [mass,he]
  rw [integral_add B.rate.integrable (B.minus_integrable.const_mul 2),integral_const_mul]
  rfl

lemma neg_integral (hx : x ∈ Icc a b) :
    -(∫ s in Ioc x b, B.energy s) ≤ B.negative := by
  have hu : Ioc x b ≤ᵐ[volume] Ioc a b :=
    Eventually.of_forall fun _ hs => Ioc_subset_Ioc_left hx.1 hs
  have hi := setIntegral_mono_set B.minus_integrable (Eventually.of_forall B.minus_nonneg) hu
  rw [← integral_neg]
  exact (integral_mono (B.rate.integrable.mono_set (Ioc_subset_Ioc_left hx.1)).neg
    (B.minus_integrable.mono_set (Ioc_subset_Ioc_left hx.1)) (fun _ => le_max_left _ _)).trans hi

variable (hb : 0 < B.ratio b)
include hb

lemma nonnegative (hx : x ∈ Icc a b) : 0 ≤ B.pressure x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (B.rate.positive hb hx).le (B.cap x hx)))
    B.size_pos.le

lemma balance (hx : x ∈ Icc a b) :
    B.pressure b - B.pressure x = B.slope * ∫ s in Ioc x b, B.energy s := by
  have he := B.rate.log_diff hx fun _ hs =>
    B.rate.positive hb (Icc_subset_Icc_left hx.1 hs)
  rw [pressure,pressure,← sub_div]
  apply (div_eq_iff B.size_pos.ne').mpr
  linarith only [he]

lemma shift (hx : x ∈ Icc a b) :
    B.pressure x ≤ B.pressure b + B.slope * B.negative := by
  linarith only [B.balance hb hx,mul_le_mul_of_nonneg_left (B.neg_integral hx) B.slope_pos.le]

lemma mass_bound (hab : a ≤ b) :
    B.mass ≤ B.pressure b / B.slope + 2 * B.negative := by
  rw [B.identity]
  refine add_le_add_left ?_ _
  apply (le_div_iff₀ B.slope_pos).mpr
  rw [mul_comm,← B.balance hb (left_mem_Icc.mpr hab)]
  exact sub_le_self _ (B.nonnegative hb (left_mem_Icc.mpr hab))

end Box
end ChargeLimit.Selection
