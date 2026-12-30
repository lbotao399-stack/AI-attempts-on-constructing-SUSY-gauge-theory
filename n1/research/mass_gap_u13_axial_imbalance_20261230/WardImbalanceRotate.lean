import XuGap.WardImbalanceProbe

/-!
# The projected characteristic function is an undivided original source ratio
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def angle (s : ℝ) := (s:ℂ) * Complex.I

def rotated (s a : ℝ) (U : r.gaugeConfig) :=
  gaugeDensity r.beta U *
    (Complex.exp (-(angle s * (a:ℂ) / 2)) *
      weight U (m*Complex.exp (angle s)) (m*Complex.exp (-angle s))).re

variable (hm : 0 < m)
include hm

theorem rotated_eq (s a : ℝ) (U : r.gaugeConfig) :
    rotated r m s a U = density r.beta m U * line s a (indexValue r U) := by
  unfold rotated density
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [hu]
  have hi := Complex.conj_eq_iff_im.mp (vacuum_real r.beta U m r.geometry.even hu)
  have he : -(angle s * (a:ℂ)/2) + angle s * (indexValue r U:ℂ) / 2 =
      ((s * ((indexValue r U:ℝ)-a)/2 : ℝ):ℂ) * Complex.I := by
    unfold angle
    push_cast
    ring
  rw [tilt r U hu m hm,← mul_assoc,← Complex.exp_add,he,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,hi,line]
  ring

theorem project_ratio (s a : ℝ) : project r m s a =
    (∫ U, rotated r m s a U ∂linkMeasure r.geometry.n) / total r.geometry.n r.beta m := by
  rw [project,marginal_real r m hm]
  simp_rw [rotated_eq r m hm]

#print axioms XuGap.WardImbalance.angle
#print axioms XuGap.WardImbalance.rotated
#print axioms XuGap.WardImbalance.rotated_eq
#print axioms XuGap.WardImbalance.project_ratio

end XuGap.WardImbalance
