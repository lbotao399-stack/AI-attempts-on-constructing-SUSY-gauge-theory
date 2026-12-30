import XuGap.WardImbalanceOriginal

/-!
# One imaginary mass pair measures a bounded index character
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def wave (x : ℝ) := Real.cos (Real.pi * x / 4)

def phaseDensity (U : r.gaugeConfig) :=
  gaugeDensity r.beta U * (weight U (m*Complex.I) (m*(-Complex.I))).re

def signal :=
  (∫ U, phaseDensity r m U ∂linkMeasure r.geometry.n) / total r.geometry.n r.beta m

variable (hm : 0 < m)
include hm

theorem phase_eq (U : r.gaugeConfig) :
    phaseDensity r m U = density r.beta m U * wave (indexValue r U) := by
  unfold phaseDensity density
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [hu]
  have hi := Complex.conj_eq_iff_im.mp (vacuum_real r.beta U m r.geometry.even hu)
  have ht := tilt r U hu m hm (Real.pi / 2 * Complex.I)
  rw [Complex.exp_pi_div_two_mul_I,Complex.exp_neg,Complex.exp_pi_div_two_mul_I,
    Complex.inv_I] at ht
  have he : Real.pi / 2 * Complex.I * (indexValue r U:ℂ) / 2 =
      ((Real.pi * (indexValue r U:ℝ)/4 : ℝ):ℂ) * Complex.I := by
    push_cast
    ring
  rw [ht,he,Complex.mul_re,Complex.exp_ofReal_mul_I_re,hi,wave]
  ring

theorem signal_eq : signal r m = ∫ U, wave (indexValue r U) ∂law r m := by
  rw [signal,marginal_real r m hm]
  simp_rw [phase_eq r m hm]

#print axioms XuGap.WardImbalance.wave
#print axioms XuGap.WardImbalance.phaseDensity
#print axioms XuGap.WardImbalance.signal
#print axioms XuGap.WardImbalance.phase_eq
#print axioms XuGap.WardImbalance.signal_eq

end XuGap.WardImbalance
