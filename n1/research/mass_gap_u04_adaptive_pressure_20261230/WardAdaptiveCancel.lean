import XuGap.WardAdaptiveProbability

/-!
# Exact cancellation of a free squared-mass coefficient with no differentiation
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.Measured.Sea (total total_pos)
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

def remainder (A v : ℝ) (n : ℕ) [NeZero n] :=
  Real.log (physicalTotal β m v n) - Real.log (total n β m) -
    A * (nextMass m v ^ 2 - m^2)

def Flat (A C b : ℝ) (n : ℕ) [NeZero n] : Prop :=
  ∀ v, 0 < v → v ≤ 2*b^2 → |remainder β m A v n| ≤ C

theorem cancel (A : ℝ) (e : Even n) (hm : 0 < m) {v : ℝ} (hv : 0 < v) (hs : 2*v < 1) :
    prefactor β m v n = Real.exp (2*remainder β m A v n - remainder β m A (2*v) n) := by
  have hs' : v < 1 := by linarith
  have hx := total_pos β m e hm
  have hy := physicalTotal_pos β m e hv hs'
  have hz := physicalTotal_pos β m e (show 0 < 2*v by positivity) hs
  rw [← Real.exp_log (show 0 < prefactor β m v n from
    div_pos (pow_pos hy 2) (mul_pos hx hz)),prefactor,Real.log_div (pow_pos hy _).ne'
    (mul_pos hx hz).ne',Real.log_pow,Real.log_mul hx.ne' hz.ne', remainder,remainder,
    nextMass_sq m hv hs',nextMass_sq m (by positivity) hs]
  push_cast
  congr 1
  ring

theorem flat_bounds {A C b v : ℝ} (e : Even n) (hm : 0 < m) (hs : 2*b^2 < 1)
    (hf : Flat β m A C b n) (hv : 0 < v) (hu : v ≤ b^2) :
    prefactor β m v n ≤ Real.exp (3*C) ∧ 1 ≤ Real.exp (3*C) * prefactor β m v n := by
  have h₁ := abs_le.mp (hf v hv (by linarith))
  have h₂ := abs_le.mp (hf (2*v) (by positivity) (by linarith))
  rw [cancel β m A e hm hv (by linarith), ← Real.exp_add,Real.exp_le_exp, Real.one_le_exp_iff]
  constructor <;> linarith

#print axioms XuGap.WardAdaptive.remainder
#print axioms XuGap.WardAdaptive.Flat
#print axioms XuGap.WardAdaptive.cancel
#print axioms XuGap.WardAdaptive.flat_bounds

end XuGap.WardAdaptive
