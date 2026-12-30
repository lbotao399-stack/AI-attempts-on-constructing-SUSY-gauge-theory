import XuGap.WardMassOrderTrace

/-!
# The tilted endpoint value is dominated by the central density
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) {v : ℝ}

def small (v h : ℝ) := 0 < v ∧ v ≤ 1 / 2 ∧ |h| ≤ 1 / 2

variable {h : ℝ}
theorem small_neg (hs : small v h) : small v (-h) :=
  ⟨hs.1,hs.2.1,by rw [abs_neg]; exact hs.2.2⟩

theorem central_lt (hs : small v h) : v < 1 :=
  hs.2.1.trans_lt (by norm_num)

theorem step_range (hs : small v h) : 0 < step v h ∧ step v h < 1 := by
  obtain ⟨hv,hu,hh⟩ := hs
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  exact ⟨mul_pos (by linarith) hv,
    (mul_le_mul (show 1+h ≤ 3/2 by linarith) hu hv.le (by norm_num)).trans_lt (by norm_num)⟩

def adjusted (β v h : ℝ) (U : Config n) :=
  weight β (step v h) U * Real.exp (-score v h U)

theorem adjusted_cont (e : Even n) (hs : small v h) :
    Continuous (adjusted (n := n) β v h) :=
  (weight_cont _ _ e).mul (score_cont _ hs.1 (central_lt hs)).neg.rexp

theorem adjusted_nn (e : Even n) (hs : small v h) :
    0 ≤ adjusted β v h U :=
  mul_nonneg (weight_nn _ _ e (step_range hs).1) (Real.exp_pos _).le

theorem adjusted_le (e : Even n) (hs : small v h) :
    adjusted β v h U ≤ weight β v U * Real.exp (-drag (tilt (origin U) v h)) := by
  by_cases hu : gaugeDensity β U = 0
  · simp [adjusted,weight,density,hu]
  obtain ⟨ha,hb⟩ := spectrum β U hu
  apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide)
    (mul_nonneg (weight_nn _ _ e hs.1) (Real.exp_pos _).le)
  rw [adjusted,score_eq β U h hs.1 (central_lt hs) hu,mul_pow,mul_pow,
    step_four β U e hs.1 (central_lt hs) h (step_range hs).1 (step_range hs).2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (drive_le (tilt_cap hs.1 hs.2.2 ha hb))
    (by positivity)

#print axioms XuGap.WardMassOrder.small
#print axioms XuGap.WardMassOrder.small_neg
#print axioms XuGap.WardMassOrder.central_lt
#print axioms XuGap.WardMassOrder.step_range
#print axioms XuGap.WardMassOrder.adjusted
#print axioms XuGap.WardMassOrder.adjusted_cont
#print axioms XuGap.WardMassOrder.adjusted_nn
#print axioms XuGap.WardMassOrder.adjusted_le

end XuGap.WardMassOrder
