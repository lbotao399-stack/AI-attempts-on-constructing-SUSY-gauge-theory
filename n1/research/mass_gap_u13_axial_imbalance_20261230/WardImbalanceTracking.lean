import XuGap.WardImbalanceFloor
import XuGap.WardImbalanceZero

/-!
# One-sided transfer through any common integrable gauge test
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (g : r.gaugeConfig → ℝ)

def miss := ∫ U, max (loss (indexValue r U)/2-g U) 0 ∂law r m

def falseAlarm := ∫ U, max (g U-loss (indexValue r U)/2) 0 ∂law r 0

theorem alarm_eq (hg : ∀ᵐ U ∂law r 0, 0 ≤ g U) :
    falseAlarm r g = ∫ U, g U ∂law r 0 := by
  apply integral_congr_ae
  filter_upwards [origin_ae r,hg] with U hu h
  simp [loss,hu,wave_zero,max_eq_left h]

variable (hm : 0 < m)
include hm

theorem track (hg : Integrable g (law r m)) :
    bias r m/2 ≤ miss r m g + ∫ U, g U ∂law r m := by
  have hl := (loss_int r m hm).div_const 2
  have hb : Integrable (fun U => max (loss (indexValue r U)/2-g U) 0) (law r m) :=
    (hl.sub hg).pos_part
  rw [bias_eq r m hm,← integral_div,miss,← integral_add hb hg]
  refine integral_mono hl (hb.add hg) ?_
  intro U
  exact sub_le_iff_le_add.mp (le_max_left _ _)

theorem compare {T : ℝ} (hg : Integrable g (law r m))
    (h₀ : ∀ᵐ U ∂law r 0, 0 ≤ g U)
    (hT : (∫ U, g U ∂law r m) ≤ (∫ U, g U ∂law r 0)+T) :
    bias r m/2 ≤ miss r m g + falseAlarm r g + T := by
  rw [alarm_eq r g h₀]
  linarith only [track r m g hm hg,hT]

#print axioms XuGap.WardImbalance.miss
#print axioms XuGap.WardImbalance.falseAlarm
#print axioms XuGap.WardImbalance.alarm_eq
#print axioms XuGap.WardImbalance.track
#print axioms XuGap.WardImbalance.compare

end XuGap.WardImbalance
