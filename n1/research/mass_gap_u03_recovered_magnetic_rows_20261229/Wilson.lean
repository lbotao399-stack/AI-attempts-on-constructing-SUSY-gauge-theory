import Recovered.Frames
import TopGauge

/-! A compensated Wilson lower bound with its actual six plaquettes per site and cutoff collar. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {β G C : ℝ}

def gaugeLog (n : ℕ) [NeZero n] (β : ℝ) (U : Config n) :=
  Real.log (twistedGauge β U) - 6 * (n:ℝ)^4 * β

theorem gauge_floor_log (n : ℕ) [NeZero n] (β C : ℝ) :
    Real.log (gaugeFloor n β C) =
      6*(n:ℝ)^4*β + 6*(n:ℝ)^4*Real.log capPrice - 3*β*C^2 := by
  rw [gaugeFloor,Real.log_pow,Real.log_mul (Real.exp_pos _).ne' cap_positive.ne',Real.log_exp]
  push_cast
  have t := cancel_four n β C
  linear_combination -3*t

def goodChords (A : Config n) (C : ℝ) : Prop :=
  C*(n:ℝ)⁻¹^2 ≤ 1/960 ∧
  ∀ x i j, i ≠ j → ‖(coverSquare A x i j:Mat)-1‖ ≤ C*(n:ℝ)⁻¹^2

theorem protected_gauge (h : 0 ≤ β) (v : goodChords A C) :
    0 < twistedGauge β A ∧
    6*(n:ℝ)^4*Real.log capPrice - 3*β*C^2 ≤ gaugeLog n β A ∧ gaugeLog n β A ≤ 0 := by
  have w := gauge_margin h v.1 v.2
  have u := (gaugeFloor_pos n β C).trans_le w
  refine ⟨u,?_,?_⟩
  · have q := Real.log_le_log (gaugeFloor_pos n β C) w
    rw [gauge_floor_log] at q
    unfold gaugeLog
    linarith only [q]
  have q := Real.log_le_log u (gauge_ceiling β h A)
  rw [Real.log_pow,Real.log_exp] at q
  push_cast at q
  exact sub_nonpos.mpr q

theorem gauge_value (h : 0 < twistedGauge β A) :
    Real.exp (gaugeLog n β A) = twistedGauge β A / (Real.exp β)^(6*n^4) := by
  rw [gaugeLog,Real.exp_sub,Real.exp_log h,← Real.exp_nat_mul]
  push_cast
  rfl

#print axioms XuGap.MagneticGrid.Recovered.gaugeLog
#print axioms XuGap.MagneticGrid.Recovered.gauge_floor_log
#print axioms XuGap.MagneticGrid.Recovered.goodChords
#print axioms XuGap.MagneticGrid.Recovered.protected_gauge
#print axioms XuGap.MagneticGrid.Recovered.gauge_value

end XuGap.MagneticGrid.Recovered
end
