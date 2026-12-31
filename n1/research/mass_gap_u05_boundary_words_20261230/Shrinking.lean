import BoundaryWords.LogTime
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! On any logarithmic schedule the exact interface width in physical units tends to zero. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}

def stripRadius (tr : Trajectory) (l N : ℕ) := 2*(depthFor (heatTime tr l N)+1)

theorem time_nonneg (tr : Trajectory) :
    ∀ᶠ N in atTop, ∀ l, 0 ≤ heatTime tr l N := by
  filter_upwards [scale_ge tr 1] with N h l
  exact mul_nonneg (by positivity) (Real.log_nonneg h)

theorem width_bound (tr : Trajectory) (l : ℕ) :
    ∀ᶠ N in atTop, tr.a N * (stripRadius tr l N:ℝ) ≤
      32 * (tr.a N * heatTime tr l N) + 6 * tr.a N := by
  filter_upwards [time_nonneg tr] with N e
  have a := e l
  have t := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * heatTime tr l N)).le
  unfold stripRadius depthFor
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left t (tr.a_pos N).le]

theorem time_small (tr : Trajectory) (l : ℕ) :
    Tendsto (fun N => tr.a N * heatTime tr l N) atTop (𝓝 0) := by
  have t := (Real.continuous_mul_log.tendsto (0:ℝ)).comp tr.a_lim
  simp only [Function.comp_def,zero_mul] at t
  have u := (t.const_mul (l:ℝ)).neg
  simp only [mul_zero,neg_zero] at u
  exact u.congr' (Eventually.of_forall fun N => by simp only [heatTime,scale,Real.log_inv]; ring)

theorem shrinking (tr : Trajectory) (l : ℕ) :
    Tendsto (fun N => tr.a N * (stripRadius tr l N:ℝ)) atTop (𝓝 0) := by
  have h := ((time_small tr l).const_mul 32).add (tr.a_lim.const_mul 6)
  rw [mul_zero,mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun N => mul_nonneg (tr.a_pos N).le (by positivity)) (width_bound tr l)

#print axioms BoundaryWords.stripRadius
#print axioms BoundaryWords.time_nonneg
#print axioms BoundaryWords.width_bound
#print axioms BoundaryWords.time_small
#print axioms BoundaryWords.shrinking

end BoundaryWords
end
