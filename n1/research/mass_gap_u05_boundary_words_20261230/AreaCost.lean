import BoundaryWords.Shrinking

/-! At fixed physical side the area factor cancels three powers of spacing. An arbitrary positive excess beats the logarithm. -/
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
variable {ε : ℝ}

def cellBudget (tr : Trajectory) (C ε : ℝ) (N : ℕ) :=
  C * tr.a N ^ 3 * tr.a N ^ ε

theorem budget_nn (tr : Trajectory) (p : 0 ≤ C) (ε : ℝ) (N : ℕ) :
    0 ≤ cellBudget tr C ε N := by
  have t := tr.a_pos N
  unfold cellBudget
  positivity

theorem fraction_small (tr : Trajectory) (l : ℕ) (e : 0 < ε) :
    Tendsto (fun N => heatTime tr l N * tr.a N ^ ε) atTop (𝓝 0) := by
  have t := (tendsto_log_mul_rpow_nhdsGT_zero e).comp (tendsto_nhdsWithin_iff.mpr
    ⟨tr.a_lim,Eventually.of_forall tr.a_pos⟩)
  have v := t.const_mul (-(l:ℝ))
  rw [mul_zero] at v
  exact v.congr' (Eventually.of_forall fun N => by
    simp only [Function.comp_def,heatTime,scale,Real.log_inv]
    ring)

theorem area_cost (tr : Trajectory) (i l : ℕ) (C : ℝ) (e : 0 < ε) :
    Tendsto (fun N => 64*heatTime tr l N * (tr.size i N:ℝ)^3 * cellBudget tr C ε N)
      atTop (𝓝 0) := by
  have h := (fraction_small tr l e).const_mul (64*C*tr.side i ^3)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun N => by
    simp only [cellBudget,← tr.lattice_side i N]
    ring)

#print axioms BoundaryWords.cellBudget
#print axioms BoundaryWords.budget_nn
#print axioms BoundaryWords.fraction_small
#print axioms BoundaryWords.area_cost

end BoundaryWords
end
