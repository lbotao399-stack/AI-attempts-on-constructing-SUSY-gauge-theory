import ThermalWords.Depth
import ThermalWords.CellContinuity
import ThermalWords.Moment

/-! Leave the log approximation error at the original endpoint. The other endpoint keeps the exact comparison matrix. -/
noncomputable section
namespace ThermalWords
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
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

def residualAction (β β' u : ℝ) (d : ℕ) (U : Config n) :=
  actionChange β β' u U - actionCut β β' u d U

def factor (β β' u : ℝ) (d : ℕ) (U : Config n) : ℂ :=
  Real.exp (residualAction β β' u d U)

theorem factor_cont (n : ℕ) [NeZero n] (β β' u : ℝ) (d : ℕ) :
    Continuous (factor (n:=n) β β' u d) :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((change_continuous _ _ _ _).sub (cut_cont _ _ _ _ _)))

theorem factor_end (β β' u : ℝ) (d : ℕ) (U : Config n) :
    factor β β' u d U * tiltFactor (actionCut β β' u d) 1 U =
    tiltFactor (actionChange β β' u) 1 U := by
  simp only [factor,tiltFactor,residualAction,one_mul,← Complex.ofReal_mul,
    ← Real.exp_add,sub_add_cancel]

theorem exp_small {r : ℝ} (h : |r| ≤ 1/2) : |Real.exp r - 1| ≤ 2 * |r| := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-r)) (Real.exp_pos r).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at a
  have b : Real.exp r ≤ 2 := by nlinarith [le_abs_self r,Real.exp_pos r]
  apply abs_le.mpr
  constructor
  · linarith [Real.add_one_le_exp r,neg_le_abs r,abs_nonneg r]
  · nlinarith [mul_le_mul (le_abs_self r) b (Real.exp_pos r).le (abs_nonneg r)]

def smallHeatError (n : ℕ) (u : ℝ) := 5 * (pairCount n:ℝ) * Real.exp (-u) ≤ 1/2

theorem factor_error (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u)
    (hd : deep u d) (hr : smallHeatError n u) (β' : ℝ) :
    ‖factor β β' u d U - 1‖ ≤ 10 * (pairCount n:ℝ) * Real.exp (-u) := by
  have a := (error_action hn s hu β' d).trans (deep_bound hu hd n)
  rw [factor,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (exp_small (a.trans hr)).trans (by linarith)

#print axioms ThermalWords.residualAction
#print axioms ThermalWords.factor
#print axioms ThermalWords.factor_cont
#print axioms ThermalWords.factor_end
#print axioms ThermalWords.exp_small
#print axioms ThermalWords.smallHeatError
#print axioms ThermalWords.factor_error

end ThermalWords
end
