import ThermalWords.Remainder
import ThermalWords.Budget

/-! Source and weight errors in a single pointwise bound. It is independent of the comparison coupling and the value of the Pfaffian. -/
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

def nearby (β β' u : ℝ) (d : ℕ) (P : Config n → Obs n) (U : Config n) :=
  softValue P u 0 U * factor β β' u d U

theorem near_cont (g : P ∈ Good n) (β β' u : ℝ) (d : ℕ) :
    Continuous (nearby β β' u d P) :=
  (soft_continuous g u 0).mul (factor_cont n β β' u d)

omit [NeZero n] in
theorem total_nonneg (w : Obs n) : 0 ≤ totalCoeffs w :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

def totalSize (w : Obs n) := 11 * (pairCount n:ℝ) * totalCoeffs w

theorem near_error (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u)
    (hd : deep u d) (hr : smallHeatError n u) (β' : ℝ) (P : Config n → Obs n) :
    ‖nearby β β' u d P U - sharpValue P 0 U‖ ≤ totalSize (P U) * Real.exp (-u) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (softValue P u 0 U) _).trans ?_
  have e : ‖softValue P u 0 U‖ ≤ totalCoeffs (P U) :=
    coeff_bound (smooth_contraction U u (m:=0) (by norm_num)) _
  have k := sharp_cost s P hu (m:=0) (by norm_num)
  rw [sub_zero,abs_one,one_mul] at k
  rw [nearby,← mul_sub_one,norm_mul]
  have a := mul_le_mul e (factor_error hn s hu hd hr β') (norm_nonneg _) (total_nonneg _)
  have b := k.trans (mul_le_mul_of_nonneg_right (cost_le _) (Real.exp_pos _).le)
  refine (add_le_add a b).trans_eq ?_
  unfold totalSize
  ring

#print axioms ThermalWords.nearby
#print axioms ThermalWords.near_cont
#print axioms ThermalWords.total_nonneg
#print axioms ThermalWords.totalSize
#print axioms ThermalWords.near_error

end ThermalWords
end
