import BoundaryWords.SeaVacuum

/-! A time threshold in terms of one positive-sea moment. The cancellation of the original denominator can be read off before choosing a heat time. -/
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
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}
variable {η : ℝ}

def requirement (β m η : ℝ) (P : Config n → Obs n) : ℝ :=
  (pairCount n:ℝ) / m * (10 + 14 * (seaCost β m P / η))

def referenceTime (β m η : ℝ) (P : Config n → Obs n) :=
  Real.log (1 + requirement β m η P)

theorem requirement_nn (p : 0 < m) (e : 0 < η) (P : Config n → Obs n) (β : ℝ) :
    0 ≤ requirement β m η P := by
  have := seaCost_pos β m P
  unfold requirement
  positivity

theorem time_nn (p : 0 < m) (e : 0 < η) (P : Config n → Obs n) (β : ℝ) :
    0 ≤ referenceTime β m η P :=
  Real.log_nonneg (le_add_of_nonneg_right (requirement_nn p e P β))

theorem reference_ready (p : 0 < m) (e : 0 < η) (hu : referenceTime β m η P ≤ u) :
    0 ≤ u ∧ narrow n m u ∧ seaCost β m P * (14 * pairError n m u) ≤ η := by
  have q := (Real.log_le_iff_le_exp
    (show 0 < 1 + requirement β m η P from add_pos_of_pos_of_nonneg zero_lt_one
      (requirement_nn p e P β))).mp hu
  have a : 0 ≤ (pairCount n:ℝ)/m := by positivity
  have f := seaCost_pos β m P
  have s : 0 ≤ ((pairCount n:ℝ)/m) * (14 * (seaCost β m P / η)) := by positivity
  have j : pairError n m u = ((pairCount n:ℝ)/m) / Real.exp u := by
    rw [pairError,Real.exp_neg]
    ring
  refine ⟨(time_nn p e P β).trans hu,?_,?_⟩
  · rw [narrow,j,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    unfold requirement at q
    linarith
  · rw [j,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    have v : (pairCount n:ℝ)/m * (14 * (seaCost β m P/η)) ≤ Real.exp u := by
      unfold requirement at q
      linarith
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ e] at v
    linarith

#print axioms BoundaryWords.requirement
#print axioms BoundaryWords.referenceTime
#print axioms BoundaryWords.requirement_nn
#print axioms BoundaryWords.time_nn
#print axioms BoundaryWords.reference_ready

end BoundaryWords
end
