import ThermalWords.Tilt

/-! Compensate an arbitrary shift of the plaquette coupling. The ratio is defined continuously even on the zero set of the collar. -/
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

def plaquetteTotal (U : Config n) :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then traceReal (plaquette U x μ ν) / 2 else 0

theorem total_continuous (n : ℕ) [NeZero n] :
    Continuous fun U : Config n => plaquetteTotal U := by
  apply continuous_finset_sum
  intro x _
  apply continuous_finset_sum
  intro μ _
  apply continuous_finset_sum
  intro ν _
  by_cases t : μ < ν
  · simp only [if_pos t]
    exact (traceReal_continuous.comp (plaquette_continuous x μ ν)).div_const 2
  · simp [t,continuous_const]

theorem density_shift (β β' : ℝ) (U : Config n) :
    gaugeDensity β U * Real.exp ((β'-β) * plaquetteTotal U) = gaugeDensity β' U := by
  simp only [plaquetteTotal,gaugeDensity,Finset.mul_sum,Real.exp_sum]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  split
  · unfold plaquetteWeight
    rw [mul_right_comm,← Real.exp_add]
    congr 2
    ring
  · simp

def actionChange (β β' u : ℝ) (U : Config n) :=
  (β'-β) * plaquetteTotal U + Real.log (scalar U u)

theorem change_continuous (n : ℕ) [NeZero n] (β β' u : ℝ) :
    Continuous (actionChange (n:=n) β β' u) :=
  (continuous_const.mul (total_continuous n)).add
    ((ThermalWords.scalar_continuous n u).log (fun U => (scalar_pos U u).ne'))

theorem change_exact (β β' u : ℝ) (U : Config n) :
    gaugeDensity β U * Real.exp (actionChange β β' u U) = gaugeDensity β' U * scalar U u := by
  rw [actionChange,Real.exp_add,Real.exp_log (scalar_pos U u),← mul_assoc,density_shift]

#print axioms ThermalWords.plaquetteTotal
#print axioms ThermalWords.total_continuous
#print axioms ThermalWords.density_shift
#print axioms ThermalWords.actionChange
#print axioms ThermalWords.change_continuous
#print axioms ThermalWords.change_exact

end ThermalWords
end
