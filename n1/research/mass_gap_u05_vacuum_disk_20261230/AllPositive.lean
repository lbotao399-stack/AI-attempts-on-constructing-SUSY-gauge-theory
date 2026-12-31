import SeaDisk.Capacity

/-! The scalar massless moment has the same norm before and after placing the norm inside the original SU(2) gauge integral. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}
open Finset
variable {j : ℕ}

theorem pair_positive (he : Even n) (β : ℝ) (U : Config n) (j : ℕ) :
    0 ≤ pairWeight β U j := by
  rcases le_or_gt j (pairCount n) with t|t
  · exact pair_nonnegative he β U t
  · rw [pair_zero β U t]

theorem massless_positive (he : Even n) (β : ℝ) (j : ℕ) :
    amplitude n β j =
      ((∫ U : Config n, ‖pairWeight β U j‖ ∂linkMeasure n) /
       ‖denominator (n:=n) β 0‖:ℝ) := by
  have a : (fun U : Config n => pairWeight β U j) = fun U => (‖pairWeight β U j‖:ℂ) :=
    _root_.funext fun U => axis_norm (pair_positive he β U j)
  change (∫ U : Config n, pairWeight β U j ∂linkMeasure n) / denominator (n:=n) β 0 = _
  rw [a,integral_complex_ofReal,axis_norm (sea_constant he β),Complex.ofReal_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem amplitude_pos (he : Even n) (β : ℝ) (j : ℕ) : 0 ≤ amplitude n β j := by
  rw [massless_positive he]
  exact pos_real (div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _))

theorem amplitude_re (he : Even n) (β : ℝ) (j : ℕ) :
    (amplitude n β j).re = ‖amplitude n β j‖ := by
  conv_lhs => rw [axis_norm (amplitude_pos he β j),Complex.ofReal_re]

theorem amplitude_zero (β : ℝ) (e : pairCount n < j) : amplitude n β j = 0 := by
  change (∫ U : Config n, pairWeight β U j ∂linkMeasure n) / denominator (n:=n) β 0 = _
  simp only [pair_zero β _ e,integral_zero,zero_div]

#print axioms SeaDisk.pair_positive
#print axioms SeaDisk.massless_positive
#print axioms SeaDisk.amplitude_pos
#print axioms SeaDisk.amplitude_re
#print axioms SeaDisk.amplitude_zero

end SeaDisk
end
