import SeaDisk.Lowest
import SeaDisk.Quadratics

/-! Count zero eigenvalues of D†D including multiplicity. Each such factor contributes two powers of the physical mass. -/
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

def nullCount (U : Config n) : ℕ :=
  (Finset.univ.filter (fun j => eigenSquare U j = 0)).card

theorem quad_nonzero (x : ℝ) : massQuad x ≠ 0 := by
  intro h
  have g := quad_real x 1
  simp [h,massFactor] at g

theorem lowest_quad (x : ℝ) :
    (massQuad x).natTrailingDegree = if x=0 then 2 else 0 := by
  split
  · subst x
    simp only [massQuad,Complex.ofReal_zero,map_zero,sub_zero,Complex.ofReal_one,map_one,
      mul_one,zero_add,lowest_power X_ne_zero,natTrailingDegree_X,mul_one]
  · rename_i e
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_zero_eq_eval_zero,← Complex.ofReal_zero,quad_real]
    simpa [massFactor] using Complex.ofReal_ne_zero.mpr e

theorem fourth_nonzero (h : gaugeDensity β U ≠ 0) : fourthLine β U ≠ 0 := by
  apply mul_ne_zero
  · exact pow_ne_zero 4 (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h))
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => quad_nonzero _

theorem lowest_fourth (h : gaugeDensity β U ≠ 0) :
    (fourthLine β U).natTrailingDegree = 2 * nullCount U := by
  have g := C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h)
  rw [fourthLine,natTrailingDegree_mul (pow_ne_zero _ g)
    (Finset.prod_ne_zero_iff.mpr fun _ _ => quad_nonzero _),lowest_power g,
    natTrailingDegree_C,mul_zero,zero_add,lowest_prod _ _ (fun _ => quad_nonzero _),
    nullCount,Finset.card_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [lowest_quad]
  split <;> simp

#print axioms SeaDisk.nullCount
#print axioms SeaDisk.quad_nonzero
#print axioms SeaDisk.lowest_quad
#print axioms SeaDisk.fourth_nonzero
#print axioms SeaDisk.lowest_fourth

end SeaDisk
end
