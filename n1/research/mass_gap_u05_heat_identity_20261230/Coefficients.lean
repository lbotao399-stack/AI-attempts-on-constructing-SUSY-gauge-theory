import ThermalWords.Monomial

/-! Explicit source bounds from the original ordered coefficient expansion. Terms above top degree carry zero derivative cost. -/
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
open XuGap.ActualU2VacuumSign XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
open XuGap.OriginalMeasure
variable {S T : Op n} {k : ℕ}

def coeffs (w : Obs n) : FreeMonoid (Slot n) →₀ ℂ :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid w

def totalCoeffs (w : Obs n) := ∑ l ∈ (coeffs w).support, ‖coeffs w l‖

def pairCost (w : Obs n) := ∑ l ∈ (coeffs w).support,
  ‖coeffs w l‖ * (((slotCount n - l.toList.length)/2:ℕ):ℝ)

theorem coeff_read (S : Op n) (w : Obs n) :
    berezinOf (charge*S) w = ∑ l ∈ (coeffs w).support,
      coeffs w l * berezinOf (charge*S) (mon l.toList) := by
  simp only [berezinOf_mon]
  simp only [berezinOf,LinearMap.comp_apply,Finsupp.linearCombination_apply,
    Finsupp.sum,smul_eq_mul,coeffs]
  rfl

theorem coeff_bound (h : ‖S‖ ≤ 1) (w : Obs n) :
    ‖berezinOf (charge*S) w‖ ≤ totalCoeffs w := by
  rw [coeff_read,totalCoeffs]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound h _)

theorem coeff_lipschitz (h : ‖S‖ ≤ 1) (g : ‖T‖ ≤ 1) (w : Obs n) :
    ‖berezinOf (charge*S) w - berezinOf (charge*T) w‖ ≤ pairCost w * ‖S-T‖ := by
  rw [coeff_read S,coeff_read T,← Finset.sum_sub_distrib,pairCost,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mon_lipschitz h g _) (norm_nonneg _)

#print axioms ThermalWords.coeffs
#print axioms ThermalWords.totalCoeffs
#print axioms ThermalWords.pairCost
#print axioms ThermalWords.coeff_read
#print axioms ThermalWords.coeff_bound
#print axioms ThermalWords.coeff_lipschitz

end ThermalWords
end
