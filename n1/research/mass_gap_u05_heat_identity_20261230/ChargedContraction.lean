import ThermalWords.Coordinates
import ThermalWords.AllRanks
import XuGap.ActualU2VacuumSign

/-! The fixed charge and permutation of the physical lattice preserve norm bounds on the source kernel. -/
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

theorem charge_unit (n : ℕ) [NeZero n] : star (charge (n:=n)) * charge = 1 := by
  have e : star (charge (n:=n)) = (charge.map star)ᵀ := rfl
  rw [e,charge_real,charge_transpose,charge_eq]
  simp only [neg_mul,mul_neg,neg_neg]
  rw [mul_assoc,← mul_assoc chir J,chir_J_commute,mul_assoc J chir chir,actual_chir_sq,
    mul_one,J_square,neg_neg]

theorem charge_norm (n : ℕ) [NeZero n] : ‖charge (n:=n)‖ = 1 :=
  XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (charge_unit n)

def coordinates (S : Op n) := skewPart (orderedMatrix (charge*S))

theorem coordinates_bound (S : Op n) : ‖coordinates S‖ ≤ ‖S‖ := by
  refine (skew_bound _).trans ((reorder_bound (charge*S) (slotOrder n).symm).trans ?_)
  simpa only [charge_norm,one_mul] using norm_mul_le charge S

theorem coordinates_diff (S T : Op n) : ‖coordinates S - coordinates T‖ ≤ ‖S-T‖ := by
  unfold coordinates
  apply (skew_gap _ _).trans
  have e : orderedMatrix (charge*S) - orderedMatrix (charge*T) = orderedMatrix (charge*(S-T)) := by
    rw [mul_sub]
    rfl
  rw [e]
  apply (reorder_bound _ (slotOrder n).symm).trans
  simpa only [charge_norm,one_mul] using norm_mul_le charge (S-T)

theorem source_coordinates (S : Op n) (w : Fin k → Slot n) :
    source S w = value (coordinates S) (slotOrder n ∘ w) := by
  haveI : NeZero (slotCount n) :=
    ⟨by rw [slotCount_eq]; exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne n))⟩
  rw [source_value,coordinates,value,value,ordered_skewPart]

#print axioms ThermalWords.charge_unit
#print axioms ThermalWords.charge_norm
#print axioms ThermalWords.coordinates
#print axioms ThermalWords.coordinates_bound
#print axioms ThermalWords.coordinates_diff
#print axioms ThermalWords.source_coordinates

end ThermalWords
end
