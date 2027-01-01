import TargetWardResponse.Point

/-! The centered shift uses the actual row of the same pair form. The spin sum does not change the Wilson law. -/

namespace TargetWardResponse
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts
variable (x : Paper.Lattice N) (α : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)
local notation "C₀" => onSpin (N := N) chargeConj

theorem spin_row (D : FieldOp N) (s : Fin 4) (a : Fin 3) (j : Component N) :
    (C₀ * D) (x,s,a) j = ∑ u, chargeConj s u * D (x,u,a) j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onSpin, Matrix.one_apply, ite_mul, mul_ite]

def shiftCentered (β : ℝ) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ s, ∑ a, ∑ u, (gluinoShift β x α s a U * chargeConj s u) •
    fermionSite (x,u,a) y ρ σ t U

theorem actual_shift (β : ℝ) (U : GaugeField (N*2)) :
    shiftCentered x α y ρ σ t β U =
      ∑ s, ∑ a, gluinoShift β x α s a U • ∑ j, pairForm (opposite N) U (x,s,a) j •
        ∑ l, letter y ρ σ t U l • wick j l := by
  unfold shiftCentered
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [pairForm, spin_row, Finset.sum_smul]
  simp only [Finset.smul_sum, smul_smul,
    fermionSite, mark, eqMark, Matrix.of_apply, actualD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_assoc]
  rfl

theorem raw_shift_zero (β : ℝ) (hc : IsCutoff c) (h : x ≠ y) (U : GaugeField (N*2)) :
    law β c (shiftRaw x α y ρ σ t β) U = 0 := by
  have a : ∀ (s : Fin 4) (b : Fin 3),
      nativeDensity β c (latticeField y U (.strength ρ σ t) *
        slopeForm (pairForm (opposite N) U) (x,s,b)) U / vacuumZ N β c = 0 :=
    fun s b => by rw [slope_value y ρ σ t _ β hc]; simp [letter,h]
  unfold shiftRaw
  rw [law_sum]
  exact Finset.sum_eq_zero fun s _ => by
    rw [law_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [law_smul]
      exact mul_eq_zero_of_right _ (a s b)

end
end TargetWardResponse

#print axioms TargetWardResponse.spin_row
#print axioms TargetWardResponse.shiftCentered
#print axioms TargetWardResponse.actual_shift
#print axioms TargetWardResponse.raw_shift_zero
