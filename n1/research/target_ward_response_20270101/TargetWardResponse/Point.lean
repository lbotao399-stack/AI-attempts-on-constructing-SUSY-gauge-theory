import TargetWardResponse.Raw

/-! The raw shifted term vanishes pointwise after the Grassmann integral at distinct sites, even on the zero locus. -/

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

theorem fermion_raw (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    pairForm (opposite N) U * raw β c U = (-price β c 0 U) • (1 : FieldOp N) := by
  change (C₀ * actualD U) * _ = _
  rw [mul_assoc, raw_equation β hc, Matrix.mul_smul, field_square, smul_neg, neg_smul]

theorem slope_mark (M : FieldOp N) (i : Component N) (β : ℝ) (c : SU2 → ℝ)
    (U : GaugeField (N*2)) :
    nativeDensity β c (∑ j, M i j • spectator j y ρ σ t U) U / vacuumZ N β c =
      ∑ l, letter y ρ σ t U l * (M * raw β c U) i l := by
  simp only [spectator, ← actual, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, TargetMassCoefficients.raw_apply, nativeDensity, Finset.mul_sum,
    mul_smul_comm, map_sum, map_smul, smul_eq_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem slope_value (i : Component N) (β : ℝ) (hc : IsCutoff c)
    (U : GaugeField (N*2)) :
    nativeDensity β c (latticeField y U (.strength ρ σ t) *
      slopeForm (pairForm (opposite N) U) i) U / vacuumZ N β c =
      letter y ρ σ t U i * (-price β c 0 U) := by
  by_cases h : wilsonWeight β c U = 0
  · simp [nativeDensity, price, jetDensity, h]
  have e : (pairForm (opposite N) U)ᵀ = -pairForm (opposite N) U :=
    (skew_directions (opposite N) (fermionLinks U) ((wilsonFamily N β hc).regular U h)).1
  rw [reorder_slope y ρ σ t _ e, slope_mark, fermion_raw β hc]
  simp [Matrix.one_apply, mul_ite]

end
end TargetWardResponse

#print axioms TargetWardResponse.fermion_raw
#print axioms TargetWardResponse.slope_mark
#print axioms TargetWardResponse.slope_value
