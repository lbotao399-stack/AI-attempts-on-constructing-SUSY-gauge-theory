import TargetOverlapRow.Contact

/-! The two contact terms in the single strength reading reduce to one raw row, also on the zero-weight set. -/

namespace TargetOverlapRow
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
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def signedPair (U : GaugeField (N*2)) : Grassmann N :=
  together e a i (fun V => latticeField y V (.strength ρ σ t)) U

def signedValue (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : ℂ :=
  nativeDensity β c (signedPair e a i y ρ σ t U) U / vacuumZ N β c

theorem combine (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2))
    (hw : wilsonWeight β c U ≠ 0) :
    signedPair e a i y ρ σ t U =
      ∑ k, follow e a (letter y ρ σ t) U k • (gluino i * gluino k) := by
  rw [signedPair, same_rule e a i _ β hc U hw, Finset.sum_comm]
  simp only [differentiating, mul_smul_comm, mul_one, smul_smul, follow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

theorem payment (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    signedValue e a i y ρ σ t β c U =
      ∑ k, follow e a (letter y ρ σ t) U k * raw β c U i k := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [signedValue, TargetMassCoefficients.raw_apply, nativeDensity, hw]
  rw [signedValue, combine e a i y ρ σ t β hc U hw]
  simp only [TargetMassCoefficients.raw_apply, nativeDensity, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem signed_reading (β : ℝ) (c : SU2 → ℝ) :
    (∫ U, signedValue e a i y ρ σ t β c U ∂gaugeMeasure (N*2)) =
      expectation β c (signedPair e a i y ρ σ t) := by
  unfold signedValue
  rw [integral_div]
  rfl

end
end TargetOverlapRow

#print axioms TargetOverlapRow.signedPair
#print axioms TargetOverlapRow.signedValue
#print axioms TargetOverlapRow.combine
#print axioms TargetOverlapRow.payment
#print axioms TargetOverlapRow.signed_reading
