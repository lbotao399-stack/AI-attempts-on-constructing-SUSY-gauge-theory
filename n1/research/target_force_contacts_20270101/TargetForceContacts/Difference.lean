import TargetForceContacts.Law

/-! At nonzero weight the difference between the centered and the deleted expressions is precisely the tested gauge force. -/

namespace TargetForceContacts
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
variable (z : Paper.Lattice N) (μ : Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

def delta (w : Weight N) (U : GaugeField (N*2)) : Grassmann N :=
  centeredForce z μ a i y ρ σ t w U - signedPair (z,μ) a i y ρ σ t U

theorem per_configuration (β : ℝ) (hc : IsCutoff c)
    (hi : i.1 ≠ y) (d : GaugeField (N*2) → ℂ) (U : GaugeField (N*2)) :
    d U * law β c (delta z μ a i y ρ σ t (wilsonFamily N β hc)) U =
      integrand (opposite N) (wilsonFamily N β hc)
        (fun V => (d V • spectator i y ρ σ t V) *
          linkForce (opposite N) (wilsonFamily N β hc) z μ a V) U / vacuumZ N β c := by
  rw [← law_smul]
  change nativeDensity β c (d U • delta z μ a i y ρ σ t (wilsonFamily N β hc) U) U /
    vacuumZ N β c = nativeDensity β c ((d U • spectator i y ρ σ t U) *
      linkForce (opposite N) (wilsonFamily N β hc) z μ a U) U / vacuumZ N β c
  by_cases hw : wilsonWeight β c U = 0
  · simp only [nativeDensity, hw, Complex.ofReal_zero, zero_mul]
  rw [delta, split_force z μ a i y ρ σ t β hc hi U hw, add_sub_cancel_right, smul_mul_assoc]

end
end TargetForceContacts

#print axioms TargetForceContacts.delta
#print axioms TargetForceContacts.per_configuration
