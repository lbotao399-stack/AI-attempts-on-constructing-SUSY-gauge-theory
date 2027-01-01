import TargetForceContacts.Fixed

/-! The tested spectator is stationary under a disjoint turn. A transported coefficient can be retained inside the observable. -/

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

variable (d : GaugeField (N*2) → ℂ)

theorem field_smooth :
    Smooth fun U : GaugeField (N*2) => latticeField y U (.strength ρ σ t) :=
  Smooth.sum _ fun b => (strength_smooth y ρ σ b).smul (smooth_const _)

theorem test_smooth (hd : Smooth d) :
    Smooth fun U => d U • spectator i y ρ σ t U :=
  hd.smul ((field_smooth y ρ σ t).map (LinearMap.mulLeft ℂ (gluino i)))

theorem test_flat (hd : Smooth d)
    (fd : ∀ u U, d (turnLink (fineSite z,μ) a u U) = d U)
    (hz : z ≠ y) (U : GaugeField (N*2)) :
    linkSlope (fineSite z,μ) a (fun V => d V • spectator i y ρ σ t V) U = 0 := by
  apply (test_smooth i y ρ σ t d hd).slope_eq
  have h := (field_smooth y ρ σ t).slope (fineSite z,μ) a U
  rw [strength_far hz] at h
  have e := (h.map (LinearMap.mulLeft ℂ (gluino i))).map (d U • LinearMap.id)
  rw [map_zero,map_zero] at e
  simp only [fd]
  exact e

end
end TargetForceContacts

#print axioms TargetForceContacts.field_smooth
#print axioms TargetForceContacts.test_smooth
#print axioms TargetForceContacts.test_flat
