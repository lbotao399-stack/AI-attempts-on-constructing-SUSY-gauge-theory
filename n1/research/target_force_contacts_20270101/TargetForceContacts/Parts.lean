import TargetForceContacts.Difference

/-! Integration by parts on the actual Wilson law, before summing any transported indices. -/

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

def zeroMean (F : GaugeField (N*2) → ℂ) : Prop :=
  Integrable F (gaugeMeasure (N*2)) ∧ (∫ U, F U ∂gaugeMeasure (N*2)) = 0

theorem parts (β : ℝ) (hc : IsCutoff c) (hi : i.1 ≠ y) (hz : z ≠ y)
    (d : GaugeField (N*2) → ℂ) (hd : Smooth d)
    (fd : ∀ u U, d (turnLink (fineSite z,μ) a u U) = d U) :
    zeroMean fun U => d U * law β c (delta z μ a i y ρ σ t (wilsonFamily N β hc)) U := by
  have p := link_identity (opposite N) (wilsonFamily N β hc)
    (wilson_smooth β hc) (test_smooth i y ρ σ t d hd) z μ a
  simp only [test_flat z μ a i y ρ σ t d hd fd hz, zero_add] at p
  simp only [zeroMean, per_configuration z μ a i y ρ σ t β hc hi d]
  exact ⟨p.1.div_const _, by rw [integral_div, p.2, zero_div]⟩

theorem forward (β : ℝ) (hc : IsCutoff c) (hi : i.1 ≠ y) (hz : z ≠ y) :
    zeroMean (law β c (delta z μ a i y ρ σ t (wilsonFamily N β hc))) := by
  simpa only [one_mul] using parts z μ a i y ρ σ t β hc hi hz (fun _ => 1)
    (smooth_const _) (fun _ _ => rfl)

theorem backward (x : Paper.Lattice N) (b : Fin 3) (β : ℝ) (hc : IsCutoff c)
    (hi : i.1 ≠ y) (hx : x - unitStep μ ≠ y) :
    zeroMean fun U => turnColor x μ a b U *
      law β c (delta (x-unitStep μ) μ b i y ρ σ t (wilsonFamily N β hc)) U :=
  parts _ μ b i y ρ σ t β hc hi hx _ (color_smooth μ a x b) (color_invariant μ a x b)

end
end TargetForceContacts

#print axioms TargetForceContacts.zeroMean
#print axioms TargetForceContacts.parts
#print axioms TargetForceContacts.forward
#print axioms TargetForceContacts.backward
