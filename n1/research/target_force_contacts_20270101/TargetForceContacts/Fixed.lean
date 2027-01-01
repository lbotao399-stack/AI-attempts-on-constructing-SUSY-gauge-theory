import TargetForceContacts.Color

/-! The repeated color index kills the incoming divergence, term by term for all turn angles. -/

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

theorem fixed_axis (b : Fin 3) (u : ℝ) :
    star (arc b u).val * pauli b * (arc b u).val = pauli b := by
  have e : pauli b * (arc b u).val = (arc b u).val * pauli b := by
    simp only [arc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  have a : star (arc b u).val * (arc b u).val = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel (arc b u))
  rw [mul_assoc, e, ← mul_assoc, a, one_mul]

theorem color_invariant (x : Paper.Lattice N) (b : Fin 3) (u : ℝ) (U : GaugeField (N*2)) :
    turnColor x μ a b (turnLink (fineSite (x - unitStep μ),μ) b u U) =
      turnColor x μ a b U := by
  unfold turnColor previous
  rw [links_turn, turnLink, Function.update_self]
  let g := fermionLinks U (x - unitStep μ, μ)
  change (1/2:ℂ) * trace (pauli a * (star ((arc b u).val * g.val) * pauli b *
    star (star ((arc b u).val * g.val)))) =
      (1/2:ℂ) * trace (pauli a * (star g.val * pauli b * star (star g.val)))
  rw [star_star, star_star, star_mul, mul_assoc (star g.val), mul_assoc,
    ← mul_assoc _ (arc b u).val, fixed_axis]
  rw [mul_assoc]

end
end TargetForceContacts

#print axioms TargetForceContacts.fixed_axis
#print axioms TargetForceContacts.color_invariant
