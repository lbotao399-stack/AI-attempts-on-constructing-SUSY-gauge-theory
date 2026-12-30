import MassLift.Roster
import MassLift.Regulators
import MassLift.CommonBounds
import MassLift.Limits
import MassLift.Join
import LatticeDag.Root

/-! At the named hypotheses of the lattice proof, the tests are necessary and sufficient. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open LatticeDag.BoundsSplit
variable {P : Programme} {E : FieldNodes.Euclid P} {X : Auxiliary P} {D : Notes P.tr}

theorem bounds (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D) :
    BoundsSplit.Leaves P.R (tiedScalar P.R D) D :=
  ⟨h.grid, r.conventions, gridTranslation_of_raw h.translation r.shift.translation,
   h.reflection,h.filled,h.mass⟩

theorem read_bounds (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D) : FixedReadings P :=
  bounded_ordinary r.conventions.span (separate_ordinary P.R) (unit_bounds (bounds h r))

theorem criterion (fr : FieldNodes.FreeLimit P E)
    (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D) :
    LatticeDag.Xi.MassZero X ↔ Sampled X :=
  sampled_iff fr r.plus (read_bounds h r) (align r h.mass).words

/-- The same six probes for all admissible auxiliary data over the given
programme. They may depend on the selected ordinary limit. -/
theorem fixed_six (fr : FieldNodes.FreeLimit P E) :
    ∃ F : Panel P, Complete F ∧ ∀ (D : Notes P.tr) (X : Auxiliary P),
      BoundsLeaves P.R D → OneMap.Renorm X D →
      (LatticeDag.Xi.MassZero X ↔ SixTests X F) := by
  obtain ⟨F,hF⟩ := six_tests fr
  exact ⟨F,hF,fun _ _ h r => six_iff fr r.plus (read_bounds h r) (align r h.mass).words hF⟩

theorem sample_of_top (fr : FieldNodes.FreeLimit P E)
    (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D) (same : SameTop X) :
    Sampled X :=
  (criterion fr h r).1 (massZero r h.mass fr same)

theorem sample_of_close (fr : FieldNodes.FreeLimit P E)
    (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D) (m : CloseSolutions X) :
    Sampled X :=
  (criterion fr h r).1 (close_mass m (read_bounds h r) (align r h.mass).words)

theorem sample_of_scaled {u : ℕ → ℕ → ℝ} (fr : FieldNodes.FreeLimit P E)
    (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D) (top : ScaledTop X u) (hu : Unity u) :
    Sampled X :=
  (criterion fr h r).1 ((align r h.mass).scaled_mass (read_bounds h r) top hu fr)

theorem sample_of_slots (fr : FieldNodes.FreeLimit P E)
    (h : BoundsLeaves P.R D) (r : OneMap.Renorm X D)
    (k : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
      P.R.ren i N V.val [] - ((1 - P.tr.m i N)⁻¹ : ℝ) •
        X.R0.ren i N V.val [] ∈ polyDim 5) :
    Sampled X :=
  sample_of_scaled fr h r (scaled_two_slots k) (twoSlots_unity P.tr)

#print axioms MassLift.bounds
#print axioms MassLift.read_bounds
#print axioms MassLift.criterion
#print axioms MassLift.fixed_six
#print axioms MassLift.sample_of_top
#print axioms MassLift.sample_of_close
#print axioms MassLift.sample_of_scaled
#print axioms MassLift.sample_of_slots

end MassLift
end
