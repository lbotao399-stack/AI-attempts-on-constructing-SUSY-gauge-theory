import FdPair
import FdLorentz

/-!
# Spin parity and the spacelike even and odd exchange identities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem graded : GradedClaim := by
  intro T W d b a l h
  refine ⟨?_,?_,?_⟩
  · intro V f v
    exact l V (-1) (-1) f f conj_neg_one (fun x => by rw [lorentz_neg_one]) v
  · intro V Z e f g t
    simpa only [one_smul] using pair W d b a V Z 1 (h.1 V Z e) f g t
  · intro V Z e r f g t
    refine (pair W d b a V Z (-1) (h.2 V Z e r) f g t).trans ?_
    apply LinearMap.ext
    intro v
    rw [LinearMap.smul_apply,LinearMap.neg_apply,neg_one_smul]

#print axioms FieldReconstruction.graded
end FieldReconstruction
