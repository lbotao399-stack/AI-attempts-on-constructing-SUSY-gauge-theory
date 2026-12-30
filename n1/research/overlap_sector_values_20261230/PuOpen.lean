import PuBase

/-!
# Scalar multiples and shifts need no spacelike locality
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem multiple (s : Seed T) (z : ℂ) : Single T (z • (1 : T.H →L[ℂ] T.H)) := by
  intro V f g _ r v _ w _
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right,
    s.field_star V f g r v w]

theorem plus {B C : T.H →L[ℂ] T.H} (p : Single T B) (q : Single T C) :
    Single T (B+C) := by
  intro V f g a r v hv w hw
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
    inner_add_right,p V f g a r v hv w hw,q V f g a r v hv w hw]

#print axioms SectorPurity.multiple
#print axioms SectorPurity.plus
end SectorPurity
