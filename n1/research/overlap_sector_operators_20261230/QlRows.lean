import QlFixed
import QlRow

/-!
# The two rows, with the minus sign in the formal adjoint
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem direct (d : Data T) (a : Fin 2) : Row T (T.Q a) := by
  refine ⟨fun v h => (kills d v h a).1,?_⟩
  intro V
  exact ⟨T.δ a V,fun g h => insert_of_variation (d.variation a V g h).1⟩

theorem dotted (d : Data T) (a : Fin 2) : Row T (T.Qb a) := by
  refine ⟨fun v h => (kills d v h a).2,?_⟩
  intro V
  exact ⟨T.δb a V,fun g h => insert_of_variation (d.variation a V g h).2⟩

theorem Row.neg {A : Module.End ℂ T.U.smooth} (r : Row T A) : Row T (-A) := by
  refine ⟨fun v h => by rw [LinearMap.neg_apply,r.kills v h,neg_zero],?_⟩
  intro V
  obtain ⟨D,m⟩ := r.insert V
  refine ⟨-D,fun g k u => ?_⟩
  simp only [LinearMap.neg_apply,m g k u,map_neg,neg_add]

theorem Dual.symm {A C : Module.End ℂ T.U.smooth} (e : Dual T A C) : Dual T C A := by
  intro v w
  simpa only [inner_conj_symm] using congrArg conj (e w v).symm

theorem dual_row (d : Data T) (a : Fin 2) : Dual T (T.Q a) (-T.Qb a) := by
  intro v w
  rw [star_other d a,LinearMap.neg_apply,Submodule.coe_neg,inner_neg_left]

#print axioms ChargeLift.direct
#print axioms ChargeLift.dotted
#print axioms ChargeLift.Row.neg
#print axioms ChargeLift.Dual.symm
#print axioms ChargeLift.dual_row
end ChargeLift
