import QlRows

/-!
# Algebra of linear combinations with conjugate coefficients
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C E F : Module.End ℂ T.U.smooth}

theorem Row.add (r : Row T A) (j : Row T C) : Row T (A + C) := by
  refine ⟨fun v h => by rw [LinearMap.add_apply,r.kills v h,j.kills v h,zero_add],?_⟩
  intro V
  obtain ⟨D,m⟩ := r.insert V
  obtain ⟨B,n⟩ := j.insert V
  refine ⟨D + B,fun g k u => ?_⟩
  simp only [LinearMap.add_apply,m g k u,n g k u,map_add]
  abel

theorem Row.scale (r : Row T A) (c : ℂ) : Row T (c • A) := by
  refine ⟨fun v h => by rw [LinearMap.smul_apply,r.kills v h,smul_zero],?_⟩
  intro V
  obtain ⟨D,m⟩ := r.insert V
  refine ⟨c • D,fun g k u => ?_⟩
  simp only [LinearMap.smul_apply,m g k u,map_smul,smul_add]

theorem Dual.add (p : Dual T A C) (q : Dual T E F) : Dual T (A + E) (C + F) := by
  intro v w
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,inner_add_right,p v w,q v w]

theorem Dual.scale (p : Dual T A C) (c : ℂ) : Dual T (c • A) (conj c • C) := by
  intro v w
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,inner_smul_right,
    p v w,starRingEnd_apply,star_star]

#print axioms ChargeLift.Row.add
#print axioms ChargeLift.Row.scale
#print axioms ChargeLift.Dual.add
#print axioms ChargeLift.Dual.scale
end ChargeLift
