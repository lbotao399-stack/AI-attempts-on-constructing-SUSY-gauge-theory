import VaNormalize
import VaRules

/-!
# Only compact supercharge relations are required to annihilate values
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem charge_right (r : Variations T) (a : Fin 2) (v w : T.U.smooth) :
    ⟪(w : T.H),(T.Q a v : T.H)⟫_ℂ = -⟪(T.Qb a w : T.H),(v : T.H)⟫_ℂ := by
  rw [← inner_conj_symm,← neg_eq_iff_eq_neg.mpr (r.star a w v),map_neg,inner_conj_symm]

theorem variation : VariationClaim := by
  intro T r E e z q a V
  obtain ⟨k,c,h,_⟩ := unit_test
  obtain ⟨u,t⟩ := r.variation a V k c
  have g (v : T.H) := r.kills _ (fixed_proj v) a
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    rw [fixed_pair e q h,← u,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      (g v).1,map_zero,sub_zero,charge_right r,(g w).2]
    simp
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    rw [fixed_pair e q h,← t,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      (g v).2,map_zero,sub_zero,r.star,(g w).1]
    simp

#print axioms SectorValue.charge_right
#print axioms SectorValue.variation
end SectorValue
