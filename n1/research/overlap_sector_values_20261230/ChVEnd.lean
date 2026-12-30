import ChVTarget
import ChVReal
import ChVDisintegration

/-!
# The mixed chiral moment theorem, including existence of all spectral operators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem spin : SpinClaim := by
  intro T a i v
  rw [a,inv_neg_one]
  fin_cases i <;> simp [Fin.sum_univ_two,Matrix.one_apply]

theorem construct : Target := by
  intro T s g d u b r
  have p := canonical T
  obtain ⟨z,q,_⟩ := SectorValue.values_unique (T := T) s.field_trans
    (SectorValue.on_fixed b) _ p
  obtain ⟨⟨B⟩,h⟩ := symbols s d
  obtain ⟨D,j,_⟩ := h B
  exact ⟨_,z,B,D,p,q,j,realtime s g d u b r _ p z q,
    fun V c => ⟨ordered_product s g d u b r _ p z q B D j V c,
      points s g d u b r _ p z q B D j V c⟩⟩

#print axioms ChiralValues.spin
#print axioms ChiralValues.construct
end ChiralValues
