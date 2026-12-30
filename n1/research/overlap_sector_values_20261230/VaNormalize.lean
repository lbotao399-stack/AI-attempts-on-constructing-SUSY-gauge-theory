import VaClaim
import VaUnit

/-!
# Uniqueness and recovery from any one normalized test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

variable {z y : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {E : T.H → T.U.smooth}

theorem normalized_test (q : Values T E z) {k : Test} (h : ∫ x, k x = 1)
    (V : T.L) (v : T.H) : z V v = (E (T.field V k (E v)) : T.H) := by
  rw [q,h,one_smul]

theorem unique_values (p : Values T E z) (q : Values T E y) : z = y := by
  obtain ⟨_,_,h,_⟩ := unit_test
  apply LinearMap.ext
  intro V
  exact ContinuousLinearMap.ext fun v => (normalized_test p h _ _).trans (normalized_test q h _ _).symm

theorem fixed_pair (p : Projection T E) (q : Values T E z) {k : Test} (h : ∫ x, k x = 1)
    (V : T.L) (v w : T.H) :
    ⟪w,z V v⟫_ℂ = ⟪(proj T w : T.H),(T.field V k (proj T v) : T.H)⟫_ℂ := by
  rw [proj_unique p] at q
  rw [normalized_test q h,proj_adj]

#print axioms SectorValue.normalized_test
#print axioms SectorValue.unique_values
#print axioms SectorValue.fixed_pair
end SectorValue
