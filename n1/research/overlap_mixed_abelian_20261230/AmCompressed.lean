import AmParityImpl
import AmExchange
import AmApproaching

/-!
# Compression, odd vanishing, commutativity and cyclicity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}


theorem compressed : Compressed := by
  intro T s a E p
  rw [proj_unique p]
  exact ⟨fun _ r => no_odd s a r,fun _ h _ k _ u => commute_proj s a h k u,
    fun _ h _ d => approximate s h d⟩

theorem canonical (T : Theory) : Projection T (proj T) :=
  fun v => ⟨fixed_proj v,fun _ h => test_proj h v⟩

#print axioms MixedVacuum.compressed
#print axioms MixedVacuum.canonical
end MixedVacuum
