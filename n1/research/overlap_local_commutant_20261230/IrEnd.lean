import IrExtend
import IrCoefficient
import IrScalar
import MixEnd

/-!
# Irreducibility from the weak commutation test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem scalar : Claim := by
  intro T s B b
  obtain ⟨c,p⟩ := scalar_vacuum s b
  exact ⟨c,vacuum_scalar s b p⟩

theorem single : SingleClaim := by
  intro T s B
  refine ⟨fun h => scalar s B (single_to_poly s h),?_⟩
  rintro ⟨c,rfl⟩
  exact scalar_single s c

#print axioms LocalCommutant.scalar
#print axioms LocalCommutant.single
end LocalCommutant
