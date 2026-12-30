import GnLeft

/-!
# The descended action is multiplicative and cyclic
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

variable {H : Type} [AddCommGroup H] [Module ℂ H]
variable {q : localPoly T →ₗ[ℂ] H}
variable {π : localPoly T →ₗ[ℂ] Module.End ℂ (LinearMap.range q)}

theorem product (u : ∀ A B, π A (q.rangeRestrict B) = q.rangeRestrict (times A B))
    {A B Y : localPoly T} (e : Y.val = A.val * B.val) :
    π Y = π A * π B := by
  apply LinearMap.ext
  intro x
  obtain ⟨C,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q)) x
  rw [Module.End.mul_apply,u,u,u]
  apply congrArg q.rangeRestrict
  apply Subtype.ext
  change Y.val * C.val = A.val * (B.val * C.val)
  rw [e,mul_assoc]

theorem unit_action (u : ∀ A B, π A (q.rangeRestrict B) = q.rangeRestrict (times A B))
    {J : localPoly T} (j : J.val = 1) : π J = 1 ∧
    ∀ A : localPoly T, π A (q.rangeRestrict J) = q.rangeRestrict A := by
  constructor
  · apply LinearMap.ext
    intro x
    obtain ⟨A,rfl⟩ := (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q)) x
    rw [Module.End.one_apply,u]
    apply congrArg q.rangeRestrict
    exact Subtype.ext (by change J.val * A.val = A.val;rw [j,one_mul])
  · intro A
    rw [u]
    apply congrArg q.rangeRestrict
    exact Subtype.ext (by change A.val * J.val = A.val;rw [j,mul_one])

#print axioms SectorGNS.product
#print axioms SectorGNS.unit_action
end SectorGNS
