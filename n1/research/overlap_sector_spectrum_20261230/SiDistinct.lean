import SiScalar

/-!
# There is no nonzero bounded intertwiner, even under weak local tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

variable {Y : Theory} {c d : ℂ}

theorem disjoint_fields (r : PureValue T c) (s : PureValue Y d) (ne : c ≠ d) :
    DisjointFields T Y := by
  intro B q
  apply DFunLike.coe_injective
  refine Continuous.ext_on r.1.total B.continuous
    (0 : T.H →L[ℂ] Y.H).continuous ?_
  rintro _ ⟨v,p,rfl⟩
  apply MixedVacuum.total s.1
  intro A e
  change ⟪(A Y.Ω : Y.H),B (v : T.H)⟫_ℂ = ⟪(A Y.Ω : Y.H),(0 : Y.H)⟫_ℂ
  rw [inner_zero_right]
  exact matrix_zero r s ne q p ((vector_iff _).mpr ⟨A,e,rfl⟩)

theorem distinct : DistinctClaim := by
  intro T Y c d r s ne
  have z := disjoint_fields r s ne
  refine ⟨z,disjoint_fields s r ne.symm,?_⟩
  rintro ⟨U,q⟩
  let B := U.toContinuousLinearEquiv.toContinuousLinearMap
  have k : WeakMap T Y B := by
    intro f g a e v _ w _
    obtain ⟨u,m,b⟩ := q v
    change ⟪(w : Y.H),U (T.field T.φ f v)⟫_ℂ = ⟪_,U (v : T.H)⟫_ℂ
    rw [b f a,← m,s.1.field_star _ _ _ e]
  have t : ‖B T.Ω‖ = 1 := (U.norm_map _).trans r.2.2.1
  rw [z B k,ContinuousLinearMap.zero_apply,norm_zero] at t
  exact zero_ne_one t

#print axioms SectorSign.disjoint_fields
#print axioms SectorSign.distinct
end SectorSign
