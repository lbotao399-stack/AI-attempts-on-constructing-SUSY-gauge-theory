import QlSeparate

/-!
# Separation of a closed subspace of the product via the quotient norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem detect (G : Submodule ℂ (H × H)) (k : IsClosed (G : Set (H × H)))
    {p : H × H} (h : p ∉ G) :
    ∃ u w : H, (∀ q ∈ G, ⟪u,q.1⟫_ℂ + ⟪w,q.2⟫_ℂ = 0) ∧
      ⟪u,p.1⟫_ℂ + ⟪w,p.2⟫_ℂ ≠ 0 := by
  letI : IsClosed (G : Set (H × H)) := k
  let Q := G.mkQ.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le G x)
  have n : Q p ≠ 0 := fun b => h ((Submodule.Quotient.mk_eq_zero G).mp b)
  obtain ⟨g,_,e⟩ := exists_dual_vector ℂ (Q p) n
  obtain ⟨u,w,t⟩ := split (g.comp Q)
  refine ⟨u,w,fun q m => ?_,?_⟩
  · have z : Q q = 0 := (Submodule.Quotient.mk_eq_zero G).mpr m
    rw [← t,ContinuousLinearMap.comp_apply,z,map_zero]
  · rw [← t,ContinuousLinearMap.comp_apply,e]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr n)

#print axioms ChargeLift.detect
end ChargeLift
