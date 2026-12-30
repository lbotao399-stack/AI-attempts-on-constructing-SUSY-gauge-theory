import SiPairs

/-!
# An asymmetric cut gives opposite sets of the same positive mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : C(X,ℂ)} {σ : X ≃ₜ X}

theorem cut (p : MeasurePreserving σ μ μ) (s : ∀ x, f (σ x) = -f x)
    {P : ℂ → Prop} (h : ∀ z, P z → ¬P (-z))
    (a : MeasurableSet {x | P (f x)})
    (m : 0 < μ ({x | P (f x)} ∪ {x | P (-f x)})) :
    Exchange μ f σ {x | P (f x)} {x | P (-f x)} := by
  let A := {x | P (f x)}
  let B := {x | P (-f x)}
  have u : σ ⁻¹' A = B := by ext; simp only [A,B,mem_preimage,mem_setOf_eq,s]
  have v : σ ⁻¹' B = A := by ext; simp only [A,B,mem_preimage,mem_setOf_eq,s,neg_neg]
  have b : MeasurableSet B := u ▸ p.measurable a
  have e : μ A = μ B := (p.measure_preimage a.nullMeasurableSet).symm.trans (congrArg μ u)
  have n : 0 < μ A := by
    apply pos_iff_ne_zero.mpr
    intro r
    exact m.ne' (measure_union_null r (e.symm.trans r))
  have j (z : ℂ) (k : P z) : z ≠ 0 := by
    rintro rfl
    exact h _ k (by simpa only [neg_zero] using k)
  refine ⟨a,b,Set.disjoint_left.mpr (fun x x₁ x₂ => h _ x₁ x₂),u,v,n,e,?_⟩
  intro x i y w
  refine ⟨j _ i,neg_ne_zero.mp (j _ w),fun r => h _ i ?_⟩
  rwa [r]

#print axioms SectorSign.cut
end SectorSign
