import OsNeighborhood

/-!
# Uniform closeness of nearby slices of a path homotopy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K} {U : Set G}
variable [IsTopologicalGroup G] {x y : G}

theorem slice_near (D : Patch f U) {p q : Path x y} (H : p.Homotopy q) (t : I) :
    ∀ᶠ u in 𝓝 t, ∀ s : I, ((H.eval t) s)⁻¹ * H.eval u s ∈ U := by
  let w := fun z : I × I => (H (t,z.2))⁻¹ * H z
  have cw : Continuous w :=
    (H.continuous.comp (continuous_const.prodMk continuous_snd)).inv.mul H.continuous
  have h : ({t} : Set I) ×ˢ univ ⊆ w ⁻¹' U := by
    rintro ⟨a,s⟩ ⟨ht,_⟩
    change a = t at ht
    subst a
    change (H (t,s))⁻¹ * H (t,s) ∈ U
    simpa using D.one
  obtain ⟨A,B,o,_,a,b,m⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (D.opened.preimage cw) h
  filter_upwards [o.mem_nhds (a (mem_singleton t))] with u hu s
  exact m (a := (u,s)) ⟨hu,b (mem_univ _)⟩

#print axioms OsReflection.slice_near
end OsReflection
