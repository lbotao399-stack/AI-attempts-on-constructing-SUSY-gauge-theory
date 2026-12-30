import GaOrbit

/-!
# Old-field covariance on the whole smooth domain without a label adjoint assumption
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L} {G : T.H ≃ₗᵢ[ℂ] T.H}

theorem test_image (h : Total T M) (m : Implements T M γ G) {u v : T.H}
    (r : ∀ l, Allowed T M l → ⟪result T (changeLabels T γ l),u⟫_ℂ =
      ⟪result T (changeLabels T γ l),v⟫_ℂ) : u = v := by
  apply G.symm.injective
  apply test_words h
  intro l k
  rw [← G.inner_map_map,← G.inner_map_map (result T l) (G.symm v),
    G.apply_symm_apply,G.apply_symm_apply,m l k]
  exact r l k

theorem insertion (m : Implements T M γ G)
    {V : T.L} (a : V ∈ M) {f : Test} (b : HasCompactSupport f) {l} (c : Allowed T M l) :
    G (T.field V f (word T l T.Ω)) =
      (T.field (γ V) f (word T (changeLabels T γ l) T.Ω) : T.H) := by
  have w : Allowed T M ((V,f) :: l) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl|k
    · exact ⟨a,b⟩
    · exact c _ k
  exact m _ w

theorem adjoint_on_words (s : Seed T) (h : Total T M) (m : Implements T M γ G)
    {V : T.L} (a : V ∈ M) {f : Test} (b : HasCompactSupport f) {l} (c : Allowed T M l) :
    G (T.field (T.star V) (Deriv.cj f) (word T l T.Ω)) =
      (T.field (T.star (γ V)) (Deriv.cj f) (word T (changeLabels T γ l) T.Ω) : T.H) := by
  apply test_image h m
  intro k t
  rw [← m k t,G.inner_map_map,m k t]
  rw [← inner_conj_symm,← inner_conj_symm (result T (changeLabels T γ k))]
  change conj ⟪(T.field (T.star V) (Deriv.cj f) (word T l T.Ω) : T.H),(word T k T.Ω : T.H)⟫_ℂ =
    conj ⟪(T.field (T.star (γ V)) (Deriv.cj f) (word T (changeLabels T γ l) T.Ω) : T.H),
      (word T (changeLabels T γ k) T.Ω : T.H)⟫_ℂ
  rw [← s.field_star V f _ (Deriv.cj_apply f),← s.field_star (γ V) f _ (Deriv.cj_apply f)]
  have q : G (word T l T.Ω) = (word T (changeLabels T γ l) T.Ω : T.H) := m l c
  rw [← q,← insertion m a b t,G.inner_map_map]

theorem transform_field (s : Seed T) (h : Total T M) (m : Implements T M γ G)
    {v w : T.U.smooth} (k : (w : T.H) = G (v : T.H))
    {V : T.L} (a : V ∈ M) {f : Test} (b : HasCompactSupport f) :
    G (T.field V f v) = (T.field (γ V) f w : T.H) := by
  apply test_image h m
  intro l c
  rw [← m l c,G.inner_map_map,m l c]
  unfold result
  rw [s.field_star V f _ (Deriv.cj_apply f),s.field_star (γ V) f _ (Deriv.cj_apply f),
    ← adjoint_on_words s h m a b c,k,G.inner_map_map]

theorem action : VacuumClaim := by
  intro T M γ s h g G m
  let A := G.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨vacuum_fixed m,fourth (B := A) h g m,translation s h m,fun _ p => project_eq s h m p,?_⟩
  intro v
  have k : G v ∈ T.U.smooth := preserves (B := A) (translation s h m) v
  exact ⟨⟨_,k⟩,rfl,fun _ a _ b => transform_field s h m rfl a b⟩

#print axioms SectorSymmetry.test_image
#print axioms SectorSymmetry.insertion
#print axioms SectorSymmetry.adjoint_on_words
#print axioms SectorSymmetry.transform_field
#print axioms SectorSymmetry.action
end SectorSymmetry
