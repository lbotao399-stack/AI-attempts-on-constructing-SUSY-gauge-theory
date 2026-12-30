import MixLocal

/-!
# Moving the fixed field to the test vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem adjoint_step {A D B C : Module.End ℂ T.U.smooth} {v w : T.U.smooth}
    (d : ∀ᶠ i in F, shifted T A (X i) (B v) = B (shifted T D (X i) v))
    (h : ∀ u, ⟪(w : T.H),(B u : T.H)⟫_ℂ = ⟪(C w : T.H),(u : T.H)⟫_ℂ)
    (p : ⟪(T.Ω : T.H),(D T.Ω : T.H)⟫_ℂ = ⟪(T.Ω : T.H),(A T.Ω : T.H)⟫_ℂ)
    (z : Cluster T D v (C w) F X) : Cluster T A (B v) w F X := by
  unfold Cluster at *
  rw [h,← p]
  apply z.congr'
  filter_upwards [d] with i hi
  rw [hi,h]

#print axioms SpacetimeMixing.adjoint_step
end SpacetimeMixing
