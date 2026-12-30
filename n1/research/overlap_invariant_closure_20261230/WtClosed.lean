import WtCorners
import WtPair

/-!
# Transport of the weak test under simultaneous finite approximation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


theorem pair_limit (B : T.H →L[ℂ] T.H)
    (h : ∀ n : ℕ, ∀ v w : Fin n → T.H, ∀ ε : ℝ, 0 < ε →
      ∃ C, Single T C ∧ ∀ i, ‖⟪w i,B (v i)⟫_ℂ - ⟪w i,C (v i)⟫_ℂ‖ < ε) : Single T B := by
  intro V f g hf hg v hv w hw
  let a : T.H := T.field V f v
  let b : T.H := T.field (T.star V) g w
  change ⟪(w : T.H),B a⟫_ℂ = ⟪b,B (v : T.H)⟫_ℂ
  by_contra ne
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let δ := ‖⟪(w : T.H),B a⟫_ℂ - ⟪b,B (v : T.H)⟫_ℂ‖ / 2
  obtain ⟨C,q,r⟩ := h 2 ![a,(v : T.H)] ![(w : T.H),b] δ (half_pos p)
  have h₁ : ‖⟪(w : T.H),B a⟫_ℂ - ⟪(w : T.H),C a⟫_ℂ‖ < δ := r 0
  have h₂ : ‖⟪b,B (v : T.H)⟫_ℂ - ⟪b,C (v : T.H)⟫_ℂ‖ < δ := r 1
  have e : ⟪(w : T.H),C a⟫_ℂ = ⟪b,C (v : T.H)⟫_ℂ := q V f g hf hg v hv w hw
  rw [e] at h₁
  rw [norm_sub_rev] at h₂
  have t := dist_triangle ⟪(w : T.H),B a⟫_ℂ ⟪b,C (v : T.H)⟫_ℂ ⟪b,B (v : T.H)⟫_ℂ
  simp only [dist_eq_norm] at t
  unfold δ at h₁ h₂
  linarith

#print axioms InvariantClosure.pair_limit
end InvariantClosure
