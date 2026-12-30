import WtStmt

/-!
# Two simultaneous matrix elements transport an identity across weak closure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {E : T.H → T.U.smooth} {z y : T.H →L[ℂ] T.H}

theorem transfer (h : WOT T E z) (w v b u : T.H)
    (k : ∀ y, Poly T E y → ⟪w,y v⟫_ℂ = ⟪b,y u⟫_ℂ) : ⟪w,z v⟫_ℂ = ⟪b,z u⟫_ℂ := by
  by_contra ne
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let δ := ‖⟪w,z v⟫_ℂ - ⟪b,z u⟫_ℂ‖ / 2
  obtain ⟨y,q,r⟩ := h 2 ![v,u] ![w,b] δ (half_pos p)
  have h₁ : ‖⟪w,z v⟫_ℂ - ⟪w,y v⟫_ℂ‖ < δ := r 0
  have h₂ : ‖⟪b,z u⟫_ℂ - ⟪b,y u⟫_ℂ‖ < δ := r 1
  rw [k y q] at h₁
  rw [norm_sub_rev] at h₂
  have t := dist_triangle ⟪w,z v⟫_ℂ ⟪b,y u⟫_ℂ ⟪b,z u⟫_ℂ
  simp only [dist_eq_norm] at t
  unfold δ at h₁ h₂
  linarith

#print axioms InvariantClosure.transfer
end InvariantClosure
