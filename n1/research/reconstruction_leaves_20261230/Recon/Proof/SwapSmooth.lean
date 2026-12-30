import Recon.Stmt.Swap
import GoT.Lib.Deriv

/-! # The node `SwapSmooth`

The equality on `D` determines both sides on `D`. The adjoint fields then have the exchanged relation on all smooth vectors, and back. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon

/-- A vector is determined by its products with a total set. -/
theorem eq_of_total {T : Theory} {D : Set T.U.smooth} (hD : Dense (Submodule.span ℂ (T.U.smooth.subtype '' D) : Set T.H)) {x y : T.H}
    (h : ∀ u ∈ D, ⟪(u : T.H), x⟫_ℂ = ⟪(u : T.H), y⟫_ℂ) : x = y := by
  refine hD.eq_of_inner_right (𝕜 := ℂ) fun w => ?_
  obtain ⟨w, hw⟩ := w
  change ⟪w, x⟫_ℂ = ⟪w, y⟫_ℂ
  induction hw using Submodule.span_induction with
  | mem w h' => obtain ⟨u, hu, rfl⟩ := h'; exact h u hu
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_left, inner_add_left, ha, hb]
  | smul c a _ ha => rw [inner_smul_left, inner_smul_left, ha]

/-- **The node `SwapSmooth`.** -/
theorem swapSmooth : SwapSmooth := by
  intro T c D hD P Q s h g H v
  have st := c.laws.field_star
  have two (V W : T.L) (f k : Test) (w v : T.U.smooth) : ⟪(w : T.H), (T.field V f (T.field W k v) : T.H)⟫_ℂ =
      ⟪(T.field (T.star W) (Deriv.cj k) (T.field (T.star V) (Deriv.cj f) w) : T.H), (v : T.H)⟫_ℂ := by
    rw [st V f _ (Deriv.cj_apply f), st W k _ (Deriv.cj_apply k)]
  -- the relation on `D`, then for the adjoint fields on all smooth vectors
  have one : ∀ v ∈ D, (T.field P h (T.field Q g v) : T.H) = s • (T.field Q g (T.field P h v) : T.H) := fun v hv =>
    eq_of_total hD fun u hu => by rw [H u hu v hv, inner_smul_right]
  have adj (w : T.U.smooth) : (T.field (T.star Q) (Deriv.cj g) (T.field (T.star P) (Deriv.cj h) w) : T.H) =
      conj s • (T.field (T.star P) (Deriv.cj h) (T.field (T.star Q) (Deriv.cj g) w) : T.H) := by
    refine eq_of_total hD fun u hu => ?_
    have := congrArg (fun x : T.H => ⟪(w : T.H), x⟫_ℂ) (one u hu)
    simp only [inner_smul_right, two] at this
    rw [← inner_conj_symm, this, inner_smul_right, map_mul, inner_conj_symm]
  refine Subtype.ext (eq_of_total hD fun w _ => ?_)
  rw [Submodule.coe_smul, inner_smul_right, two, two, adj, inner_smul_left, conj_conj]

example : SwapSmooth := swapSmooth

end Recon
