import TargetReconstruction.WardInputs.Nodes

/-! The charge algebra kills every invariant vector and gives the Ward identity. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- The diagonal mixed bracket on a fixed vector is a sum of two squared norms. -/
theorem fixed (D : ChargeLaws o T δ δstar Q Qstar) (α : Fin 2) (u : T.domain)
    (hu : ∀ a, T.poincare a 1 u = u) : Q α u = 0 ∧ Qstar α u = 0 := by
  have hm (μ : Fin 4) : T.momentum μ u = 0 := by
    unfold Theory.momentum
    simp only [hu, deriv_const, smul_zero]
  have e := D.algebra α α u u
  rw [show (2:ℂ) * ∑ μ, sigma μ α α * ⟪(u:T.H), T.momentum μ u⟫_ℂ = 0 by
    simp only [hm, inner_zero_right, mul_zero, Finset.sum_const_zero]] at e
  have a := congrArg Complex.re e
  have sqn (v : T.H) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [Complex.add_re, sqn, sqn, Complex.zero_re] at a
  have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp a
  exact ⟨Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2)),
    Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.1))⟩

/-- The charge on a word is its signed variation whenever it kills the initial vector. -/
theorem acts (D : ChargeLaws o T δ δstar Q Qstar) (α : Fin 2)
    (u : T.domain) (hu : Q α u = 0) (w : Word V) :
    Q α (T.word w u) = T.vary o (δ α) w u := by
  induction w with
  | nil => exact hu
  | cons e w ih =>
    exact (sub_eq_iff_eq_add.mp (D.variation α e.1 e.2 (T.word w u))).trans
      (by rw [ih]; rfl)

/-- In particular the signed vacuum expectation vanishes in the average. -/
theorem vanishes (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α : Fin 2) : Ward.Vanishes o T (δ α) := by
  intro w Ω hΩ
  have h := fixed D α Ω fun a => by rw [hΩ, W.vacuum_invariant]
  rw [← acts D α Ω h.1, ← hΩ, ← D.adjoint α Ω, h.2, Submodule.coe_zero, inner_zero_left]

end
end TargetReconstruction.SectorTransfer
