import TargetReconstruction.ChargeAlgebra.Nodes

namespace TargetReconstruction.MomentumTurn
open Matrix Complex Paper
open scoped InnerProductSpace
noncomputable section

variable {V : Type} {T : Theory V}

private def tangent (T : Theory V) (χ : T.domain) : Space →L[ℝ] T.H :=
  fderiv ℝ (fun x => T.poincare x 1 χ) 0

/-- Differentiating a translation orbit along a line evaluates its differential on the direction. -/
private lemma along (r : Regular T) (χ : T.domain) (x : Space) :
    HasDerivAt (fun t : ℝ => T.poincare (t • x) 1 χ) (tangent T χ x) 0 := by
  have d := ((r.smooth χ).mp χ.property).differentiable (by simp)
  have l : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const x
  have h := (d ((0 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt 0 l
  simpa only [Function.comp_def, zero_smul, tangent] using h

/-- The differential of a translation matrix element is linear in the direction of translation. -/
private lemma components (r : Regular T) (ψ χ : T.domain) (x : Space) :
    -I * ⟪(ψ:T.H), tangent T χ x⟫_ℂ =
      ∑ ν, (x ν : ℂ) * ⟪(ψ:T.H), T.momentum ν χ⟫_ℂ := by
  have hx : x = ∑ ν, x ν • EuclideanSpace.single ν (1 : ℝ) := by
    ext i
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Theory.momentum, (along r χ _).deriv, map_smul, inner_smul_right_eq_smul,
    Complex.real_smul, inner_smul_right, mul_left_comm]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V}

/-- The Poincaré law intertwines translations with their Lorentz transforms. -/
private lemma translate (w : Wightman o T) (A : SL2) (x : Space) (χ : T.H) :
    T.poincare 0 A (T.poincare x 1 χ) =
      T.poincare (WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) 1 (T.poincare 0 A χ) := by
  have l := w.poincare_mul 0 x A 1
  have h := w.poincare_mul (WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) 0 1 A
  simp only [zero_add, mul_one, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero,
    add_zero, one_mul] at l h
  exact congrArg (fun U : T.H ≃ₗᵢ[ℂ] T.H => U χ) (l.symm.trans h)

/-- A momentum matrix element transforms by the corresponding column of the Lorentz matrix. -/
lemma column (w : Wightman o T) (r : Regular T) (A : SL2) (ψ χ ψ' χ' : T.domain)
    (hψ : T.poincare 0 A ψ = ψ') (hχ : T.poincare 0 A χ = χ') (μ : Fin 4) :
    ⟪(ψ:T.H), T.momentum μ χ⟫_ℂ =
      ∑ ν, (lorentz A ν μ : ℂ) * ⟪(ψ':T.H), T.momentum ν χ'⟫_ℂ := by
  let x : Space := WithLp.toLp 2 ((lorentz A).col μ)
  let e : Space := EuclideanSpace.single μ 1
  have h (t : ℝ) : ⟪(ψ:T.H), T.poincare (t • e) 1 χ⟫_ℂ =
      ⟪(ψ':T.H), T.poincare (t • x) 1 χ'⟫_ℂ := by
    rw [← (T.poincare 0 A).inner_map_map, translate w, hψ, hχ]
    simp [e, x, mulVec_smul, mulVec_single]
  have dl := (hasDerivAt_const (0 : ℝ) (ψ:T.H)).inner ℂ (along r χ e)
  have dr := (hasDerivAt_const (0 : ℝ) (ψ':T.H)).inner ℂ (along r χ' x)
  simp only [h, inner_zero_left, add_zero] at dl dr
  rw [Theory.momentum, (along r χ e).deriv, inner_smul_right, dl.unique dr]
  exact components r ψ' χ' x

end
end TargetReconstruction.MomentumTurn
