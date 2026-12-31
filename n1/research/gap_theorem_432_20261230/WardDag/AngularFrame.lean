import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N13.** `Z'` is a combination, with coefficients that depend on `s` only, of fixed fields that are exactly
equivariant under complex rotations: all dotted ones and the undotted torus. `F` is linear in `η`; no
tangency is assumed. A boost that fixes the direction is one of them; for the component `β = 1` contracted with
the null direction it gives weight 2. Taking `A = B = -1` gives even parity.
Depends: N6, N10, `UnitaryDense`; `RotationCovariance` (proved). SYM: `expansion` (`covariant`), `R_vector`, `φ_scalar`,
`rot_poly`, `rot_dim`, `dim_mono`, `dim_finite`.
Source: MG Descent §2, last paragraph. Row 13 (`AngularStabilizer`). -/
def Ward.AngularFrame : Prop := ∀ T : Theory, Core T → ∀ (N M : ℕ) (S : T.ShortDistance N M), 8 ≤ N → 8 ≤ M →
  ∀ b, T.IsPrimitive b → ∃ (K : ℕ) (a : Fin K → ℝ → ℂ)
    (F : Fin K → (Fin 4 → ℂ) → (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → T.L)),
  (∀ k β β' (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Fin 4 ⊕ Fin 4) ℂ, ∀ w η,
    ℓ (F k w η β β') = p.eval (Sum.elim w η)) ∧
  (∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ w η : E4, ‖w‖ = 1 → ∀ β β',
    T.bi (fun μ => Theory.zD S b μ s w η) β β' =
      ∑ k, a k s • F k (fun μ => (w μ : ℂ)) (fun μ => (η μ : ℂ)) β β') ∧
  ∀ k (z : ℂ) (A B : SL2), A.1 = !![z, 0; 0, z⁻¹] → ∀ w η w' η' : Fin 4 → ℂ,
    ∑ μ, w μ ^ 2 = 1 →
    eucC w' = A.1 * eucC w * B.1ᵀ → eucC η' = A.1 * eucC η * B.1ᵀ → ∀ β β',
    T.rot (A, B) (F k w η β β') =
      (z ^ 2 * (A⁻¹).1 β β) • ∑ γ, (B⁻¹).1 β' γ • F k w' η' β γ

end GoT
