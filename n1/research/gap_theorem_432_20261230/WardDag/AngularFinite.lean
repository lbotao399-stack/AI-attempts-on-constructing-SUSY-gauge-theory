import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N6.** The dependence on the direction is a finite sum of polynomials on `S³`.
Depends: nothing proved. SYM: `expansion` (`covariant`, `D_mem`, `growth`, `continuous`), `rot_poly`, `rot_dim`, `dim_finite`.
Source: MG Descent §2, "each angular coefficient is a finite sum of spherical harmonics". Rows 12, 13. -/
def Ward.AngularFinite : Prop := ∀ T : Theory, Core T → ∀ (n m : ℕ) (S : T.ShortDistance n m),
  ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∃ (K : ℕ) (p : Fin K → MvPolynomial (Fin 4) ℂ) (a : Fin K → ℝ → ℂ)
    (Z : Fin K → ℝ → T.L),
  (∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ w : E4, ‖w‖ = 1 →
    S.cAt V W s w = ∑ k, (p k).eval (fun μ => (w μ : ℂ)) * a k s ∧
    S.dAt V W s w = ∑ k, (p k).eval (fun μ => (w μ : ℂ)) • Z k s) ∧
  ∀ k, (∀ s, Z k s ∈ T.dim S.order) ∧ ContinuousOn (a k) (Set.Ioc 0 (S.r₀ (1 / 2))) ∧
    ∀ ℓ : T.L →ₗ[ℂ] ℂ, ContinuousOn (fun s => ℓ (Z k s)) (Set.Ioc 0 (S.r₀ (1 / 2))) ∧
      ∃ (C : ℝ) (j : ℕ), ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ‖a k s‖ ≤ C / s ^ j ∧ ‖ℓ (Z k s)‖ ≤ C / s ^ j

end GoT
