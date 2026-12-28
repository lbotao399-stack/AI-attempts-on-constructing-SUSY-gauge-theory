import Mathlib.Analysis.Calculus.ParametricIntegral
import XuGap.SphereFlows

/-!
# Differentiate a separated angular observation under its integral

The same continuous velocity bound works at every rotated point.
The proof only uses compactness at each fixed separation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {α : Type} (G : SphereFlows α) (ρ : SphereLaw) (i : α) (h f y : AngleTest)

theorem SphereFlows.moment_deriv
    (d : ∀ ω r, HasDerivAt (fun t => f (sphereTurn (G.rot i t) ω))
      (y (sphereTurn (G.rot i r) ω)) r) :
    HasDerivAt (fun r => ρ.moment h (reangle (G.rot i r) f)) (ρ.moment h y) 0 := by
  let F := fun (r : ℝ) ω => h ω * f (sphereTurn (G.rot i r) ω)
  let K := fun (r : ℝ) ω => h ω * y (sphereTurn (G.rot i r) ω)
  have a (r : ℝ) : Integrable (F r) ρ.μ :=
    ρ.integrable (h.continuous.mul (f.continuous.comp (sphereTurn_continuous _)))
  have b (r : ℝ) : Integrable (K r) ρ.μ :=
    ρ.integrable (h.continuous.mul (y.continuous.comp (sphereTurn_continuous _)))
  letI := ρ.prob
  have e : K 0 = fun ω => h ω * y ω := by
    funext ω
    simp only [K,G.origin]
  have g := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := K)
    (x₀ := (0:ℝ)) (bound := fun _ => ‖h‖*‖y‖) (show (0:ℝ) < 1 by norm_num)
    (Eventually.of_forall fun r => (a r).aestronglyMeasurable) (a 0)
    (b 0).aestronglyMeasurable (ae_of_all _ fun ω r _ => by
      simp only [K,norm_mul]
      exact mul_le_mul (h.norm_coe_le_norm _) (y.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _))
    (integrable_const _) (ae_of_all _ fun ω r _ => (d ω r).const_mul (h ω))
  have k := g.2
  rw [e] at k
  exact k

#print axioms XuGap.SphereFlows.moment_deriv

end XuGap
