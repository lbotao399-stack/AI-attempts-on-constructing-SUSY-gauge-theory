import WkMargin

/-!
# Differentiating inside the causal plateau
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem outside_space {ρ : ℝ} {f : Test} {η : ℝ → ℂ} (p : Plateau ρ f η)
    (j : Fin 3) : Plateau ρ (spatialDer j.succ f) 0 := by
  intro x hx
  apply flat_line
  filter_upwards [along hx j.succ] with u hu
  rw [p _ hu, p _ hx]
  simp [EuclideanSpace.single_apply, (Fin.succ_ne_zero j).symm]

theorem inside_time {ρ : ℝ} {f : Test} {η Φ : ℝ → ℂ} (p : Plateau ρ f Φ)
    (h : ∀ x, HasDerivAt Φ (η x) x) : Plateau ρ (spatialDer 0 f) η := by
  intro x hx
  let y : E4 := EuclideanSpace.single 0 1
  have hf : DifferentiableAt ℝ f x := f.differentiableAt
  rw [spatialDer_apply, ← hf.lineDeriv_eq_fderiv]
  change deriv (fun t : ℝ => f (x + t • y)) 0 = η (x 0)
  have e : (fun t : ℝ => f (x + t • y)) =ᶠ[𝓝 0] fun t => Φ (x 0 + t) := by
    filter_upwards [along hx 0] with t ht
    rw [p _ ht]
    simp [y, EuclideanSpace.single_apply]
  rw [e.deriv_eq]
  have q : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add _
  simpa [Function.comp_def] using ((h (x 0 + 0)).scomp (0:ℝ) q).deriv

#print axioms WeakWard.outside_space
#print axioms WeakWard.inside_time
end WeakWard
