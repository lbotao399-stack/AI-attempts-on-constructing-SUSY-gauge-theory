import TargetReconstruction.Statements
import TargetReconstruction.ScalingClause.Family

/-! # The clause on scaling: definitions

`Pair W C`: what the proof uses about the connected two-point function `W` of a Wightman theory and its continuation `C`.
`Profile p`: a function whose transform is `exp (-s)` on `s ≥ 0`. `IsSlide p c g G`: `G` is `g`, moved to the time `c` with the damping of `p`. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The unit vector of time. -/
def e : Space := EuclideanSpace.single 3 1

/-- `x` with the time replaced by `σ`. -/
def put (x : Space) (σ : ℝ) : Space := x + (σ - x 3) • e

/-- `g` at the time `σ`, times the damping for the time `|c - σ|`. -/
def kern (p : 𝓢(ℝ, ℂ)) (c : ℝ) (g : Test) (σ : ℝ) (x : Space) : ℂ :=
  g (put x σ) * ((|c - σ|⁻¹ : ℝ) * p ((c - σ)⁻¹ * x 3))

/-- `G` is `g`, moved to the time `c`. -/
structure IsSlide (p : 𝓢(ℝ, ℂ)) (c : ℝ) (g G : Test) : Prop where
  integrable : Integrable fun q : ℝ × Space => kern p c g q.1 q.2
  eq : ∀ x, G x = ∫ σ, kern p c g σ x

/-- The transform of `p` is `exp (-s)` for `s ≥ 0`, and real. -/
structure Profile (p : 𝓢(ℝ, ℂ)) : Prop where
  transform : ∀ s : ℝ, 0 ≤ s → ∫ t : ℝ, exp (I * (s * t)) * p t = Real.exp (-s)
  symm : ∀ t, p (-t) = conj (p t)

/-- A two-point function `W` that is separately continuous, translation invariant, of positive energy, and the boundary value of `C`. -/
structure Pair (W : Test → Test → ℂ) (C : (Fin 2 → Fin 4 → ℂ) → ℂ) : Prop where
  left : ∀ g, ∃ w : Test →L[ℂ] ℂ, ∀ f, w f = W f g
  right : ∀ f, ∃ w : Test →L[ℂ] ℂ, ∀ g, w g = W f g
  shift : ∀ a f g, W (tr a f) (tr a g) = W f g
  bounded : ∀ f g, ∃ M : ℝ, ∀ a, ‖W f (tr a g)‖ ≤ M
  energy : ∀ f g (q : Test), (∀ k : Space, 0 ≤ k 3 → ∫ a : Space, exp (I * ⟪k,a⟫_ℝ) * q a = 0) → ∫ a, q a * W f (tr a g) = 0
  analytic : DifferentiableOn ℂ C (tube 2)
  boundary : ∀ f g : Test, Tendsto (fun ε => ∫ x : Fin 2 → Space, f (x 0) * g (x 1) * C (shifted ε x)) (𝓝[>] 0) (𝓝 (W f g))

@[simp] theorem e_three : e 3 = 1 := by simp [e]
theorem e_of_ne {i : Fin 4} (h : i ≠ 3) : e i = 0 := by simp [e, h]
@[simp] theorem norm_e : ‖e‖ = 1 := by simp [e]

@[simp] theorem put_three (x : Space) (σ : ℝ) : put x σ 3 = σ := by simp [put]
theorem put_of_ne (x : Space) (σ : ℝ) {i : Fin 4} (h : i ≠ 3) : put x σ i = x i := by simp [put, e_of_ne h]
@[simp] theorem put_put (x : Space) (σ τ : ℝ) : put (put x σ) τ = put x τ := by
  ext i; by_cases h : i = 3
  · subst h; simp
  · simp [put_of_ne, h]
@[simp] theorem put_self (x : Space) : put x (x 3) = x := by simp [put]
theorem put_smul (s : ℝ) (x : Space) (σ : ℝ) : put (s • x) (s * σ) = s • put x σ := by
  simp only [put, smul_add, smul_smul, PiLp.smul_apply, smul_eq_mul, mul_sub]
theorem put_add (x : Space) (σ t : ℝ) : put x (σ + t) = put x σ + t • e := by
  simp only [put, add_assoc, ← add_smul]; congr 2; ring

theorem continuous_put : Continuous fun q : Space × ℝ => put q.1 q.2 := by unfold put; fun_prop

/-- For a fixed left function, `W` is a bounded continuous function of the translation of the right one. -/
theorem Pair.continuous {W C} (D : Pair W C) (f g : Test) : Continuous fun a => W f (tr a g) := by
  obtain ⟨w, hw⟩ := D.right f
  exact (w.continuous.comp (continuous_translate g)).congr fun a => hw _

end
end TargetReconstruction.Scaling
