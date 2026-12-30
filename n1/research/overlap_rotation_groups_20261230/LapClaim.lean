import GoT.Defs

/-!
# Local holomorphic continuation from real Hankel Gram matrices
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Hankel (r : ℝ) (f : ℝ → H) : Prop :=
  ∀ a ∈ Icc (-r) r, ∀ b ∈ Icc (-r) r, ∀ c ∈ Icc (-r) r, ∀ d ∈ Icc (-r) r,
    a + b = c + d → ⟪f a,f b⟫_ℂ = ⟪f c,f d⟫_ℂ

def ChartClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r : ℝ} {f : ℝ → H}, 0 < r → Hankel r f → ContinuousOn f (Icc (-r) r) →
    ∃ F : ℂ → H, DifferentiableOn ℂ F (ball 0 (r/8)) ∧
      ∀ t : ℝ, |t| < r/8 → F t = f t

def GridClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ} (v : ℕ → H) (w : ℕ → H),
    (∀ i ≤ n, ∀ j ≤ n, ⟪v (i+1),v j⟫_ℂ = ⟪v i,v (j+1)⟫_ℂ) →
    (∀ i ≤ n, ∀ j ≤ n, ⟪v (i+1),v j⟫_ℂ = ⟪w i,w j⟫_ℂ) →
    ∃ F : ℂ → H, Differentiable ℂ F ∧ (∀ k : ℕ, 0 < k → k ≤ n → F k = v k) ∧
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ (n : ℝ) → ‖F z‖ ≤ ‖v 0‖ + ‖v n‖

#print axioms LocalHankel.Hankel
#print axioms LocalHankel.ChartClaim
#print axioms LocalHankel.GridClaim
end LocalHankel
