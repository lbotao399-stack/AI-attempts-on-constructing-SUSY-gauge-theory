import CoreReduced
import WkClaim

/-!
# Sharp threshold from weak charge convergence
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology
open GoT GoT.Theory LocalStress
namespace WeakWard
variable {T : Theory}

def ReducedSharp : Prop :=
  ∀ {T : Theory}, Seed T → VacuumBalance.Core T → LocalCore.Outer T → Inputs T → ∃ e : ℝ, 0 < e ∧
    (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) ∧
    (∀ d : ℝ, (∀ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 →
      d * ‖(v : T.H)‖ ^ 2 ≤ (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re) ↔ d ≤ e) ∧
    (∀ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 → (v : T.H) ≠ 0 →
      e * ‖(v : T.H)‖ ^ 2 < (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re) ∧
    (∀ d : ℝ, e < d → ∃ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 ∧
      ‖(v : T.H)‖ = 1 ∧ (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re < d) ∧
    (∀ v : ℕ → T.U.smooth, (∀ n, ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0) →
      (∀ n, ‖(v n : T.H)‖ = 1) →
      Tendsto (fun n => (⟪(v n : T.H), (T.U.P 0 (v n) : T.H)⟫_ℂ).re) atTop (𝓝 e) →
      ∀ x : T.H, Tendsto (fun n => ⟪x, (v n : T.H)⟫_ℂ) atTop (𝓝 0)) ∧
    ∃ v : ℕ → T.U.smooth, Orthonormal ℂ (fun n => (v n : T.H)) ∧
      (∀ n, ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0) ∧
      Tendsto (fun n => ‖(T.U.P 0 (v n) : T.H) - (e : ℂ) • (v n : T.H)‖) atTop (𝓝 0)

#print axioms WeakWard.ReducedSharp
end WeakWard
