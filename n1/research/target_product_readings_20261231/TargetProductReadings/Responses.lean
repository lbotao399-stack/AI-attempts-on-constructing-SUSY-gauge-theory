import TargetProductReadings.SimpleData

/-! Exact readings and bounds for one sequence, with a joint cutoff. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def observed (R : ℕ → Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)
    (b : TestSpace (Sites k)) (n : ℕ) (ξ : Frequency k) :=
  response c (rows R Regulator.size) (rows R Regulator.mesh) (rows R Regulator.beta)
    (rows R Regulator.Z) l 0 n b ξ

def answer (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V) (l : Fin k → Paper.Field)
    (b : TestSpace (Sites k)) (ξ : Frequency k) :=
  continuum (fun y => b y * density G j l y) ξ

structure Controlled (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator)
    (l : Fin k → Paper.Field) (b : TestSpace (Sites k)) : Prop where
  time : TimeOrdered b
  convergence : ∀ ξ, Tendsto (fun n => observed R c l b n ξ) atTop (𝓝 (answer G j l b ξ))
  bound : ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ n ξ, ‖observed R c l b n ξ‖ ≤ C * weight p ξ

theorem answer_integrable {o : Ops V} (E : Euclidean o G)
    (l : Fin k → Paper.Field) {b : TestSpace (Sites k)} (hb : TimeOrdered b)
    (ξ : Frequency k) :
    Integrable (fun y => b y * density G j l y * wave ((chart (Sites k)).symm y) ξ) := by
  have hw : Continuous (fun y => wave ((chart (Sites k)).symm y) ξ) := by
    unfold wave
    fun_prop
  exact (integrable_window (j := j) E l b hb).mul_bdd hw.aestronglyMeasurable
    (Eventually.of_forall fun _ => (wave_norm _ _).le)

end
end TargetReconstruction.UniformOrder
