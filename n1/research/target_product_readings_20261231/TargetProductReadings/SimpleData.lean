import TargetProductReadings.Boxes
import TargetUniformOrder.FiniteRoot

/-! The physical input consists of separate test functions and a single common sequence. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def ProductTests (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (u : Factors k), Cuts u →
    Tendsto (fun n => (R n).form c l (Boundary.tensor u)) atTop
      (𝓝 (target G j l (Boundary.tensor u)))

structure Admissible (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop where
  cutoff : IsCutoff c
  spacing : Tendsto (fun n => (R n).mesh) atTop (𝓝 0)
  coupling : Tendsto (fun n => (R n).beta) atTop atTop
  period : Tendsto (fun n => ((R n).size : ℝ) * (R n).mesh) atTop atTop

variable {R : ℕ → Regulator}

theorem Admissible.path (h : Admissible c R) :
    Path c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) where
  cutoff := h.cutoff
  spacing _ := h.spacing
  coupling _ := h.coupling
  period M := Eventually.of_forall fun _ => h.period.eventually_ge_atTop M
  positive _ n := (R n).positive
  blocks _ n := (R n).blocks

theorem stage_products {Q : Atlas} {B : Window → Budget} {o : Ops V}
    (E : Euclidean o G) (h : ∀ n, Stage Q G j c B n (R n)) (hc : IsCutoff c) :
    Admissible c R ∧ ProductTests G j c R := by
  have hp := stage_path h hc
  refine ⟨⟨hc,hp.spacing 0,hp.coupling 0,?_⟩,
    fun _ l u hu => all_tests E h l _ hu.time⟩
  exact tendsto_atTop.2 fun M => (hp.period M).exists.choose_spec

end
end TargetReconstruction.UniformOrder
