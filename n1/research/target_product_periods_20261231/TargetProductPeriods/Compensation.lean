import TargetProductPeriods.RawData

/-! A single compensated vacuum for all labels. No uniform lower bound across periods is used. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def VacuumLimit (P : Path c N a β Z) (w : ℕ → ℕ → ℂ) (Δ : ℕ → ℂ) : Prop :=
  ∀ᶠ m in atTop, Δ m ≠ 0 ∧
    Tendsto (fun n => w m n * vacuumIntegral (P.cell m n) c) atTop (𝓝 (Δ m))

def WeightedOrders (P : Path c N a β Z) (w : ℕ → ℕ → ℂ) : Prop :=
  ∀ k, 2 ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 → ∀ D : Box k, Separated D →
    ∃ s : Fin k → Orders, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ u : Factors k, InBox u D →
        ‖w m n * markedIntegral (P.cell m n) c l u‖ ≤ B * ∏ i, gauge (s i) (u i)

def WeightedErrors (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (P : Path c N a β Z) (w : ℕ → ℕ → ℂ) (Δ : ℕ → ℂ) : Prop :=
  ∀ k, 2 ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 → ∀ u : Factors k, Cuts u →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ‖w m n * markedIntegral (P.cell m n) c l u - target G j l (Boundary.tensor u) * Δ m‖ <
        ε * ‖Δ m‖

theorem norm_sandwich {f : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (hf : Tendsto f atTop (𝓝 z)) :
    ∀ᶠ n in atTop, ‖z‖ / 2 < ‖f n‖ ∧ ‖f n‖ < 2 * ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  exact (hf.norm.eventually (lt_mem_nhds (half_lt_self hp))).and
    (hf.norm.eventually (gt_mem_nhds (by linarith)))

end
end TargetReconstruction.UniformOrder
