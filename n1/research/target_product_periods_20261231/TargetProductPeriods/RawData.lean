import TargetProductPeriods.PathCells

/-! Two direct inequalities for marked integrals before division by the vacuum integral. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def RawOrder (P : Path c N a β Z) (l : Fin k → Paper.Field) (D : Box k) : Prop :=
  ∃ s : Fin k → Orders, ∀ᶠ m in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    ∀ u : Factors k, InBox u D →
      ‖markedIntegral (P.cell m n) c l u‖ ≤
        (B * ∏ i, gauge (s i) (u i)) * ‖vacuumIntegral (P.cell m n) c‖

def RawError (P : Path c N a β Z) (l : Fin k → Paper.Field) (u : Factors k) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    ‖markedIntegral (P.cell m n) c l u - z * vacuumIntegral (P.cell m n) c‖ <
      ε * ‖vacuumIntegral (P.cell m n) c‖

def MarkedOrders (P : Path c N a β Z) : Prop :=
  ∀ k, 2 ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 →
    ∀ D : Box k, Separated D → RawOrder P l D

def MarkedErrors (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (P : Path c N a β Z) : Prop :=
  ∀ k, 2 ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 →
    ∀ u : Factors k, Cuts u → RawError P l u (target G j l (Boundary.tensor u))

def CenteredRows (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ᶠ n in atTop, CenteredAt (N m n) c

theorem relative_bound (r : Regulator) (hc : IsCutoff c) (l : Fin k → Paper.Field)
    (u : Factors k) (A : ℝ) :
    ‖physicalWord r c l (fun i => u i)‖ ≤ A ↔
      ‖markedIntegral r c l u‖ ≤ A * ‖vacuumIntegral r c‖ := by
  have hd : vacuumIntegral r c ≠ 0 := partition_ne r.size r.beta hc
  change ‖markedIntegral r c l u / vacuumIntegral r c‖ ≤ A ↔ _
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hd)]

end
end TargetReconstruction.UniformOrder
