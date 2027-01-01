import TargetCellBounds.ScaleData
import TargetCellBounds.CompareGrid
import TargetCellBounds.CommonShift

/-! A common compatible reflection mesh and comparison to the literal fine-law readings at one period. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : UniformOrder.Path c N a β Z} {D : Box k}

structure Grid (R : ℕ → Regulator) (b : ℝ) where
  m : ℕ → ℕ
  H : ℕ → ℕ
  h : ℕ → ℝ
  d : ℝ
  positive : ∀ n, 0 < h n
  width : b ≤ d
  many : ∀ n, NeZero (m n)
  cells : ∀ n, NeZero (H n)
  shrinking : Tendsto h atTop (𝓝 0)
  side : Tendsto (fun n => (m n : ℝ) * h n) atTop (𝓝 d)
  compatible : ∀ᶠ n in atTop, 2 * (H n : ℝ) * ((m n : ℝ) * h n) = lengthOf (R n)

def CanonicalRow (R : ℕ → Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)
    (D : Box k) (s : Fin k → Orders) (C E b : ℝ) : Prop :=
  ∃ g : Grid R b, ∀ u : Factors k, InBox u D →
    ∃ A : ℕ → ℂ,
      (∀ᶠ n in atTop, GridFills (g.m n) (g.H n) (g.h n) s C E u (A n)) ∧
        Tendsto (fun n => A n - physicalWord (R n) c l (fun i => u i)) atTop (𝓝 0)

def Compared (P : UniformOrder.Path c N a β Z) (l : Fin k → Paper.Field) (D : Box k) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (C E : ℝ) (s : Fin k → Orders), 0 ≤ C ∧ 1 ≤ E*C ∧
    ∀ᶠ m in atTop, CanonicalRow (P.cell m) c l D s C E b

def EvenComparison (P : UniformOrder.Path c N a β Z) : Prop :=
  ∀ k, 2 ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 →
    ∀ D : Box k, UniformOrder.Separated D → Compared P l D

end
end TargetReconstruction.Cells
