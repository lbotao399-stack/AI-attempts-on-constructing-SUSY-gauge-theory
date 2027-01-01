import TargetProductPeriods.PeriodProducts
import TargetProductReadings.CenteredRoot

/-! Each array entry supplies the regulator of the same finite physical law. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def Path.cell (P : Path c N a β Z) (m n : ℕ) : Regulator :=
  ⟨N m n,a m n,β m n,Z m n,P.positive m n,P.blocks m n⟩

theorem Path.escape_box (P : Path c N a β Z) {D : Set Space} (h : IsCompact D) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ b ∈ testsOn D, ∀ l : Paper.Field, ∀ x : Lattice (N m n),
      coverRead (lengthOf (P.cell m n)) l b (position (a m n) x) = b (position (a m n) x) := by
  obtain ⟨R,hR⟩ := h.isBounded.exists_norm_le
  filter_upwards [P.period (2*R+1)] with m hm
  filter_upwards [hm] with n hn
  intro b hb l x
  exact one_copy (P.positive m n) _ _ _ fun y hy =>
    (hR y (hb hy)).trans_lt (by change R < (N m n : ℝ) * a m n / 2; linarith)

end
end TargetReconstruction.UniformOrder
