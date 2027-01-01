import D4Bridge.WeakNormalization
import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T11.** Upstream's stress charge acts as energy and momentum.
Depends: N15, T4, `LabelAlgebra` (proved); compiled algebra in `ward_gap/StressMatch.lean` (`κ = 2 c`). SYM: `stress_charge`. Row 17. -/
def Ward.ChargeExists : Prop := ∀ T : Theory, Core T → ∀ M : Model T, ∃ κ : ℝ, κ ≠ 0 ∧
  XuGap.NativeSchwartz.weakNormalization M.C κ

end GoT
