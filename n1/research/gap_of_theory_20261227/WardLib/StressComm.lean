import WardLib.StressComm0
import WardLib.StressComm1
/-! Upstream's `fzStress`, built from the axial current of `SYM`, is the real-time stress tensor (port of `ward_gap/StressMatch.lean`). -/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
namespace GoT.StressMatch
open Theory StressPairs

variable {T : Theory}
/-- `[δ̄, δ] R` in terms of `Θ` and first derivatives of `R`. -/
theorem comm_eq (LA : Stmt.LabelAlgebra) (h : Core T) (α α' β β' : Fin 2) :
    comm T α α' β β' = (T.a : ℂ) • ((2 : ℂ) • ∑ μ, ∑ ν, (tm μ β β' * tm ν α α') •
        (T.Θ μ ν + (1 / 4 : ℂ) • T.C3 μ ν) + (4 / 3 * eps α β * epsd α' β') • ∑ μ, T.Θ μ μ) := by
  rcases (by omega : α = 0 ∨ α = 1) with e | e
  · exact comm_eq0 LA h α α' β β' e
  · exact comm_eq1 LA h α α' β β' e

end GoT.StressMatch
