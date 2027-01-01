import TargetScheduleSuffix.PositiveBox
import TargetScheduleSuffix.Vacua

/-! Direct assembly into the original energy family's estimate type. The three coupling fields are proved, without any use of the selection theorem. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj
variable {P : Schedules}

theorem supply (H : Registered P) (C : Common P H) (growth : rising H ∨ terminalMesh H)
    (R : 0 < P.R)
    (lo : 0 ≤ P.lo)
    (hi : P.hi ≤ P.R / 8)
    (C₁ : 0 < P.C₁)
    (space : P.lo + 4 * P.C₁ ≤ P.hi)
    (size : ∃ M : ℝ, ∀ l i N, DifferentiableOn ℂ (P.F l i N) (Metric.ball 0 P.R) ∧ DifferentiableOn ℂ (P.FP l i N) (Metric.ball 0 P.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.F l i N z‖ ≤ Real.exp (M * P.family.V i) ∧ ‖P.FP l i N z‖ ≤ Real.exp (M * P.family.V i))
    (twist : ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε)
    (floor : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi, Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re)
    (sign : ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c → ∀ H r e, (P.family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε) :
    P.Estimates := by
  refine ⟨R,lo,hi,C₁,space,size,twist,floor,rate H lo,actual_shift H C lo,sign,?_⟩
  exact growth.elim (weak H lo) (weak_of_cells H lo)

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.supply
