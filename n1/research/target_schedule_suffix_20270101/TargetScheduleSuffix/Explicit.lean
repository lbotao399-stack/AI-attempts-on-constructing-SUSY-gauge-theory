import TargetScheduleSuffix.Delay
import TargetScheduleSuffix.Center

/-! Construct a history with its actual radii. Price is a conclusion of the local physical hypotheses. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
variable {n : ℕ} (R : PreparedReturn n)
  [∀ s, NormedAddCommGroup (R.State s)] [∀ s, NormedSpace ℂ (R.State s)]
  [∀ s, Star (R.State s)]

def of_step (m : ℕ → ℂ) (v d : ℕ → ℝ) (C γ : ℝ)
    (c : 0 ≤ C) (g : 0 < γ) (first : ready C γ (v 0)) (mono : Monotone v)
    (inc : ∀ i < n, γ ≤ v (i+1) - v i ∧ v (i+1) - v i ≤ v i)
    (nn : ∀ i, 0 ≤ d i) (step : ∀ i < n, d i ≤ payment C (v i))
    (source : LocalSource R (fun s => centers (v 0) m s.val)
      (fun s => radius (v s.val)) m d) : History n where
  R := R
  x := v 0
  d := d
  m := m
  r := fun s => radius (v s)
  localStep := source
  price := physical_prices c g first mono inc nn step

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.of_step
