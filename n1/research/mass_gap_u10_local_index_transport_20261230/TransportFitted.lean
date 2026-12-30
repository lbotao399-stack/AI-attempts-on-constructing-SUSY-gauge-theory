import XuGap.TransportSea
import XuGap.TransportConsequences

/-! Returned exponent and the fitted Wilson coefficient on the same actual regulator. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Asymptotics XuGap.WardImbalance
variable {R : XuGap.ActualU1FiniteStages} {P : ℕ → ℝ} {c κ D F : ℝ} {J : ℕ}

def fitted (R : XuGap.ActualU1FiniteStages) (c : ℝ) (i : ℕ) :=
  shifted (R i).beta c

theorem pressure_fitted (hk : 0 < κ) (hd : 0 ≤ D)
    (h : ∀ᶠ i in atTop, Nonempty (Experiment (R i) (fitted R c i) (P i) κ D F J))
    (ht : Tendsto (fun i => fitted R c i * P i) atTop (𝓝 0)) :
    (fun i => globalPrice (R i) (P i)) =O[atTop] (fun i => ((R i).beta + 2*c)^2) ∧
    (fun i => globalStrong (R i) (P i)) =O[atTop] (fun i => ((R i).beta + 2*c)^2) :=
  uniform_pressure hk hd h ht

theorem index_fitted (hk : 0 < κ) (hd : 0 ≤ D)
    (h : ∀ᶠ i in atTop, Nonempty (Experiment (R i) (fitted R c i) (P i) κ D F J))
    (ht : Tendsto (fun i => fitted R c i * P i) atTop (𝓝 0)) :
    Tendsto (fun i => event (R i) ((R i).spacing*P i)) atTop (𝓝 0) ∧
    Tendsto (fun i => moment (R i) ((R i).spacing*P i)) atTop (𝓝 0) ∧
    Tendsto (fun i => strong (R i) ((R i).spacing*P i) goldStep) atTop (𝓝 0) :=
  index_zero hk hd h ht

#print axioms XuGap.LocalIndex.fitted
#print axioms XuGap.LocalIndex.pressure_fitted
#print axioms XuGap.LocalIndex.index_fitted

end XuGap.LocalIndex
end
