import XuGap.TransportFitted
import XuGap.TransportRecords
import XuGap.TransportStartup
import XuGap.TransportTilt
import XuGap.TransportCross
import XuGap.TransportBalance
import XuGap.TransportPrice
import XuGap.TransportReserve
import XuGap.TransportMarginal
import XuGap.TransportEmission

/-! A single conditional statement for the all-center criterion with the original index observable. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Asymptotics XuGap.WardImbalance

def Claim : Prop :=
  ∀ (R : XuGap.ActualU1FiniteStages) (B P : ℕ → ℝ) (κ D F : ℝ) (J : ℕ),
    0 < κ → 0 ≤ D →
    (∀ᶠ i in atTop, Nonempty (Experiment (R i) (B i) (P i) κ D F J)) →
    Tendsto (fun i => B i * P i) atTop (𝓝 0) →
    (fun i => globalPrice (R i) (P i)) =O[atTop] (fun i => (B i)^2) ∧
    (fun i => globalStrong (R i) (P i)) =O[atTop] (fun i => (B i)^2) ∧
    Tendsto (fun i => event (R i) ((R i).spacing*P i)) atTop (𝓝 0) ∧
    Tendsto (fun i => moment (R i) ((R i).spacing*P i)) atTop (𝓝 0) ∧
    Tendsto (fun i => strong (R i) ((R i).spacing*P i) goldStep) atTop (𝓝 0)

theorem verified : Claim := by
  intro R B P κ D F J hk hd h ht
  obtain ⟨hs,hw⟩ := uniform_pressure hk hd h ht
  exact ⟨hs,hw,index_zero hk hd h ht⟩

#print axioms XuGap.LocalIndex.Claim
#print axioms XuGap.LocalIndex.verified

end XuGap.LocalIndex
end
