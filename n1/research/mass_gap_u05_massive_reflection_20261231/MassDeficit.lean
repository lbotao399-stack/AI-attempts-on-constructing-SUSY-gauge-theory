import MassBridge.StrictPairs

/-! Signed response tests on the positive sea. The time multiplier is permitted to depend on the complex direction. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}

def FaceEstimate (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∃ᶠ l in atTop, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ᶠ N in atTop,
    NegativeBudget (signAt D i μ W c l N) (μ-1)
      (depthFor (heatTime tr l N)) (cellBudget tr C ε N)

def SiteEstimate (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∃ᶠ l in atTop, ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ᶠ N in atTop,
    SiteBudget (signAt D i μ W c l N) (μ-1)
      (depthFor (heatTime tr l N)) (cellBudget tr C ε N)

theorem SiteEstimate.faces (e : SiteEstimate D i μ W) (f : Floor tr i) :
    FaceEstimate D i μ W := by
  intro c
  refine (e c).mono fun l t => ?_
  obtain ⟨C,ε,p,g,h⟩ := t
  refine ⟨C,ε,p,g,?_⟩
  filter_upwards [h,boxes tr i,sign_probe f D μ W c] with N a hn v
  exact a.total hn (v l) (budget_nn tr p ε N)

theorem FaceEstimate.upper (e : FaceEstimate D i μ W) (f : Floor tr i)
    (c : Fin k → ℂ) (hr : 0 < r) :
    ∃ᶠ l in atTop, ∀ᶠ N in atTop,
      signAt D i μ W c l N (surface (μ-1) (heatTime tr l N) (depthFor (heatTime tr l N))) ≤ r := by
  refine (e c).mono fun l t => ?_
  obtain ⟨C,ε,p,g,h⟩ := t
  filter_upwards [h,sign_probe f D μ W c,time_nonneg tr,
    (area_cost tr i l C g).eventually (gt_mem_nhds hr)] with N a v y b
  exact (a.estimate (v l) (budget_nn tr p ε N) (y l)).trans b.le

#print axioms MassBridge.FaceEstimate
#print axioms MassBridge.SiteEstimate
#print axioms MassBridge.SiteEstimate.faces
#print axioms MassBridge.FaceEstimate.upper

end MassBridge
end
