import MassBridge.Together

/-! Closed statements on the actual trajectory. The hypotheses for constructing a subsequence are separate from the hypotheses for positivity on every selection. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Ordered PairedWords BoundaryWords

def ScaleTest : Prop :=
  (∀ (tr : Trajectory) (i : ℕ), Residual (rootSchedule tr) i) ∧
  ∀ {tr : Trajectory} {i : ℕ}, Residual tr i →
    (∀ᶠ N in atTop, tr.a N ^ 2 ≤ tr.m i N) ∧
    (∀ k : ℕ, ∀ᶠ N in atTop,
      scale tr N ^ k * partitionSize tr i N 0 < partitionSize tr i N (tr.m i N)) ∧
    ¬ Reference tr i (tr.m i) ∧
    ∀ R : Renormalization tr, ScalarPowers tr (exactNumbers R) i

theorem scale_test : ScaleTest :=
  ⟨scheduled,fun {_ _} r => ⟨r.square,r.fast,r.no_reference,actual_powers r.floor⟩⟩

def CompactnessTest : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), Native D →
    (∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c) ∧
    ∀ R : Renormalization tr,
      (Near tr (Xi.corrA R) (corrAO (restore D)) → Nonempty (LatticeGap.Selection R)) ∧
      (∀ y, Price R y (actualNotes D) → FixedPeriodBound R ∧ LimitBound R)

theorem compactness_test : CompactnessTest := by
  intro tr D h
  refine ⟨h.converges,fun R => ⟨fun e => h.selection e,fun y v => ?_⟩⟩
  exact ActualInputs.bounds ⟨h.grid,h.conventions,h.covariance,h.label,h.faces,h.filled,v⟩

def CommonSelection : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), FaceInputs D → Grid D → FilledMass (actualNotes D) →
    ∃ p c, StrictMono p ∧ StrictMono c ∧ AllApart (readings (restore D)) p c ∧
      Reflection D (outer (readings (restore D)) p c) ∧
      OrdinaryAt (restore D) (readings (restore D)) p c ∧
      ∀ D₀ : Notes tr, AgreesAtZero (restore D) D₀ →
        Shares D₀.R (readings (restore D)) p c ∧
        OrdinaryAt D₀.R (readings (restore D)) p c

theorem common_selection : CommonSelection :=
  fun _ h => h.together

#print axioms MassBridge.ScaleTest
#print axioms MassBridge.scale_test
#print axioms MassBridge.CompactnessTest
#print axioms MassBridge.compactness_test
#print axioms MassBridge.CommonSelection
#print axioms MassBridge.common_selection

end MassBridge
end
