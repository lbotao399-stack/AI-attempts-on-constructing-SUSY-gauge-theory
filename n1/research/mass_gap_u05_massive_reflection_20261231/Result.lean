import MassBridge.Statements

/-! Verified implications for the original SU(2) overlap readings. Neither the signed estimate nor a filled-cell estimate is asserted. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Ordered PairedWords BoundaryWords

def ReflectionTest : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), FaceInputs D →
    (∀ᶠ i in atTop, WholePeriod D i) ∧
    (∀ R : Renormalization tr, Beside R D → TimeGram D R) ∧
    (∀ D₀ : Notes tr, AgreesAtZero (restore D) D₀ →
      ∀ T : Renormalization (massless tr), Near (massless tr) (Xi.corrA T) (corrAO D₀.R) →
      ∀ (s : LatticeGap.Selection T) (k : ℕ) (W : Fin k → Word), (∀ j, FieldNodes.Positive (W j)) →
        Gram (schwingerMatrix D s.S 0 W)) ∧
    ∀ D₀ : Notes tr, PeriodAgreement D D₀ → ReflectionPositiveO D₀

theorem reflection_test : ReflectionTest :=
  fun _ h => ⟨h.periods,fun _ => h.time,fun _ q _ a s _ => h.zero_time q a s,
    fun _ => h.period_transfer⟩

def Claim : Prop := ScaleTest ∧ CompactnessTest ∧ CommonSelection ∧ ReflectionTest

theorem verified : MassBridge.Claim :=
  ⟨scale_test,compactness_test,common_selection,reflection_test⟩

#print axioms MassBridge.ReflectionTest
#print axioms MassBridge.reflection_test
#print axioms MassBridge.Claim
#print axioms MassBridge.verified

end MassBridge
end
