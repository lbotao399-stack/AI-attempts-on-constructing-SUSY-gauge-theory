import ThermalWords.Gauge
import ThermalWords.MassContraction
import ThermalWords.Continuity

/-! Massive and massless Berezin integrals against the same collar, with no modification of the gauge action. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}

def softValue (P : Config n → Obs n) (u m : ℝ) (U : Config n) :=
  Tested P U (withMass (smooth U u) m)

def sharpValue (P : Config n → Obs n) (m : ℝ) (U : Config n) := berezin U m (P U)

theorem soft_continuous (p : P ∈ Good n) (u m : ℝ) : Continuous (softValue P u m) :=
  tested_continuous p (continuous_const.add (continuous_const.smul (smooth_continuous n u)))

theorem sharp_eq (P : Config n → Obs n) (m : ℝ) (U : Config n) :
    sharpValue P m U = Tested P U (massive U m) := by
  rw [sharpValue,berezin_eq]
  rfl

theorem soft_bounded (p : Size P B) (u : ℝ) (hm : |m| ≤ 1) (U : Config n) :
    ‖softValue P u m U‖ ≤ B :=
  p.point U _ (smooth_contraction U u hm)

theorem sharp_bounded (p : Size P B) (hm : |m| ≤ 1) (s : gaugeDensity β U ≠ 0) :
    ‖sharpValue P m U‖ ≤ B := by
  rw [sharp_eq]
  exact p.point U _ (massive_contraction s hm)

theorem value_error (p : Size P B) (hu : 0 ≤ u) (hm : |m| ≤ 1)
    (s : gaugeDensity β U ≠ 0) :
    ‖softValue P u m U - sharpValue P m U‖ ≤ B * (|1-m| * Real.exp (-u)) := by
  rw [sharp_eq]
  exact (p.sub U _ _ (smooth_contraction _ _ hm) (massive_contraction s hm)).trans
    (mul_le_mul_of_nonneg_left (massive_error s hu m) p.nonneg)

theorem integration_error (g : P ∈ Good n) (p : Size P B) (β : ℝ) (hu : 0 ≤ u)
    (hm : |m| ≤ 1) :
    ‖linkRead β (softValue P u m) - linkRead β (sharpValue P m)‖ ≤
      gaugeMass n β * (B * (|1-m| * Real.exp (-u))) :=
  link_error (summable_links (soft_continuous g u m)) (good_integrable β m g)
    (fun _ s => value_error p hu hm s)

#print axioms ThermalWords.softValue
#print axioms ThermalWords.sharpValue
#print axioms ThermalWords.soft_continuous
#print axioms ThermalWords.sharp_eq
#print axioms ThermalWords.soft_bounded
#print axioms ThermalWords.sharp_bounded
#print axioms ThermalWords.value_error
#print axioms ThermalWords.integration_error

end ThermalWords
end
