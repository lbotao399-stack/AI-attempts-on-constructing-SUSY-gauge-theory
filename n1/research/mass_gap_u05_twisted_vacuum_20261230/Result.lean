import TwistedVacuum.Fit
import TwistedVacuum.ZeroTime

/-! An unconditional auxiliary inequality and two sufficient criteria for the actual physical comparison. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily}

def Microscopic : Prop :=
  ∀ (n : ℕ) [NeZero n], EvenBox n → ∀ β : ℝ, 0 ≤ β →
    |∫ U, Magnetic.gaugeDensity β U ∂linkMeasure n| ≤ ∫ U, gaugeDensity β U ∂linkMeasure n ∧
    ∀ (u : ℝ), 0 ≤ u → ∀ m : ℝ,
      integralA n β u m = (heatA n β u m : ℂ) ∧
      integralP n β u m = (heatP n β u m : ℂ) ∧
      |heatP n β u m| ≤ heatA n β u m ∧
      ‖integralP n β u m‖ ≤ (integralA n β u m).re ∧
      ‖∫ U : Config n, (Magnetic.gaugeDensity β U : ℂ) *
        microscopic (Magnetic.wilsonH U) u m ∂linkMeasure n‖ ≤
      (∫ U : Config n, (gaugeDensity β U : ℂ) *
        microscopic (wilsonH U) u m ∂linkMeasure n).re

theorem finite_bound : Microscopic := by
  intro n _ hn β hb
  exact ⟨gauge_bound hn hb,fun _ hu m =>
    ⟨real_A hn hb hu m,real_P hn hb hu m,thermal_bound hn hb hu m,full_bound hn hb hu m,
      plane_bound hn hb hu m⟩⟩

def Claim : Prop :=
  Microscopic ∧
  (∀ (n : ℕ) (H : Op n) (m : ℝ), microscopic H 0 m = (1 + (m : ℂ)) ^ (6 * n ^ 4)) ∧
  (∀ (f : CouplingFamily) (S : Disk f), LocalBounds S → TwistBound S) ∧
  (∀ (f : CouplingFamily) (S : Disk f), PacketBounds S → TwistBound S)

theorem verified : Claim :=
  ⟨finite_bound,(fun _ => zero_time_plane),(fun _ S => twist_bound S),fun _ S => analytic_twist S⟩

#print axioms TwistedVacuum.Microscopic
#print axioms TwistedVacuum.finite_bound
#print axioms TwistedVacuum.Claim
#print axioms TwistedVacuum.verified

end TwistedVacuum
end
