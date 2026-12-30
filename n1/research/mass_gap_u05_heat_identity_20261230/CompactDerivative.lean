import ThermalWords.Gauge
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation under the compact link integral, using a bound on a unit interval about the requested real parameter. -/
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
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}

omit [NeZero n] in
theorem compact_derive {F G : ℝ → Config n → ℂ}
    (f : ∀ t, Continuous (F t))
    (g : Continuous fun p : ℝ × Config n => G p.1 p.2)
    (e : ∀ t U, HasDerivAt (fun s => F s U) (G t U) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ U, F s U ∂linkMeasure n) (∫ U, G t U ∂linkMeasure n) t := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have s := (isCompact_closedBall t 1).prod (isCompact_univ (X:=Config n))
  obtain ⟨b,hb⟩ := s.exists_bound_of_continuousOn g.continuousOn
  have i : Integrable (F t) (linkMeasure n) :=
    (f t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c : Continuous (G t) := g.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᵐ U ∂linkMeasure n, ∀ x ∈ Metric.ball t 1, ‖G x U‖ ≤ b :=
    Eventually.of_forall fun U x hx => hb (x,U) ⟨Metric.ball_subset_closedBall hx,trivial⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) zero_lt_one
    (Eventually.of_forall fun x => (f x).aestronglyMeasurable) i c.aestronglyMeasurable h
    (integrable_const b) (Eventually.of_forall fun U x _ => e x U)).2

#print axioms ThermalWords.compact_derive

end ThermalWords
end
