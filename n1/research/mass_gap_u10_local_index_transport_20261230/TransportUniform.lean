import XuGap.TransportPhysical
import XuGap.TransportRegime

/-! Apply the two pressure estimates to a sequence of actual positive laws. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology Asymptotics XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea

structure Experiment (r : XuGap.ActualU1FiniteRegulator) (b ρ κ D F : ℝ) (J : ℕ) where
  history : Type
  space : MeasurableSpace history
  μ : @Measure history space
  prob : IsProbabilityMeasure μ
  base : history → r.gaugeConfig
  L : ℕ → Level history
  n : ℕ
  A : ℂ
  B : ℂ
  E : ℝ
  running : 0 < b
  physical : 0 < ρ
  tolerance : 0 ≤ E
  error : E ≤ suppression b ρ κ * F
  marginal : @MeasurePreserving _ _ space _ base μ (law r (probeMass r κ b))
  tests : @Tests history space μ L n
  transport : ∀ᵐ x ∂μ, chain L n x (indexValue r (base x)) J
  samples : sampleBounds r (probeMass r κ b) A B D (spacing J) (tones J)
  residual : fourRays r (r.spacing*ρ) A B (suppression b ρ κ) E

variable {r : XuGap.ActualU1FiniteStages} {b ρ : ℕ → ℝ} {κ D F : ℝ} {J : ℕ}

theorem global_nonneg (s : XuGap.ActualU1FiniteRegulator) (m : ℝ) :
    0 ≤ globalPrice s m ∧ 0 ≤ globalStrong s m := by
  constructor
  · unfold globalPrice moment
    exact div_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (by positivity)
  · unfold globalStrong strong
    exact div_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg
      fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)) (by positivity)

theorem rate_at_cutoff (hk : 0 < κ) (hd : 0 ≤ D)
    {s : XuGap.ActualU1FiniteRegulator} {x y : ℝ}
    (h : Nonempty (Experiment s x y κ D F J))
    (hv : suppression x y κ * (barrier J D + F) ≤ 1/8) :
    globalPrice s y ≤ price goldStep κ (barrier J D + F) * x^2 ∧
    globalStrong s y ≤ 4*price goldStep κ (barrier J D + F) * x^2 := by
  obtain ⟨t⟩ := h
  letI := t.space
  letI := t.prob
  exact physical_global t.running hk t.physical hd t.tolerance t.error
    t.marginal t.tests t.transport t.samples t.residual hv

theorem uniform_pressure (hk : 0 < κ) (hd : 0 ≤ D)
    (h : ∀ᶠ i in atTop, Nonempty (Experiment (r i) (b i) (ρ i) κ D F J))
    (ht : Tendsto (fun i => b i * ρ i) atTop (𝓝 0)) :
    (fun i => globalPrice (r i) (ρ i)) =O[atTop] (fun i => (b i)^2) ∧
    (fun i => globalStrong (r i) (ρ i)) =O[atTop] (fun i => (b i)^2) := by
  have he := h.and (small_regime ht κ (barrier J D + F))
  constructor
  · refine pressure_regime (G := price goldStep κ (barrier J D + F)) ?_
    filter_upwards [he] with i hi
    exact ⟨(global_nonneg _ _).1, (rate_at_cutoff hk hd hi.1 hi.2).1⟩
  · refine pressure_regime (G := 4*price goldStep κ (barrier J D + F)) ?_
    filter_upwards [he] with i hi
    exact ⟨(global_nonneg _ _).2, (rate_at_cutoff hk hd hi.1 hi.2).2⟩

#print axioms XuGap.LocalIndex.Experiment
#print axioms XuGap.LocalIndex.global_nonneg
#print axioms XuGap.LocalIndex.rate_at_cutoff
#print axioms XuGap.LocalIndex.uniform_pressure

end XuGap.LocalIndex
end
