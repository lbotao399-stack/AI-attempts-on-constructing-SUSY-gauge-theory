import XuGap.TransportScale
import XuGap.TransportAngles
import XuGap.WardImbalanceTight

/-! From the entire marked event at one positive probe to two uncentered moment estimates. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {r : XuGap.ActualU1FiniteRegulator} {base : Ω → r.gaugeConfig}
variable {L : ℕ → Level Ω} {n J : ℕ}

variable [IsProbabilityMeasure μ] {M m : ℝ}

theorem actual_window (hM : 0 < M) (hp : MeasurePreserving base μ (law r M))
    (h : Tests μ L n) (hc : ∀ᵐ x ∂μ, chain L n x (indexValue r (base x)) J) :
    1/2 ≤ window r M (segment J) :=
  half_mass (read := indexValue r) hp h hc (window_int r M hM _)

theorem actual_moments (hm : 0 < m) (hM : 0 < M)
    (hp : MeasurePreserving base μ (law r M))
    (h : Tests μ L n)
    (hc : ∀ᵐ x ∂μ, chain L n x (indexValue r (base x)) J)
    {A B : ℂ} {D u E K : ℝ} (hd : 0 ≤ D)
    (hz : sampleBounds r M A B D (spacing J) (tones J))
    (hk : (D - Real.log (floorMass J))/damping (spacing J) ≤ K)
    (hu : 0 ≤ u) (hr : fourRays r m A B u E)
    (h₀ : 0 ≤ 4*u*K+4*E) (hs : 4*u*K+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 64*(u*K+E) ∧
    goldStep^2 * strong r m goldStep ≤ 256*(u*K+E) := by
  have hw := (atom_margin J).trans_le (actual_window hM hp h hc)
  exact ⟨probe_window r m hm (tones_pos J) hM (floor_pos J) (floor_small J)
    (spacing_pos J) (arc_limit J) hd hw hz hk hu hr h₀ hs,
    sector_tail r m hm (tones_pos J) hM (floor_pos J) (floor_small J)
    (spacing_pos J) (arc_limit J) hd hw hz hk hu hr h₀ hs⟩

#print axioms XuGap.LocalIndex.actual_window
#print axioms XuGap.LocalIndex.actual_moments

end XuGap.LocalIndex
end
