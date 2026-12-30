import XuGap.TransportProbe
import XuGap.TransportPower

/-! Both physical global terms with the same samples, tests and normalizing law. -/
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

def barrier (J : ℕ) (D : ℝ) :=
  (D - Real.log (floorMass J))/damping (spacing J)

theorem barrier_nonneg (J : ℕ) {D : ℝ} (hd : 0 ≤ D) : 0 ≤ barrier J D := by
  have h : 2 * spacing J ≤ Real.pi := by
    have ht : 1 ≤ (tones J:ℝ) := by exact_mod_cast tones_pos J
    linarith only [arc_limit J, mul_le_mul_of_nonneg_right ht (spacing_pos J).le]
  exact div_nonneg (sub_nonneg.mpr ((Real.log_nonpos (floor_pos J).le (floor_small J)).trans hd))
    (damping_pos (spacing_pos J) h).le

def probeMass (r : XuGap.ActualU1FiniteRegulator) (κ b : ℝ) :=
  r.spacing * κ/b

def globalPrice (r : XuGap.ActualU1FiniteRegulator) (ρ : ℝ) :=
  r.spacing^2 * moment r (r.spacing * ρ) / (2*(r.spacing * ρ)^2)

def globalStrong (r : XuGap.ActualU1FiniteRegulator) (ρ : ℝ) :=
  r.spacing^2 * strong r (r.spacing * ρ) goldStep / (2*(r.spacing * ρ)^2)

theorem physical_global [IsProbabilityMeasure μ]
    {b κ ρ D E F : ℝ} {A B : ℂ} (hb : 0 < b) (hk : 0 < κ) (hr : 0 < ρ)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hf : E ≤ suppression b ρ κ * F)
    (hp : MeasurePreserving base μ (law r (probeMass r κ b)))
    (h : Tests μ L n)
    (hc : ∀ᵐ x ∂μ, chain L n x (indexValue r (base x)) J)
    (hz : sampleBounds r (probeMass r κ b) A B D (spacing J) (tones J))
    (hy : fourRays r (r.spacing*ρ) A B (suppression b ρ κ) E)
    (hv : suppression b ρ κ * (barrier J D + F) ≤ 1/8) :
    globalPrice r ρ ≤ price goldStep κ (barrier J D + F) * b^2 ∧
    globalStrong r ρ ≤ 4*price goldStep κ (barrier J D + F) * b^2 := by
  have hu := suppression_nonneg b ρ κ
  have hM : 0 < probeMass r κ b := div_pos (mul_pos r.spacing_pos hk) hb
  obtain ⟨h₀,hs⟩ := small_box hu (barrier_nonneg J hd) he hf hv
  obtain ⟨hm,hw⟩ := actual_moments (mul_pos r.spacing_pos hr) hM hp h hc hd hz
    (K := barrier J D) le_rfl hu hy h₀ hs
  exact ⟨pressure_price r.spacing_pos hr hk goldStep_pos hf hm,
    weighted_price r.spacing_pos hr hk goldStep_pos hf hw⟩

#print axioms XuGap.LocalIndex.barrier
#print axioms XuGap.LocalIndex.barrier_nonneg
#print axioms XuGap.LocalIndex.probeMass
#print axioms XuGap.LocalIndex.globalPrice
#print axioms XuGap.LocalIndex.globalStrong
#print axioms XuGap.LocalIndex.physical_global

end XuGap.LocalIndex
end
