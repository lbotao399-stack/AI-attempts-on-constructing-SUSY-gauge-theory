import SoftRank.Capture
import SoftRank.SmallRow

/-! Positive integrated gain from an event with one low native mode pair. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology
variable {u a : ℝ} {ξ : Slot n → ℂ}

def gain (β m : ℝ) (z : Config n → Slot n → ℂ) :=
  ∫ U : Config n, basicWeight β m U * len (z U)^2 ∂linkMeasure n

theorem ready.gain (h : ready β m t n k) (hk : 0 < k) :
    ∃ z : Config n → Slot n → ℂ, Continuous z ∧
      (∀ U, permitted (majoranaExtension U m) (t/2) (z U)) ∧
      base β m n/16 ≤ SoftRank.gain β m z := by
  obtain ⟨_,_,ht,hb,keep,b,V,hscale,hd,hV,he,hc⟩ := h
  have hw : Continuous (basicWeight (n:=n) β m) := by
    rw [← from_zero (by decide : 0 < 1)]
    exact density_continuous _ _ _ _
  have h0 : 0 ≤ basicWeight (n:=n) β m :=
    fun U => mul_nonneg (density_nonneg β U) (norm_nonneg _)
  have hi : Integrable (basicWeight β m) (linkMeasure n) := by
    rw [← from_zero (by decide : 0 < 1)]
    exact density_integrable _ _ _ _
  have hh : 0 < massOf β m V := by linarith
  have hu : 0 < t/2 := by linarith
  have hs : ∀ U ∈ V, basicWeight β m U ≠ 0 → possible (majoranaExtension U m) (t/2) := by
    intro U hU h
    have hg : gaugeDensity β U ≠ 0 := left_ne_zero_of_mul h
    apply can_read hg hu (by linarith) hd
    exact lt_of_lt_of_le (by omega : 0 < 2*k) (he U hU hg)
  obtain ⟨z,hz,hperm,hg⟩ :=
    capture (majoranaExtension_continuous m) hu hw h0 hi hV hh hs
  exact ⟨z,hz,hperm,(show base β m n/16 ≤ massOf β m V/8 by linarith).trans hg⟩

#print axioms SoftRank.gain
#print axioms SoftRank.ready.gain

end SoftRank
end
