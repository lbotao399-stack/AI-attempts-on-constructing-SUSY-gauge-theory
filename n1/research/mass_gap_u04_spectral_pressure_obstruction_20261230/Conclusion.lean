import SoftRank.Normalize
import SoftRank.Sequence

/-! Two continuous physical tests probe the inverse scale of the low band. -/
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

def rawPair (β m a : ℝ) (n : ℕ) [NeZero n] (L : ℝ) : Prop :=
  ∃ f : Config n → Fin 2 → Slot n → ℂ,
    Continuous f ∧ Continuous (fun U i => smearedGluinoRow a (f U i)) ∧
    (∀ U i, physicalLen a (f U i) ≤ 1) ∧
    L ≤ ‖expectation β m 2 (fun U i => smearedGluinoRow a (f U i))‖

theorem ready.two_rows (h : ready β m t n k) (hk : 0 < k) (e : Even n) (ha : 0 < a) :
    rawPair β m a n (a/(8*t)) := by
  have ht := h.2.2.1
  obtain ⟨z,hz,hperm,hg⟩ := h.gain hk
  let f := fun U i => calibrate a (sensor a (t/2) m U (z U) i)
  have hv := sensor_continuous a (t/2) m hz
  have hc : Continuous f := continuous_pi fun i =>
    continuous_const.smul ((continuous_apply i).comp hv)
  have heq : (fun U i => smearedGluinoRow a (f U i)) =
      fun U => sensor a (t/2) m U (z U) := by
    funext U i
    exact calibrated ha _
  refine ⟨f,hc,heq.symm ▸ hv,fun U i => paid ha (sensor_bound ha (by linarith) (hperm U) i),?_⟩
  rw [heq]
  exact lower_read e h.1 ha ht h.2.2.2.1 hg

section
variable {β' m' t' a' : ℕ → ℝ} {n' : ℕ → ℕ} [∀ i, NeZero (n' i)]

theorem growing.two_rows (h : growing β' m' t' n') (he : ∀ᶠ i in atTop, Even (n' i))
    (ha : ∀ᶠ i in atTop, 0 < a' i) (ht : Tendsto (fun i => a' i / t' i) atTop atTop)
    (B : ℝ) : ∀ᶠ i in atTop, rawPair (β' i) (m' i) (a' i) (n' i) B := by
  filter_upwards [h 1,he,ha,ht.eventually (eventually_ge_atTop (8*B))] with i hi e hpos hlarge
  obtain ⟨f,hf,hc,hb,hlo⟩ := hi.two_rows (by decide) e hpos
  exact ⟨f,hf,hc,hb,(show B ≤ a' i/(8*t' i) by
    calc
      B ≤ a' i / t' i / 8 := by linarith
      _ = _ := by ring).trans hlo⟩
end

#print axioms SoftRank.rawPair
#print axioms SoftRank.ready.two_rows
#print axioms SoftRank.growing.two_rows

end SoftRank
end
