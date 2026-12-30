import XuGap.SharpLowPhysical
import XuGap.SharpSeaHistory

/-!
# The event on the actual uncut positive sea

All columns are functions of the entire underlying draw. Neither the
membership witnesses for path exposure nor the geometry on the dead
set have to be selected measurably.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea XuGap.OriginalMeasure
namespace XuGap.SharpLow

variable {n k : ℕ} [NeZero n] {I Ω A : Type} [MeasurableSpace Ω] [Fintype A]
    (S : Experiment n I Ω)
    (p : Ω → Site k → Site n × A → ℝ)
    (T : Ω → Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (W : Ω → ℝ) {c : ℝ} (q : ℝ)
    (hp : ∀ r a, Measurable fun ω => p ω r a)
    (ht : ∀ r a x i, Measurable fun ω => T ω r a x i)
    (hw : Measurable W)

def Calibrated (p : Site k → Site n × A → ℝ) (b : ℝ) : Prop :=
  (∀ r a, 0 ≤ p r a) ∧ (∀ r, ∑ a, p r a = 1) ∧
  (∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1)

include hp ht hw in
theorem paid_selection (hb : 0 < b) (hc : 0 ≤ c)
    (G : Set Ω)
    (hx : ∀ ω ∉ G, gaugeDensity S.β (S.D.link ω) ≠ 0 →
      Calibrated (p ω) b ∧ Exposure (p ω) (T ω) b (S.D.link ω) q c) :
    let M := fun ω => measured (p ω) (T ω) b (W ω)
    let E := {ω | ¬ Visible (S.D.link ω) (M ω) q c}
    Borel M ∧ MeasurableSet E ∧ S.μ.real E ≤ S.μ.real G := by
  have hm := physical_borel p T b W hp ht hw
  refine ⟨hm,miss_event q S.D.measurable hm hc,?_⟩
  letI := S.prob
  apply ENNReal.toReal_mono (measure_ne_top S.μ G)
  apply measure_mono_ae
  filter_upwards [S.support] with ω ha hn
  by_contra h
  obtain ⟨⟨hp₀,hr₀,hb₀⟩,he⟩ := hx ω h ha
  exact hn (he.observed (W ω) hb hp₀ hr₀ hb₀)

#print axioms XuGap.SharpLow.Calibrated
#print axioms XuGap.SharpLow.paid_selection

end XuGap.SharpLow
