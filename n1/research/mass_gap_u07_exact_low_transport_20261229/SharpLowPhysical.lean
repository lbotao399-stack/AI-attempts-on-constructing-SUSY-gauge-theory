import XuGap.SharpLowSelection
import XuGap.SharpLowEntries
import XuGap.SharpLowEvent
import XuGap.Sprint07PhysicalObserver

/-!
# One weighted failure set for every physical request

The geometry need only be supplied away from a charged set.
Its witnesses can depend arbitrarily on the vector and draw.
The event actually tested is the norm of the original lost cut.
-/

noncomputable section
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open scoped ENNReal
namespace XuGap.SharpLow

variable {n m : ℕ} [NeZero n] {A : Type*} [Fintype A] {q c : ℝ}

section
variable {p : Site m → Site n × A → ℝ}
    {T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre}
    {U : Config n} {b : ℝ} (W : ℝ)
    (hb : 0 < b) (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (ht : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1) (hx : Exposure p T b U q c)

include hb in
theorem wave_pos : 0 < wave b W := by
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hb)

include hb hp hr ht hx in
theorem Exposure.observed : Visible U (measured p T b W) q c :=
  hx.visible hp hr ht (wave_pos W hb)

include hb hp hr ht hx in
theorem Exposure.wave_bound (v : Fine n) (hv : Low (basis U) (energy U) q v) :
    Real.exp W / b * ((1-c^2) * ‖v‖^2) ≤ ‖measured p T b W v‖^2 ∧
      ‖measured p T b W v‖^2 ≤ Real.exp W / b * ‖v‖^2 := by
  rw [← wave_sq b W hb]
  exact hx.gram hp hr ht v hv

end

variable {Ω : Type*} [MeasurableSpace Ω] (p : Ω → Site m → Site n × A → ℝ)
    (T : Ω → Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (W : Ω → ℝ)
    (hp' : ∀ r a, Measurable fun ω => p ω r a)
    (ht' : ∀ r a x i, Measurable fun ω => T ω r a x i) (hw : Measurable W)

include hp' ht' hw

omit [NeZero n] in
theorem physical_borel : Borel (fun ω => measured (p ω) (T ω) b (W ω)) :=
  paths_borel p T b (fun ω => wave b (W ω)) hp' ht'
    ((Real.measurable_exp.comp (hw.div_const 2)).div_const (Real.sqrt b))

theorem weighted_misses (ν : Measure Ω) (G : Ω → ℝ≥0∞)
    (u : Ω → Config n) (hu : Measurable u) (hb' : 0 < b) (hc : 0 ≤ c)
    (S : Set Ω)
    (h : ∀ᵐ ω ∂ν, ω ∉ S →
      (∀ r a, 0 ≤ p ω r a) ∧ (∀ r, ∑ a, p ω r a = 1) ∧
      (∀ t, b^4 * (∑ r, ∑ o, p ω r (t,o)) = 1) ∧
      Exposure (p ω) (T ω) b (u ω) q c) :
    let M := fun ω => measured (p ω) (T ω) b (W ω)
    let E := {ω | ¬ Visible (u ω) (M ω) q c}
    MeasurableSet E ∧ (∫⁻ ω in E, G ω ∂ν) ≤ ∫⁻ ω in S, G ω ∂ν := by
  refine ⟨miss_event q hu (physical_borel p T b W hp' ht' hw) hc,?_⟩
  apply lintegral_mono_set'
  filter_upwards [h] with ω hω hbad
  by_contra hs
  obtain ⟨hp₀,hr₀,ht₀,hx₀⟩ := hω hs
  exact hbad (hx₀.observed (W ω) hb' hp₀ hr₀ ht₀)

#print axioms XuGap.SharpLow.wave_pos
#print axioms XuGap.SharpLow.Exposure.observed
#print axioms XuGap.SharpLow.Exposure.wave_bound
#print axioms XuGap.SharpLow.physical_borel
#print axioms XuGap.SharpLow.weighted_misses

end XuGap.SharpLow
