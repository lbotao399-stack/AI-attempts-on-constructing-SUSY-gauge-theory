import XuGap.Sprint07FailureBorel
import XuGap.Sprint07AliasObstruction
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
A clipped failure estimate on the original history. No selection of the
optimizing dual as a measurable function of the history is needed.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open scoped ENNReal

variable {n m : ℕ} [NeZero n] {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]

/-- Outside S one only pays the intermediate excess relative to a
reserved amount d. The same weight W occurs on both sides, including
on S. No independence from the gauge, rows, or auxiliary choices. -/
theorem weighted_failure (ν : Measure Ω) (g : Ω → Config n)
    (p : Ω → Site m → Site n × A → ℝ)
    (T : Ω → Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b : ℝ) (σ : Ω → ℝ) (q τ μ ρ d : ℝ) (hτ : τ ≤ μ) (hρ : μ < ρ) (hd : 0 < d)
    (hp : ∀ ω r a, 0 ≤ p ω r a) (hr : ∀ ω r, ∑ a, p ω r a = 1)
    (hc : ∀ ω t, b^4 * (∑ r, ∑ o, p ω r (t, o)) = 1)
    (hD : Measurable fun ω => (dirac (g ω)).toContinuousLinearMap)
    (hB : Measurable fun ω => (retained (p ω) (T ω) b (σ ω)).toContinuousLinearMap)
    (S : Set Ω) (hS : MeasurableSet S) (W : Ω → ℝ≥0∞) (hW : Measurable W)
    (r : Ω → ℝ)
    (h : ∀ ω ∉ S, ∀ w, ∃ y,
      let z := observed (g ω) (retained (p ω) (T ω) b (σ ω)) q y
      let e := activeEnergy (energy (g ω)) q τ
      Matches (basis (g ω)) e τ μ w z ∧
      (σ ω)^2 * ‖y‖^2 + d * ‖w‖^2 ≤ (ρ - τ) * ‖w‖^2 + credit e τ w ∧
      window (basis (g ω)) e τ μ ρ z ≤ r ω * ‖w‖^2) :
    (∫⁻ ω in {ω | ¬ HiddenGap (g ω) (retained (p ω) (T ω) b (σ ω)) q τ}, W ω ∂ν) ≤
      (∫⁻ ω in S, W ω ∂ν) +
      ∫⁻ ω in Sᶜ, W ω * min 1 (ENNReal.ofReal (r ω / d)) ∂ν := by
  let B := fun ω => retained (p ω) (T ω) b (σ ω)
  have hbad := measurable_failure q τ g B hD hB
  have hgood (ω) (ho : ω ∉ S) (hle : r ω ≤ d) : HiddenGap (g ω) (B ω) q τ := by
    apply path_window (g ω) q τ (p ω) (T ω) b (σ ω) μ ρ hτ hρ (hp ω) (hr ω) (hc ω)
    intro w
    obtain ⟨y, hm, hy, hw⟩ := h ω ho w
    exact ⟨y, hm, (add_le_add_left
      (hw.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))) _).trans hy⟩
  rw [← lintegral_indicator hbad, ← lintegral_indicator hS,
    ← lintegral_indicator hS.compl, ← lintegral_add_left (hW.indicator hS)]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases hf : ¬ HiddenGap (g ω) (B ω) q τ
  · rw [Set.indicator_of_mem hf]
    by_cases ho : ω ∈ S
    · rw [Set.indicator_of_mem ho]
      exact le_add_right le_rfl
    · have hlt : d < r ω := lt_of_not_ge (fun hle => hf (hgood ω ho hle))
      have h1 : 1 ≤ ENNReal.ofReal (r ω / d) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_div hd).mpr hlt.le)
      rw [Set.indicator_of_not_mem ho, Set.indicator_of_mem (show ω ∈ Sᶜ from ho),
        min_eq_left h1, mul_one, zero_add]
  · rw [Set.indicator_of_not_mem hf]
    exact zero_le _

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.weighted_failure
