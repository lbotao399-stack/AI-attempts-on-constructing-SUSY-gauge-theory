import D4Bridge.PersistentWeights

/-! On the original finite coupling measure choose the two regulators together. The price applies to every physical signed probe with these tests. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (e D : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (hθ : 0 < θ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (me : ∀ i j, Measurable (e i j)) (md : ∀ i j, Measurable (D i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (expCost : ∀ i j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D i j x)) ∂μ) ≤ C)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P)
    (α : ℝ) (hα : 0 < α) (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i)
    (vanish : Tendsto ε atTop (𝓝 0))
    (g d : ℕ → ℕ → Ω → ℝ) (mg : ∀ i k, Measurable (g i k))
    (mf : ∀ i k, Measurable (d i k))
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (budget : ∀ i, ∀ᶠ k in atTop, (∫⁻ x, markedCost α ε g d i k x ∂μ) ≤ M)

include hθ hC me md small expCost live hα hε vanish mg mf hM budget in
theorem measured_periods :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ u φ : ℕ → ℕ, StrictMono u ∧ StrictMono φ ∧
      (∀ n, u n ∈ P) ∧ (∀ j, Tendsto (fun n => e (u n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (u n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      persistentWeights P u φ (fun i k => g i k x) (fun i k => d i k x) (Real.log B / α) := by
  filter_upwards [common_marked_regulators μ e D θ hθ C hC me md small expCost P live α hα ε hε vanish g d mg mf M hM budget] with x hx
  obtain ⟨B,hB,u,φ,hu,hφ,hp,he,hd,h⟩ := hx
  exact ⟨B,hB,u,φ,hu,hφ,hp,he,hd,probe_persistence hu hφ hp h⟩

#print axioms XuGap.NativeSchwartz.measured_periods
end XuGap.NativeSchwartz
