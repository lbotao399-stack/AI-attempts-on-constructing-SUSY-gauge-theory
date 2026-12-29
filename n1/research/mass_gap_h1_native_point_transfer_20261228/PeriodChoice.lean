import D4Bridge.PeriodDeficit
import D4Bridge.PeriodErrors

/-! All fixed shifts on the same periods after the coupling is chosen. No pointwise supremum over the errors and no adaptive choice of shift are used. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

omit [MeasurableSpace Ω] in
theorem deficit_log_bound {θ B : ℝ} (hθ : 0 < θ) (hB : 0 < B)
    (D : ℕ → Ω → ℝ) (x : Ω) (h : deficitSum θ D x < ENNReal.ofReal B) (j : ℕ) :
    D j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ := by
  have ha := lt_of_le_of_lt (ENNReal.le_tsum
    (f := fun i => ENNReal.ofReal (periodWeight i) * ENNReal.ofReal (Real.exp (θ * D i x))) j) h
  rw [← ENNReal.ofReal_mul (periodWeight_pos j).le] at ha
  have he : periodWeight j * Real.exp (θ * D j x) < B :=
    lt_of_not_ge fun hge => (not_le.mpr ha) (ENNReal.ofReal_le_ofReal hge)
  unfold periodWeight at he
  rw [one_div, inv_mul_eq_div] at he
  have hp : 0 < ((j:ℝ)+1)*(j+2) := by positivity
  rw [le_div_iff₀ hθ, mul_comm, ← Real.log_mul hB.ne' hp.ne', Real.le_log_iff_exp_le
    (mul_pos hB hp)]
  exact ((div_lt_iff₀ hp).mp he).le

theorem common_periods
    (e D : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (hθ : 0 < θ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (me : ∀ i j, Measurable (e i j)) (md : ∀ i j, Measurable (D i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (expCost : ∀ i j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D i j x)) ∂μ) ≤ C)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, p n ∈ P) ∧
      (∀ j, Tendsto (fun n => e (p n) j x) atTop (𝓝 0)) ∧
      ∀ n j, D (p n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ := by
  obtain ⟨k,hk,pk,ek⟩ := common_error_periods μ e me small P live
  have hb := bounded_subsequence_ae μ (fun n => deficitSum θ (D (k n)))
    (fun n => deficit_measurable _ _ (md _)) C hC
    (fun n => deficit_integral μ _ _ (md _) _ (expCost _))
  filter_upwards [ek,hb] with x he hh
  obtain ⟨B,hB,m,hm,hall⟩ := hh
  exact ⟨B,hB,k ∘ m,hk.comp hm,fun n => pk (m n),
    fun j => (he j).comp hm.tendsto_atTop,fun n => deficit_log_bound hθ hB _ x (hall n)⟩

#print axioms XuGap.NativeSchwartz.deficit_log_bound
#print axioms XuGap.NativeSchwartz.common_periods
end XuGap.NativeSchwartz
