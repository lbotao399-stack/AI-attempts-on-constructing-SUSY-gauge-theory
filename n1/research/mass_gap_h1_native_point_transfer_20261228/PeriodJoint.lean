import D4Bridge.PeriodChoice

/-! A joint budget on the actual inner cutoff and outer period. Only the lower limit of the cutoff integrals is required separately at each period. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e D : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (hθ : 0 < θ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (me : ∀ i j, Measurable (e i j)) (md : ∀ i j, Measurable (D i j))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j,
      (∫⁻ x, ENNReal.ofReal |e i j x| ∂μ) ≤ ENNReal.ofReal ε)
    (expCost : ∀ i j, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * D i j x)) ∂μ) ≤ C)
    (P : Set ℕ) (live : ∃ᶠ i in atTop, i ∈ P)

def fixedPeriodCost (w : ℕ → ℕ → Ω → ℝ≥0∞) (i : ℕ) (x : Ω) : ℝ≥0∞ :=
  liminf (fun k => w i k x) atTop

theorem fixed_cost_integral (w : ℕ → ℕ → Ω → ℝ≥0∞)
    (mw : ∀ i k, Measurable (w i k)) (i : ℕ) :
    (∫⁻ x, fixedPeriodCost w i x ∂μ) ≤ liminf (fun k => ∫⁻ x, w i k x ∂μ) atTop :=
  lintegral_liminf_le (mw i)

include hθ hC me md small expCost live in
theorem joint_periods (w : ℕ → ℕ → Ω → ℝ≥0∞)
    (mw : ∀ i k, Measurable (w i k)) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (cost : ∀ i, liminf (fun k => ∫⁻ x, w i k x ∂μ) atTop ≤ M) :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, p n ∈ P) ∧
      (∀ j, Tendsto (fun n => e (p n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (p n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      ∀ n, ∃ᶠ k in atTop, w (p n) k x < ENNReal.ofReal B := by
  obtain ⟨k,hk,pk,ek⟩ := common_error_periods μ e me small P live
  let u (i : ℕ) (x : Ω) := deficitSum θ (D i) x + fixedPeriodCost w i x
  have meas (i : ℕ) : Measurable (u i) :=
    (deficit_measurable θ _ (md i)).add (Measurable.liminf (mw i))
  have hu (i : ℕ) : (∫⁻ x, u i x ∂μ) ≤ C + M := by
    unfold u
    rw [lintegral_add_left (deficit_measurable θ _ (md i))]
    exact add_le_add (deficit_integral μ θ _ (md i) C (expCost i))
      ((fixed_cost_integral μ w mw i).trans (cost i))
  have hb := bounded_subsequence_ae μ (fun n => u (k n)) (fun n => meas _)
    (C + M) (ENNReal.add_ne_top.mpr ⟨hC,hM⟩) (fun n => hu _)
  filter_upwards [ek,hb] with x he hh
  obtain ⟨B,hB,m,hm,hall⟩ := hh
  refine ⟨B,hB,k ∘ m,hk.comp hm,fun n => pk (m n),
    fun j => (he j).comp hm.tendsto_atTop,?_,?_⟩
  · intro n
    exact deficit_log_bound hθ hB (D (k (m n))) x ((le_self_add).trans_lt (hall n))
  · intro n
    have hv : fixedPeriodCost w (k (m n)) x < ENNReal.ofReal B :=
      le_add_self.trans_lt (hall n)
    exact frequently_lt_of_liminf_lt (h := hv)

#print axioms XuGap.NativeSchwartz.fixedPeriodCost
#print axioms XuGap.NativeSchwartz.fixed_cost_integral
#print axioms XuGap.NativeSchwartz.joint_periods
end XuGap.NativeSchwartz
