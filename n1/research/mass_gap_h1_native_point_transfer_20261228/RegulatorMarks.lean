import D4Bridge.RegulatorDiagonal
import D4Bridge.PeriodMark

/-! One fine subsequence serves all selected periods. An eventual bound on the integral for each fixed period replaces the lower-limit bound used for separate choices. -/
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
theorem common_marked_regulators :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ p φ : ℕ → ℕ, StrictMono p ∧ StrictMono φ ∧
      (∀ n, p n ∈ P) ∧ (∀ j, Tendsto (fun n => e (p n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (p n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      ∀ κ : ℝ, 0 < κ → ∀ᶠ n in atTop, ∀ k ≥ n,
        g (p n) (φ k) x ≤ Real.log B / α ∧ d (p n) (φ k) x ≤ κ / 2 := by
  obtain ⟨l,hl,hP,hE⟩ := common_error_periods μ e me small P live
  let w := fun i k x => deficitSum θ (D (l i)) x + markedCost α ε g d (l i) k x
  have mw (i k : ℕ) : Measurable (w i k) :=
    (deficit_measurable θ _ (md _)).add
      ((Real.continuous_exp.measurable.comp ((mg (l i) k).const_mul α)).ennreal_ofReal.add
        (((mf (l i) k).div_const _).ennreal_ofReal))
  have cost (i : ℕ) : ∀ᶠ k in atTop, (∫⁻ x, w i k x ∂μ) ≤ C + M := by
    filter_upwards [budget (l i)] with k hk
    unfold w
    rw [lintegral_add_left (deficit_measurable θ _ (md _))]
    exact add_le_add (deficit_integral μ θ _ (md _) C (expCost _)) hk
  filter_upwards [hE,common_regulators w mw μ (C+M) (ENNReal.add_ne_top.mpr ⟨hC,hM⟩) cost]
    with x he hx
  obtain ⟨B,hB,p,φ,hp,hφ,ok⟩ := hx
  refine ⟨B,hB,l ∘ p,φ,hl.comp hp,hφ,fun n => hP _,fun j => (he j).comp hp.tendsto_atTop,?_,?_⟩
  · exact fun n => deficit_log_bound hθ hB (D (l (p n))) x
      (le_self_add.trans_lt (ok n n le_rfl))
  intro κ hκ
  have lim : Tendsto (fun n => B * ε (l (p n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (vanish.comp (hl.comp hp).tendsto_atTop).const_mul B
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hκ))] with n hn
  intro k hk
  have b : markedCost α ε g d (l (p n)) (φ k) x < ENNReal.ofReal B :=
    le_add_self.trans_lt (ok n k hk)
  obtain ⟨a,z⟩ := mark_bounds hα (hε (l (p n))) b
  exact ⟨a.le,(z.trans hn).le⟩

#print axioms XuGap.NativeSchwartz.common_marked_regulators
end XuGap.NativeSchwartz
