import D4Bridge.PeriodJoint

/-! One nonnegative cost tests the contrast and defect at the same cutoff. A lower integral limit suffices for a cofinal set of good cutoffs. -/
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

def markedCost (α : ℝ) (ε : ℕ → ℝ) (g d : ℕ → ℕ → Ω → ℝ)
    (i k : ℕ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (α * g i k x)) + ENNReal.ofReal (d i k x / ε i)

theorem mark_bounds {α ε g d B : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (h : ENNReal.ofReal (Real.exp (α * g)) + ENNReal.ofReal (d / ε) < ENNReal.ofReal B) :
    g < Real.log B / α ∧ d < B * ε := by
  have imp : ∀ {r : ℝ}, ENNReal.ofReal r < ENNReal.ofReal B → r < B :=
    fun hr => lt_of_not_ge (fun hge => (not_le.mpr hr) (ENNReal.ofReal_le_ofReal hge))
  have hex := imp (le_self_add.trans_lt h)
  refine ⟨(lt_div_iff₀ hα).mpr ?_, (div_lt_iff₀ hε).mp (imp (le_add_self.trans_lt h))⟩
  rw [mul_comm]
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hex)).mpr hex

variable
    (α : ℝ) (hα : 0 < α) (ε : ℕ → ℝ) (hε : ∀ i, 0 < ε i)
    (vanish : Tendsto ε atTop (𝓝 0))
    (g d : ℕ → ℕ → Ω → ℝ) (mg : ∀ i k, Measurable (g i k))
    (mf : ∀ i k, Measurable (d i k))
    (M : ℝ≥0∞) (hM : M ≠ ∞)
    (budget : ∀ i, liminf (fun k => ∫⁻ x, markedCost α ε g d i k x ∂μ) atTop ≤ M)

include hθ hC me md small expCost live hα hε vanish mg mf hM budget in
theorem marked_periods :
    ∀ᵐ x ∂μ, ∃ B : ℝ, 0 < B ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ n, p n ∈ P) ∧
      (∀ j, Tendsto (fun n => e (p n) j x) atTop (𝓝 0)) ∧
      (∀ n j, D (p n) j x ≤ (Real.log B + Real.log (((j:ℝ)+1)*(j+2))) / θ) ∧
      ∀ κ : ℝ, 0 < κ → ∀ᶠ n in atTop, ∃ᶠ k in atTop,
        g (p n) k x ≤ Real.log B / α ∧ d (p n) k x ≤ κ / 2 := by
  have mm : ∀ i k, Measurable (markedCost α ε g d i k) :=
    fun i k => ((Real.continuous_exp.measurable.comp ((mg i k).const_mul α)).ennreal_ofReal).add
      (((mf i k).div_const _).ennreal_ofReal)
  filter_upwards [joint_periods μ e D θ hθ C hC me md small expCost P live
    (markedCost α ε g d) mm M hM budget] with x hx
  obtain ⟨B,hB,p,hp,hP,hE,hD,hk⟩ := hx
  refine ⟨B,hB,p,hp,hP,hE,hD,?_⟩
  intro κ hκ
  have hlim : Tendsto (fun n => B * ε (p n)) atTop (𝓝 0) := by
    simpa using (vanish.comp hp.tendsto_atTop).const_mul B
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hκ))] with n hn
  apply (hk n).mono
  intro k h
  obtain ⟨hg,hd⟩ := mark_bounds hα (hε (p n)) h
  exact ⟨hg.le,(hd.trans hn).le⟩

#print axioms XuGap.NativeSchwartz.markedCost
#print axioms XuGap.NativeSchwartz.mark_bounds
#print axioms XuGap.NativeSchwartz.marked_periods
end XuGap.NativeSchwartz
