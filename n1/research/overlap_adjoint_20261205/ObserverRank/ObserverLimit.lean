import ObserverProbability

/-! The accuracy can choose a finite roster before the cutoff.
The tested event must be independent of this roster. -/

noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.ObserverRank
set_option maxHeartbeats 1400000

theorem final_estimate {a b c u p : ℝ} (ha : 0 < a) (hu : 0 < u)
    (h : (1-p)*(a^2/2) ≤ b + a*c)
    (hb : b ≤ u*a^2/8) (hc : c ≤ u*a/8) : 1-p < u := by
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos ha).le
  linarith [mul_le_mul_of_nonneg_left hc ha.le,mul_pos hu (sq_pos_of_pos ha)]

theorem rank_limit (p : ℕ → ℝ) (hp : ∀ n, p n ≤ 1)
    (h : ∀ u : ℝ, 0 < u → ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in atTop,
      ∃ a b c : ℝ, k ≤ a ∧ (1-p n)*(a^2/2) ≤ b+a*c ∧
        b ≤ u*k^2/8 ∧ c ≤ u*k/8) :
    Tendsto p atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro u hu
  obtain ⟨k,hk,ht⟩ := h u hu
  filter_upwards [ht] with n hn
  obtain ⟨a,b,c,ha,hrel,hb,hc⟩ := hn
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hp n))]
  exact final_estimate (hk.trans_le ha) hu hrel
    (hb.trans (by gcongr)) (hc.trans (by gcongr))

variable {Ω : Type*} [MeasurableSpace Ω]

theorem weighted_exception (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Set Ω) (f : Ω → ℝ) (ha : MeasurableSet A) (hf : Integrable f ν)
    (hs : Integrable (fun ω => f ω^2) ν) (u : ℝ) :
    2*u*(∫ ω in Aᶜ, f ω ∂ν) ≤ (∫ ω, f ω^2 ∂ν) + u^2*(1-ν.real A) := by
  let e := Aᶜ.indicator (fun _ => (1:ℝ))
  have he : Integrable e ν := (integrable_const _).indicator ha.compl
  have hv : (∫ ω, e ω ∂ν) = 1-ν.real A := by
    unfold e
    rw [integral_indicator ha.compl,setIntegral_const,measureReal_compl ha]
    simp
  rw [← hv,← integral_indicator ha.compl,← integral_const_mul,← integral_const_mul,
    ← integral_add hs (he.const_mul _)]
  refine integral_mono ((hf.indicator ha.compl).const_mul _) (hs.add (he.const_mul _)) ?_
  intro ω
  simp only [Pi.add_apply]
  by_cases h : ω ∈ A
  · simp [e,h,sq_nonneg]
  · simp only [e,Set.indicator_of_mem (show ω ∈ Aᶜ from h)]
    nlinarith [sq_nonneg (f ω-u)]

theorem weighted_limit (p z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n)
    (hp : Tendsto p atTop (𝓝 1)) {B : ℝ} (hb : 0 < B)
    (h : ∀ u : ℝ, 0 < u → ∀ᶠ n in atTop, 2*u*z n ≤ B + u^2*(1-p n)) :
    Tendsto z atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let u := B/ε
  have hu : 0 < u := div_pos hb hε
  have he : 0 < B/u^2 := div_pos hb (sq_pos_of_pos hu)
  filter_upwards [h u hu, (tendsto_order.mp hp).1 (1-B/u^2) (by linarith)] with n hn ht
  have ht' : (1-p n)*u^2 < B := (lt_div_iff₀ (sq_pos_of_pos hu)).mp (by linarith)
  have he' : u*ε = B := div_mul_cancel₀ _ hε.ne'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hz n)]
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith

#print axioms XuGap.ObserverRank.final_estimate
#print axioms XuGap.ObserverRank.rank_limit
#print axioms XuGap.ObserverRank.weighted_exception
#print axioms XuGap.ObserverRank.weighted_limit

end XuGap.ObserverRank
