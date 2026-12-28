import HeatOPE

/-! # A fixed polynomial weight instead of a positive separation power -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

def fixedVacuum (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K → ‖R t K Ω‖ ≤ ε * K^n

def fixedBand (R : ℝ → ℝ → H →L[ℂ] H) (b : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ ε * K^b

theorem fixed_vacuum_decay (h : fixedVacuum Ω R n)
    {u E : ℕ → ℝ} (hu : Tendsto u atTop atTop) {ε : ℝ} (he : 0 < ε)
    (hs : ∀ i, heatSelection R 1 b (u i) (E i))
    (hl : ∀ i, ε * E i ^ b < ‖R (u i) (E i)‖) (nb : n ≤ b) (j : ℕ) :
    Tendsto (fun i => ‖star (heatScaled R (u i) (E i) j) Ω‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hj : 1 ≤ 1+(j:ℝ) := by simp
  filter_upwards [hu.eventually (h (η*ε/(1+(j:ℝ))^n) (by positivity))] with i hi
  have ht := (hs i).2.1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),heatScaled,heatWord,star_smul,
    star_star,ContinuousLinearMap.smul_apply,norm_smul,norm_star,Complex.norm_real,
    norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_lt_iff₀ (heat_positive (hs i))]
  refine lt_of_le_of_lt (hi _ (one_le_mul_of_one_le_of_one_le hj ht)) ?_
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity : (1+(j:ℝ))^n ≠ 0),mul_assoc,
    mul_comm _ η]
  exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht nb) he.le).trans_lt (hl i)) hη

theorem fixed_lift {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hv : fixedVacuum Ω R n) (hx : heatGrowth R B N m)
    (gap : 4*(N+1) < (b:ℝ)) (nb : n ≤ m+b) :
    fixedBand R (m+b) := by
  intro ε he
  by_contra bad
  have fail : ∃ᶠ t in atTop, ∃ K : ℝ, 1 ≤ K ∧ ε * K^(m+b) < ‖R t K‖ := by
    unfold Filter.Frequently
    simpa only [not_exists,not_and,not_lt] using bad
  have small := (trace_exponential (by norm_num : (-1:ℝ) < 0)).eventually
    (gt_mem_nhds (half_pos he))
  have selected : ∃ᶠ t in atTop, ∃ T, heatSelection R 1 (m+b) t T ∧
      ε/2 * T^(m+b) < ‖R t T‖ := by
    refine (fail.and_eventually ((heat_select_above hx gap).and small)).mono ?_
    intro t ht
    exact ht.2.1 _ ht.2.2.le (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact ht.1)
  choose u hu using fun i : ℕ => frequently_atTop.mp selected (i:ℝ)
  choose E hE using fun i => (hu i).2
  have lim := tendsto_atTop_mono (fun i => (hu i).1) tendsto_natCast_atTop_atTop
  exact heat_impossible_decay hc hm hs cp
    (fixed_vacuum_decay hv lim (half_pos he) (fun i => (hE i).1) (fun i => (hE i).2) nb)
    (fun i => (hE i).1) lim

#print axioms XuGap.EnergyUnits.fixed_vacuum_decay
#print axioms XuGap.EnergyUnits.fixed_lift

end EnergyUnits
end XuGap
