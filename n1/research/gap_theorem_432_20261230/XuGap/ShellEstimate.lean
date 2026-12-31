import Mathlib
import MassGapBootstrap

/-!
# Operator bounds uniform in relative transfer and strict vacuum bounds

The upper bound S is fixed. The strict estimate is required only
with a fixed positive s. Constants can depend on the chosen test.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

structure ShellEstimate (P : ℝ → H →L[ℂ] H) (Ω : H) (S a b : ℝ)
    (A : ℝ → ℝ → H →L[ℂ] H) : Prop where
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S →
    ‖A E s‖ ≤ C * E^a * s^b
  strict : ∀ s : ℝ, 0 < s → s ≤ S →
    Tendsto (fun E => ‖P E (A E s Ω)‖ / E^a) (𝓝[>] 0) (𝓝 0)

theorem small_energy : ∀ᶠ E : ℝ in 𝓝[>] 0, 0 < E ∧ E ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with E he he'
  exact ⟨he,le_of_lt he'⟩

theorem ShellEstimate.congr (u : ShellEstimate P Ω S a b A)
    (h : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ S → A E s = B E s) :
    ShellEstimate P Ω S a b B := by
  obtain ⟨C,hc,hb⟩ := u.bound
  refine ⟨⟨C,hc,fun E he hu s hs hv => ?_⟩,fun s hs hv => ?_⟩
  · rw [← h E he hu s hs hv]
    exact hb E he hu s hs hv
  refine (u.strict s hs hv).congr' ?_
  filter_upwards [small_energy] with E he
  rw [h E he.1 he.2 s hs hv]

theorem ShellEstimate.add (u : ShellEstimate P Ω S a b A)
    (v : ShellEstimate P Ω S a b B) :
    ShellEstimate P Ω S a b (fun E s => A E s + B E s) := by
  obtain ⟨C,hc,hb⟩ := u.bound
  obtain ⟨D,hd,hl⟩ := v.bound
  refine ⟨⟨C+D,add_nonneg hc hd,fun E he hu s hs hv => ?_⟩,fun s hs hv => ?_⟩
  · rw [add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb E he hu s hs hv) (hl E he hu s hs hv))
  have h := (u.strict s hs hv).add (v.strict s hs hv)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [small_energy] with E he
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
  filter_upwards [small_energy] with E he
  rw [add_apply,map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.rpow_nonneg he.1.le _)

theorem ShellEstimate.sub (u : ShellEstimate P Ω S a b A)
    (v : ShellEstimate P Ω S a b B) :
    ShellEstimate P Ω S a b (fun E s => A E s - B E s) := by
  have hn : ShellEstimate P Ω S a b (fun E s => -B E s) := by
    constructor
    · simpa only [norm_neg] using v.bound
    simpa only [neg_apply,map_neg,norm_neg] using v.strict
  simpa only [sub_eq_add_neg] using u.add hn

theorem ShellEstimate.weaken (u : ShellEstimate P Ω S a b A)
    (ha : c ≤ a) (hb : d ≤ b) : ShellEstimate P Ω S c d A := by
  obtain ⟨C,hc,h⟩ := u.bound
  refine ⟨⟨C * (max S 1)^(b-d),mul_nonneg hc (by positivity),
    fun E he hu s hs hv => ?_⟩,fun s hs hv => ?_⟩
  · have hE := Real.rpow_le_rpow_of_exponent_ge he hu ha
    have ht : s^b ≤ (max S 1)^(b-d)*s^d := by
      conv_lhs => rw [← sub_add_cancel b d,Real.rpow_add hs]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le (hv.trans (le_max_left S 1))
        (sub_nonneg.mpr hb)) (by positivity)
    refine (h E he hu s hs hv).trans ?_
    calc
      _ ≤ C * E^c * ((max S 1)^(b-d)*s^d) := by gcongr
      _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (u.strict s hs hv) ?_ ?_
  · filter_upwards [small_energy] with E he
    exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg he.1.le _)
  filter_upwards [small_energy] with E he
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos he.1 _)
    (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 ha)

end XuGap
