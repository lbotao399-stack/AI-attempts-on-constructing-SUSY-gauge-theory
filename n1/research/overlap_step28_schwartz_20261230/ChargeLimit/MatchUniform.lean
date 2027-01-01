import ChargeLimit.MatchData

/-! The constants in the comparison are chosen before the period and coupling. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}


theorem uniform (hc : IsCutoff c) :
    ∃ r K C B D : ℝ, 0 < r ∧ 0 < K ∧ 0 < C ∧ 0 < B ∧ 0 < D ∧
    ∀ᶠ β in atTop, ∀ {N : ℕ+}, width N β ≤ r → ∀ A : Tree.Links N, Data β c A r K C B D := by
  obtain ⟨a,p,B,ha,hp,hB,near⟩ := Laplace.Probe.coefficient hc
  obtain ⟨δ,s,K,C,hδ,hs,hK,hC,far⟩ := full_rate hc
  obtain ⟨q,D,hq,hD,sep⟩ := split hc
  let r := min (min s (Real.sqrt a)) (min p (min q (Real.sqrt δ)))
  have hr : 0 < r := lt_min (lt_min hs (Real.sqrt_pos.mpr ha))
    (lt_min hp (lt_min hq (Real.sqrt_pos.mpr hδ)))
  refine ⟨r,K,C,D+B,D,hr,hK,hC,add_pos hD hB,hD,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),near,far] with β hβ h₁ h₂
  intro N hw A
  obtain ⟨hs',ha'⟩ := le_min_iff.mp (hw.trans (min_le_left _ _))
  refine join hβ hK hC hB hD ⟨fun t ht hA => ?_⟩ (fun t ht hA =>
    h₁ (volume ha hβ ha') A t ht
      (hA.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hq',hd⟩ := lt_min_iff.mp
    (hA.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hpf,hpos,hb⟩ := h₂ A t ht (short hδ hd) hs'
  exact ⟨hpf,hpos,by rw [length_sq]; exact hb,sep β (zero_lt_one.trans_le hβ) _ _ ht hq' hpf⟩

end ChargeLimit.Saddle.Matching
