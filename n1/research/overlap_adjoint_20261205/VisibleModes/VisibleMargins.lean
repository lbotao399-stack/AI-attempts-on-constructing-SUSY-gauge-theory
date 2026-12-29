import VisibleModes.VisibleRate

/-! Arbitrarily varying cutoffs and degrees of the auxiliary space.
A lower bound is asserted for all strict submargins, without
imposing an upper bound on the uncut absolute weight. -/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {ι : ℕ → Type} [∀ N, Fintype (ι N)] {n : ℕ}
    {S : ℕ → ActualU1ResidualStage} (Y : ∀ N, VisibleFamily (S N) n (Ω N) (ι N))
    (b : ℕ → ℝ)

def VisibleFamily.seaLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : ActualU1ResidualStage} {ι : Type} (Z : VisibleFamily s n Ω ι) :=
  PositiveHistory.sea s.reference Z.draw.law Z.draw.links s.mass

variable {g : ℝ} (h : ∀ r < g, ∀ᶠ N in atTop, r < ‖∫ ω, (Y N).source ω ∂(Y N).seaLaw‖)
include h

theorem visible_signed_margin {err : ℕ → ℝ} (e : Tendsto err atTop (𝓝 0)) :
    ∀ r < g, ∀ᶠ N in atTop, r < ‖∫ ω, (Y N).source ω ∂(Y N).seaLaw‖ - err N := by
  intro r hr
  obtain ⟨u,hu,hg⟩ := exists_between hr
  filter_upwards [h u hg,e.eventually (gt_mem_nhds (sub_pos.mpr hu))] with N hn he
  linarith

theorem visible_weight_limit (P : ℕ → ℝ)
    (data : ∀ᶠ N in atTop, 0 < (S N).rho ∧ (Y N).budget (P N))
    (e : Tendsto (fun N => ∫ ω, ‖(Y N).source ω - (Y N).low (b N) ω‖ ∂(Y N).seaLaw)
      atTop (𝓝 0)) :
    ∀ r < g, ∀ᶠ N in atTop, r < ∫ ω in (Y N).hit (b N), (Y N).weight ω ∂(Y N).seaLaw := by
  intro r hr
  filter_upwards [data,visible_signed_margin Y h e r hr] with N hn he
  exact he.trans_le ((Y N).hit_mass hn.1 hn.2 (b N))

theorem visible_prob_limit (P w : ℕ → ℝ) (hg : 0 < g)
    (data : ∀ᶠ N in atTop, 0 < (S N).rho ∧ (Y N).budget (P N))
    (e : Tendsto (fun N => ∫ ω, ((Y N).source ω - (Y N).low (b N) ω) ∂(Y N).seaLaw)
      atTop (𝓝 0))
    (rate : Tendsto (fun N => w N * visible_price n (P N) (S N).rho) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, w N < (Y N).seaLaw.real ((Y N).hit (b N)) := by
  have u := e.norm
  rw [norm_zero] at u
  have g2 := half_pos hg
  filter_upwards [data,visible_signed_margin Y h u _ (half_lt_self hg),
    rate.eventually (gt_mem_nhds g2)] with N hn he hw
  have p := he.trans_le ((Y N).hit_signed hn.1 hn.2 (b N))
  have v := g2.trans p
  have f := pos_of_mul_pos_right v measureReal_nonneg
  exact lt_of_mul_lt_mul_right (hw.trans p) f.le

#print axioms XuGap.VisibleFamily.seaLaw
#print axioms XuGap.visible_signed_margin
#print axioms XuGap.visible_weight_limit
#print axioms XuGap.visible_prob_limit
end XuGap
