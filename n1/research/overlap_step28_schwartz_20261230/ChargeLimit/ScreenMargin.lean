import ChargeLimit.ScreenBook

/-! A positive margin keeps the trial coefficients in a compact set with nonzero real variation. The threshold is not chosen in advance. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {p : Triple} {ι : Type} {l g : Filter ι} {P : ι → Triple}
variable {d : ι → ℝ} {t : ℝ}

def margin (p : Triple) : ℝ := min p.2.2 (1 / (1 + ‖p‖))

lemma margin_pos : 0 < margin p ↔ 0 < p.2.2 := by
  rw [margin,lt_min_iff,and_iff_left (by positivity : 0 < 1 / (1 + ‖p‖))]

lemma margin_le (p : Triple) : margin p ≤ 1 :=
  (min_le_right _ _).trans (div_le_self zero_le_one (le_add_of_nonneg_right (norm_nonneg _)))

lemma margin_cont : Continuous margin := by
  unfold margin
  exact (continuous_snd.snd).min (continuous_const.div
    (continuous_const.add continuous_norm) (fun p => by positivity))

lemma compact_margin (ht : 0 < t) : IsCompact {p : Triple | t ≤ margin p} := by
  refine (isCompact_closedBall (0:Triple) (1/t)).of_isClosed_subset
    (isClosed_le continuous_const margin_cont) ?_
  intro p hp
  obtain ⟨_,hh⟩ := le_min_iff.mp (show t ≤ margin p from hp)
  rw [le_div_iff₀ (by positivity : 0 < 1 + ‖p‖)] at hh
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ ht]
  nlinarith

def Achieves (l : Filter ι) (P : ι → Triple) (d : ι → ℝ) (t : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ i in l, t ≤ margin (P i) ∧ dist (d i) 0 < ε

lemma frequent_limit (hp : Tendsto P l (𝓝 p)) (hd : Tendsto d l (𝓝 0))
    [l.NeBot] (ht : t < margin p) : Achieves l P d t := by
  intro ε hε
  have he : Tendsto (fun i => margin (P i)) l (𝓝 (margin p)) :=
    (margin_cont.tendsto _).comp hp
  exact (((he.eventually (lt_mem_nhds ht)).mono fun _ h => le_of_lt h).and
    (Metric.tendsto_nhds.mp hd ε hε)).frequently

end ChargeLimit.Screen
