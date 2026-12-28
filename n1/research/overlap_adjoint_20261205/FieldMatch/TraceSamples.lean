import TraceVolume

/-!
# Simultaneous small samples in an arbitrary positive-volume cone
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {E : Type} [NormedAddCommGroup E]
    {ρ : ℝ → ℝ} {f : ℝ → Momentum → E} {x : Momentum}

def sparse_directions (ρ : ℝ → ℝ) (f : ℝ → Momentum → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun t => ((ρ t)^4)⁻¹ *
    direction_law.real {w | ε ≤ ‖f t w‖}) atTop (𝓝 0)

theorem sample_cost (hx : ‖x‖ = 1/2) (hp : ∀ᶠ t in atTop, 0 < ρ t)
    (hz : Tendsto ρ atTop (𝓝 0)) (h : sparse_directions ρ f)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun t => volume.real (trace_bad x (((k+1 : ℕ) : ℝ)*ρ t)
      {w | ε ≤ ‖f t w‖})) atTop (𝓝 0) := by
  let a : ℝ := ((k+1 : ℕ) : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have c := (h ε he).const_mul ((a^4)⁻¹ * volume.real (ball (0:Momentum) 1))
  rw [mul_zero] at c
  have z := hz.const_mul a
  rw [mul_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hp,z.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t ht hb
  exact (trace_volume hx (mul_pos ha ht) hb.le {w | ε ≤ ‖f t w‖}).trans_eq
    (by rw [mul_pow,mul_inv]; ring)

theorem common_samples (hx : ‖x‖ = 1/2) (hp : ∀ᶠ t in atTop, 0 < ρ t)
    (hz : Tendsto ρ atTop (𝓝 0)) (h : sparse_directions ρ f)
    (n : ℕ) {ε : ℝ} (he : 0 < ε)
    {S : Set Momentum} (small : S ⊆ ball (0:Momentum) 1) (large : 0 < volume.real S) :
    ∀ᶠ t in atTop, ∃ v ∈ S, ∀ i : ℕ, i < n →
      ‖f t (radial (x + (((i+1 : ℕ) : ℝ)*ρ t) • v))‖ < ε := by
  let bad := fun (i : ℕ) (t : ℝ) =>
    trace_bad x (((i+1 : ℕ) : ℝ)*ρ t) {w | ε ≤ ‖f t w‖}
  have z : Tendsto (fun t => ∑ i ∈ Finset.range n, volume.real (bad i t))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.range n)
      (fun k _ => sample_cost hx hp hz h k he)
  filter_upwards [z.eventually (gt_mem_nhds large)] with t ht
  by_contra! a
  have sub : S ⊆ ⋃ i ∈ Finset.range n, bad i t := by
    intro v hv
    obtain ⟨i,hi,b⟩ := a v hv
    exact mem_biUnion (Finset.mem_range.mpr hi) (show v ∈ bad i t from ⟨small hv,b⟩)
  have fin : volume (⋃ i ∈ Finset.range n, bad i t) ≠ ⊤ :=
    ((measure_mono (iUnion₂_subset fun _ _ _ u => u.1)).trans_lt measure_ball_lt_top).ne
  exact not_le_of_gt ht ((measureReal_mono sub fin).trans
    (measureReal_biUnion_finset_le (Finset.range n) (fun i => bad i t)))

#print axioms XuGap.EnergyUnits.sample_cost
#print axioms XuGap.EnergyUnits.common_samples

end EnergyUnits
end XuGap
