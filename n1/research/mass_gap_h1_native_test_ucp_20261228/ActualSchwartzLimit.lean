import XuGap.ActualTestLocal
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff ENat
namespace XuGap

theorem actualSchwartz_cutoff_tendsto (f : 𝓢(Momentum,ℂ))
    (fn : ℕ → 𝓢(Momentum,ℂ))
    (h : ∀ k m : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n x,
      ‖x‖^k * ‖iteratedFDeriv ℝ m (⇑(fn n-f)) x‖ ≤ C/((n:ℝ)+1)) :
    Tendsto fn atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds]
  rintro ⟨k,m⟩ ε hε
  obtain ⟨C,hC,hb⟩ := h k m
  have hlim : Tendsto (fun n : ℕ => C/((n:ℝ)+1)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => by linarith) tendsto_natCast_atTop_atTop
    exact htop.const_div_atTop C
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  change SchwartzMap.seminorm ℂ k m (fn n-f)<ε
  exact (SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) (hb n)).trans_lt hn
#print axioms XuGap.actualSchwartz_cutoff_tendsto
end XuGap
