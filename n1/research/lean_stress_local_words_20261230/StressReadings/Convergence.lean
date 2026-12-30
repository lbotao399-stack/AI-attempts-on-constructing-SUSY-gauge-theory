import StressReadings.Serial

/-! Fixed-row convergence is sufficient. There is no uniform limit in the row label. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {ι : Type*}
theorem channel_zero {x : ι → ℕ → ℝ} (e : ι ↪ ℕ)
    (h : ∀ i, Tendsto (x i) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (channel e x j) atTop (𝓝 0) := by
  by_cases hcode : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hcode
    have a := (clip_cont.continuousAt.tendsto.comp (h i)).const_mul (width (e i))
    simpa only [Function.comp_def, (clip_zero 0).2 rfl, mul_zero] using
      (show Tendsto (channel e x (e i)) atTop (𝓝 (width (e i) * clip 0)) from
        a.congr fun n => (channel_eq e x i n).symm)
  · unfold channel
    simp only [dif_neg hcode]
    exact tendsto_const_nhds

theorem serial_zero (e : ι ↪ ℕ) {x : ι → ℕ → ℝ}
    (h : ∀ i, Tendsto (x i) atTop (𝓝 0)) :
    Tendsto (serial e x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (width_zero.eventually (gt_mem_nhds hε))
  have small : ∀ᶠ n in atTop, ∀ j ∈ Finset.range J, dist (channel e x j n) 0 < ε :=
    (eventually_all_finset _).mpr fun j _ => Metric.tendsto_nhds.mp (channel_zero e h j) ε hε
  filter_upwards [small] with n hn
  by_cases b : n.unpair.1 < J
  · exact hn _ (Finset.mem_range.mpr b)
  · rw [Real.dist_eq, sub_zero]
    exact (channel_le e x _ n).trans_lt (hJ _ (le_of_not_gt b))

theorem visit_limit (e : ι ↪ ℕ) {x : ι → ℕ → ℝ} {b : ι → ℝ}
    (hx : ∀ i, Tendsto (x i) atTop (𝓝 (b i))) (i : ι) :
    Tendsto (fun t => serial e x (Nat.pair (e i) t)) atTop (𝓝 (width (e i) * clip (b i))) := by
  have he := (clip_cont.continuousAt.tendsto.comp ((hx i).comp (revisit (e i)))).const_mul (width (e i))
  exact he.congr fun t => (visit e x i t).symm

theorem serial_iff (e : ι ↪ ℕ) {x : ι → ℕ → ℝ} {b : ι → ℝ}
    (hx : ∀ i, Tendsto (x i) atTop (𝓝 (b i))) :
    Tendsto (serial e x) atTop (𝓝 0) ↔ ∀ i, b i = 0 := by
  constructor
  · intro hz i
    have h := tendsto_nhds_unique (visit_limit e hx i) (hz.comp (revisit (e i)))
    exact (clip_zero _).mp ((mul_eq_zero.mp h).resolve_left (width_pos _).ne')
  · intro hb
    exact serial_zero e fun i => (hb i) ▸ hx i

#print axioms StressReadings.channel_zero
#print axioms StressReadings.serial_zero
#print axioms StressReadings.visit_limit
#print axioms StressReadings.serial_iff

end StressReadings
