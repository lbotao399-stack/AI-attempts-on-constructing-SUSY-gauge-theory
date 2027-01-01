import ChargeLimit.FlatPressure.Uniform

/-! Comparison along joint limits of periods, couplings and masses, with a separate one-sided assertion at zero mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatPressure

open Bulk (count Estimates tilt charge barrier)
open FlatDet (above below tax reference vacuum)
open MassBound (partition marginal)
open Minor (fermionic bosonic)
variable {N L : ℕ+} {β r m x y u d a b s K : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {b u : ι → ℝ}

theorem mesh_limit (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hb : Tendsto b l atTop) : Tendsto (fun i => mesh (n i) (b i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => root (b i)) l atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hb
  simpa only [add_zero,mesh,Pi.inv_apply] using hn.inv_tendsto_atTop.add ht.inv_tendsto_atTop

theorem one_sided (hc : IsCutoff c) (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hu : ∀ᶠ i in l, u i ∈ Icc (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, excess (n i) (b i) c (u i) < ε := by
  obtain ⟨H⟩ := comparison hc
  have ht := (mesh_limit hn hb).const_mul H.K
  rw [mul_zero] at ht
  filter_upwards [hb.eventually (eventually_ge_atTop H.threshold),hu,
    ht.eventually (gt_mem_nhds he)] with i hhi hui hti
  exact (H.upper hhi hui).trans_lt hti

theorem moving (hc : IsCutoff c) (hb : Tendsto b l atTop)
    (hu : ∀ᶠ i in l, u i ∈ Ioc (0:ℝ) 1)
    (h : Tendsto (fun i => tax (u i) * mesh (n i) (b i)) l (𝓝 0)) :
    Tendsto (fun i => excess (n i) (b i) c (u i)) l (𝓝 0) := by
  obtain ⟨H⟩ := comparison hc
  have ht := h.const_mul H.K
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hb.eventually (eventually_ge_atTop H.threshold),hu] with i hhi hui
  exact (H.bound (n i) hhi hui).trans_eq (mul_left_comm _ _ _)

theorem fixed (hc : IsCutoff c) (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hm : m ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun i => excess (n i) (b i) c m) l (𝓝 0) := by
  apply moving hc hb (Eventually.of_forall fun _ => hm)
  simpa only [mul_zero] using (mesh_limit hn hb).const_mul (tax m)

end ChargeLimit.FlatPressure
