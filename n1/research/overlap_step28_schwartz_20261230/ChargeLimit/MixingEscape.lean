import ChargeLimit.MixingDetermine

/-! The endpoint with only a conserved second column is accessible precisely at infinite mixing, when a first response survives. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Mixing
variable {ι : Type*} {l : Filter ι} {r x y : ι → ℂ} {s t z : ℂ}

lemma relative_norm (r x y : ℂ) :
    |‖relative r x y‖ - ‖x‖ / size r| ≤ ‖y‖ := by
  rw [relative,norm_div,norm_size,← sub_div,abs_div,abs_of_pos (positive r),
    div_le_iff₀ (positive r)]
  apply (abs_norm_sub_norm_le (x+r*y) x).trans
  rw [add_sub_cancel_left,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

lemma silent_second (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 0) ↔
      Tendsto (fun i => ‖x i‖ / size (r i)) l (𝓝 0) := by
  have hh := hy.norm
  rw [norm_zero] at hh
  have hd : Tendsto (fun i => ‖relative (r i) (x i) (y i)‖ - ‖x i‖ / size (r i)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => (Real.norm_eq_abs _).trans_le (relative_norm _ _ _)) hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro he
    have ht := he.sub hd
    simpa only [Pi.sub_apply,sub_sub_cancel,sub_zero] using ht
  intro he
  have ht := hd.add he
  simpa only [Pi.add_apply,sub_add_cancel,zero_add] using ht

theorem escape_iff (hx : Tendsto x l (𝓝 s)) (hs : s ≠ 0) (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 0) ↔
      Tendsto (fun i => size (r i)) l atTop := by
  rw [silent_second hy]
  constructor
  · intro he
    have ht := he.div hx.norm (norm_ne_zero_iff.mpr hs)
    rw [zero_div] at ht
    have hu : Tendsto (fun i => (size (r i))⁻¹) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht.congr' ?_,Eventually.of_forall fun i =>
        inv_pos.mpr (positive _)⟩
      filter_upwards [hx.eventually (eventually_ne_nhds hs)] with i hi
      simp only [Pi.div_apply]
      field_simp
    simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp hu
  exact hx.norm.div_atTop

end ChargeLimit.Mixing
