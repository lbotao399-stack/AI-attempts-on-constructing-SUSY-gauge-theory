import ChargeLimit.MixingRelative

/-! A single test with a nonzero limiting second response forces convergence of the full mixing sequence. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Mixing
variable {ι : Type*} {l : Filter ι} {r x y : ι → ℂ} {s t z : ℂ}

lemma eventually_bounded (hx : Tendsto x l (𝓝 s)) (hy : Tendsto y l (𝓝 t)) (ht : t ≠ 0)
    (he : Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 0)) :
    ∀ᶠ i in l, size (r i) ≤ 2 * (2 + ‖s/t‖) := by
  have hs := (he.div hy ht).norm
  rw [zero_div,norm_zero] at hs
  filter_upwards [hy.eventually (eventually_ne_nhds ht),
      hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      (hx.div hy ht).norm.eventually (ge_mem_nhds
        (by linarith : ‖s/t‖ < 1 + ‖s/t‖))] with i hi ha hb
  rw [Pi.div_apply] at hb
  exact (local_bound _ _ _ hi ha).trans (by linarith)

theorem determined (hx : Tendsto x l (𝓝 s)) (hy : Tendsto y l (𝓝 t)) (ht : t ≠ 0)
    (he : Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 0)) :
    Tendsto r l (𝓝 (-s/t)) := by
  have hv : Tendsto (fun i => x i + r i * y i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hk := he.norm.const_mul (2 * (2 + ‖s/t‖))
    rw [norm_zero,mul_zero] at hk
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [eventually_bounded hx hy ht he] with i hi
    rw [← identity,norm_mul,norm_size]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have hu := (hv.sub hx).div hy ht
  rw [zero_sub] at hu
  apply hu.congr'
  filter_upwards [hy.eventually (eventually_ne_nhds ht)] with i hi
  simp only [Pi.div_apply,add_sub_cancel_left,mul_div_cancel_right₀ _ hi]

theorem relative_limit (hr : Tendsto r l (𝓝 z)) (hx : Tendsto x l (𝓝 s))
    (hy : Tendsto y l (𝓝 t)) :
    Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 (relative z s t)) :=
  (hx.add (hr.mul hy)).div (hr.norm.const_add 1).ofReal (nonzero _)

end ChargeLimit.Mixing
